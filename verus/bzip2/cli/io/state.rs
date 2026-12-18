// CLI state, constants, buffer allocation helpers, and byte-formatting helpers.
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

use core::mem::MaybeUninit;
use libc_io::arr::{carve, rd, uncarve, wr, Arr};
use libc_io::{c_write_stderr_bytes, cstr_valid, CFile, CStatBuf};
use libc_spec::{c_free, c_malloc, malloc_block};
use vstd::layout::{align_of, size_of};
use vstd::prelude::*;
use vstd::std_specs::maybe_uninit::MaybeUninitAdditionalSpecFns;

verus! {

broadcast use {vstd::layout::layout_of_primitives, vstd::layout::align_of_u8};

pub const SM_I2O: i32 = 1;
pub const SM_F2O: i32 = 2;
pub const SM_F2F: i32 = 3;

pub const OM_Z: i32 = 1;
pub const OM_UNZ: i32 = 2;
pub const OM_TEST: i32 = 3;

pub const FILE_NAME_LEN: usize = 1034;
pub const MAX_FILE_NAME_COPY: usize = 1024; // FILE_NAME_LEN - 10

pub const EOF: i32 = -1;

// Linux x86_64 POSIX open/stat constants
pub const O_WRONLY_CREAT_EXCL: i32 = 0xc1; // O_WRONLY (0x1) | O_CREAT (0x40) | O_EXCL (0x80)
pub const S_IRUSR_IWUSR: u32 = 0o600;
pub const S_IFMT: u32 = 0o170000;
pub const S_IFREG: u32 = 0o100000;
pub const S_IFDIR: u32 = 0o40000;

pub struct CliState {
    pub verbosity: i32,
    pub keepInputFiles: bool,
    pub smallMode: bool,
    pub deleteOutputOnInterrupt: bool,
    pub forceOverwrite: bool,
    pub testFailsExist: bool,
    pub unzFailsExist: bool,
    pub noisy: bool,
    pub numFileNames: i32,
    pub numFilesProcessed: i32,
    pub blockSize100k: i32,
    pub exitValue: i32,
    pub opMode: i32,
    pub srcMode: i32,
    pub longestFileName: i32,
    pub workFactor: i32,

    pub inName: [u8; 1034],
    pub inName_len: usize,
    pub outName: [u8; 1034],
    pub outName_len: usize,
    pub progName: [u8; 1034],
    pub progName_len: usize,

    pub fileMetaInfo: MaybeUninit<CStatBuf>,
    pub has_file_meta: bool,
    pub outputHandleJustInCase: *mut CFile,
}

impl CliState {
    pub open spec fn wf(&self) -> bool {
        &&& self.inName_len < FILE_NAME_LEN
        &&& self.inName[self.inName_len as int] == 0u8
        &&& self.outName_len < FILE_NAME_LEN
        &&& self.outName[self.outName_len as int] == 0u8
        &&& self.progName_len < FILE_NAME_LEN
        &&& self.progName[self.progName_len as int] == 0u8
        &&& (self.has_file_meta ==> self.fileMetaInfo.mem_contents().is_init())
    }

    pub fn new() -> (r: CliState)
        ensures
            r.wf(),
    {
        let mut progName = [0u8; 1034];
        progName[0] = b'b';
        progName[1] = b'z';
        progName[2] = b'i';
        progName[3] = b'p';
        progName[4] = b'2';
        progName[5] = 0u8;

        let mut inName = [0u8; 1034];
        inName[0] = 0u8;

        let mut outName = [0u8; 1034];
        outName[0] = 0u8;

        CliState {
            verbosity: 0,
            keepInputFiles: false,
            smallMode: false,
            deleteOutputOnInterrupt: false,
            forceOverwrite: false,
            testFailsExist: false,
            unzFailsExist: false,
            noisy: true,
            numFileNames: 0,
            numFilesProcessed: 0,
            blockSize100k: 9,
            exitValue: 0,
            opMode: OM_Z,
            srcMode: SM_I2O,
            longestFileName: 7,
            workFactor: 30,
            inName,
            inName_len: 0,
            outName,
            outName_len: 0,
            progName,
            progName_len: 5,
            fileMetaInfo: MaybeUninit::uninit(),
            has_file_meta: false,
            outputHandleJustInCase: core::ptr::null_mut(),
        }
    }
}

/// Allocate `n` bytes via `c_malloc` and carve into `Arr<u8>`.
/// Returns `(ptr, Tracked(arr))` or `(null, _)` on OOM.
pub fn try_alloc_buf(n: usize) -> (r: (*mut u8, Tracked<Option<Arr<u8>>>))
    requires
        0 < n <= isize::MAX as usize,
    ensures
        r.0.addr() != 0 ==> malloc_block(r.0, r.1@.unwrap().n as int),
        r.0@.addr != 0 ==> {
            &&& r.1@.is_some()
            &&& r.1@.unwrap().wf()
            &&& r.1@.unwrap().base == r.0
            &&& r.1@.unwrap().n == n as nat
            &&& r.0.addr() + n < usize::MAX
        },
        r.0@.addr == 0 ==> r.1@.is_none(),
{
    let (p, Tracked(raw)) = c_malloc(n);
    if p.addr() == 0 {
        (p, Tracked(None))
    } else {
        assert(size_of::<u8>() == 1);
        assert(align_of::<u8>() == 1);
        let tracked a = carve::<u8>(raw, p, n as nat);
        (p, Tracked(Some(a)))
    }
}

/// Free a buffer previously allocated with `try_alloc_buf`.
pub fn free_buf(p: *mut u8, Tracked(a): Tracked<Arr<u8>>)
    requires
        malloc_block(p, a.n as int),
        p@.addr != 0,
        a.wf(),
        a.base == p,
{
    let tracked raw = uncarve::<u8>(a);
    c_free(p, Tracked(raw));
}

/// Allocate a NUL-terminated C string from a byte slice `s[0..len]`.
pub fn try_alloc_cstr(s: &[u8], len: usize) -> (r: (*mut u8, Tracked<Option<Arr<u8>>>))
    requires
        len <= s.len(),
        len < isize::MAX as usize,
    ensures
        r.0.addr() != 0 ==> malloc_block(r.0, r.1@.unwrap().n as int),
        r.0@.addr != 0 ==> {
            &&& r.1@.is_some()
            &&& cstr_valid(r.1@.unwrap())
            &&& r.1@.unwrap().base == r.0
            &&& r.1@.unwrap().n == (len + 1) as nat
        },
        r.0@.addr == 0 ==> r.1@.is_none(),
{
    let (p, Tracked(opt_a)) = try_alloc_buf(len + 1);
    if p.addr() == 0 {
        return (p, Tracked(None));
    }
    let tracked mut a = opt_a.tracked_unwrap();
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            len <= s.len(),
            a.wf(),
            a.base == p,
            a.n == (len + 1) as nat,
            forall|k: int| 0 <= k < i ==> #[trigger] a.init(k),
        decreases len - i,
    {
        wr(p, i, s[i], Tracked(&mut a));
        i += 1;
    }
    wr(p, len, 0u8, Tracked(&mut a));
    assert(a.init(len as int) && a.val(len as int) == 0u8);
    assert(forall|k: int| 0 <= k <= len as int ==> #[trigger] a.init(k));
    assert(cstr_valid(a));
    (p, Tracked(Some(a)))
}

/// Allocate a 2-character NUL-terminated C string (e.g. `"rb"`, `"wb"`).
pub fn try_alloc_cstr2(b0: u8, b1: u8) -> (r: (*mut u8, Tracked<Option<Arr<u8>>>))
    ensures
        r.0.addr() != 0 ==> malloc_block(r.0, r.1@.unwrap().n as int),
        r.0@.addr != 0 ==> {
            &&& r.1@.is_some()
            &&& cstr_valid(r.1@.unwrap())
            &&& r.1@.unwrap().base == r.0
            &&& r.1@.unwrap().n == 3
        },
        r.0@.addr == 0 ==> r.1@.is_none(),
{
    let (p, Tracked(opt_a)) = try_alloc_buf(3);
    if p.addr() == 0 {
        return (p, Tracked(None));
    }
    let tracked mut a = opt_a.tracked_unwrap();
    wr(p, 0, b0, Tracked(&mut a));
    wr(p, 1, b1, Tracked(&mut a));
    wr(p, 2, 0u8, Tracked(&mut a));
    assert(a.init(0) && a.init(1) && a.init(2) && a.val(2) == 0u8);
    assert(cstr_valid(a));
    (p, Tracked(Some(a)))
}

pub fn write_stderr_slice(buf: &[u8; 1034], len: usize)
    requires
        len <= 1034,
{
    c_write_stderr_bytes(&buf[0..len]);
}

pub fn write_stderr_u64(v: u64) {
    let mut digits = [0u8; 24];
    let mut n: usize = 0;
    let mut x = v;
    if x == 0 {
        digits[0] = b'0';
        n = 1;
    } else {
        while x > 0 && n < 24
            invariant
                0 <= n <= 24,
            decreases x,
        {
            let d = (x % 10) as u8;
            digits[n] = b'0' + d;
            n += 1;
            x = x / 10;
        }
    }
    let mut rev = [0u8; 24];
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n <= 24,
        decreases n - i,
    {
        rev[i] = digits[n - 1 - i];
        i += 1;
    }
    c_write_stderr_bytes(&rev[0..n]);
}

pub fn write_stderr_i32(v: i32) {
    if v < 0 {
        c_write_stderr_bytes(b"-");
        let u: u64 = if v == i32::MIN {
            2147483648u64
        } else {
            (-v) as u64
        };
        write_stderr_u64(u);
    } else {
        write_stderr_u64(v as u64);
    }
}

/// Check if `buf[0..len]` ends with `suf`.
pub fn has_suffix(buf: &[u8; 1034], len: usize, suf: &[u8]) -> (r: bool)
    requires
        len <= 1034,
    ensures
        r ==> len >= suf.len(),
{
    let slen = suf.len();
    if len < slen {
        return false;
    }
    let start = len - slen;
    let mut i: usize = 0;
    while i < slen
        invariant
            0 <= i <= slen,
            slen == suf.len(),
            start + slen == len,
            len <= 1034,
        decreases slen - i,
    {
        if buf[start + i] != suf[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// If `buf[0..*len]` ends with `old_suf`, replace it with `new_suf` (if it fits).
pub fn map_suffix(
    buf: &mut [u8; 1034],
    len: &mut usize,
    old_suf: &[u8],
    new_suf: &[u8],
) -> (r: bool)
    requires
        *old(len) < FILE_NAME_LEN,
        old(buf)[*old(len) as int] == 0u8,
        new_suf.len() <= 8,
    ensures
        *final(len) < FILE_NAME_LEN,
        final(buf)[*final(len) as int] == 0u8,
{
    if !has_suffix(buf, *len, old_suf) {
        return false;
    }
    let base_len = *len - old_suf.len();
    if base_len + new_suf.len() >= FILE_NAME_LEN {
        return false;
    }
    let mut i: usize = 0;
    while i < new_suf.len()
        invariant
            0 <= i <= new_suf.len(),
            base_len + new_suf.len() < FILE_NAME_LEN,
        decreases new_suf.len() - i,
    {
        buf[base_len + i] = new_suf[i];
        i += 1;
    }
    let new_len = base_len + new_suf.len();
    buf[new_len] = 0u8;
    *len = new_len;
    true
}

/// Append a short suffix (like `".bz2"` or `".out"`) to `buf[0..*len]`.
pub fn append_suffix(buf: &mut [u8; 1034], len: &mut usize, suf: &[u8])
    requires
        *old(len) < FILE_NAME_LEN,
        old(buf)[*old(len) as int] == 0u8,
        *old(len) + suf.len() < FILE_NAME_LEN,
    ensures
        *final(len) == *old(len) + suf.len(),
        *final(len) < FILE_NAME_LEN,
        final(buf)[*final(len) as int] == 0u8,
{
    let base_len = *len;
    let mut i: usize = 0;
    while i < suf.len()
        invariant
            0 <= i <= suf.len(),
            base_len + suf.len() < FILE_NAME_LEN,
        decreases suf.len() - i,
    {
        buf[base_len + i] = suf[i];
        i += 1;
    }
    let new_len = base_len + suf.len();
    buf[new_len] = 0u8;
    *len = new_len;
}

} // verus!
