// Specifications, constants, data structures, and invariants for bzip2recover.
// All code in this module is verified with `--no-cheating`.
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

use libc_io::arr::{carve, uncarve, wr, Arr};
use libc_io::{c_write_stderr_bytes, cstr_valid, CFile, FilePerm};
use libc_spec::{c_free, c_malloc, malloc_block};
use vstd::layout::{align_of, size_of};
use vstd::prelude::*;
use vstd::raw_ptr::PointsTo;

verus! {

broadcast use {
    vstd::raw_ptr::group_raw_ptr_axioms,
    vstd::layout::layout_of_primitives,
    vstd::layout::align_of_u8,
};

// ===========================================================================
// Constants (from build/src/bzip2recover.c)
// ===========================================================================

pub const BZ_MAX_FILENAME: usize = 2000;
pub const BZ_MAX_FILENAME_LIMIT: usize = 1980; // BZ_MAX_FILENAME - 20
pub const BZ_MAX_HANDLED_BLOCKS: usize = 50000;

pub const BZ_HDR_B: u8 = 0x42; // 'B'
pub const BZ_HDR_Z: u8 = 0x5a; // 'Z'
pub const BZ_HDR_h: u8 = 0x68; // 'h'
pub const BZ_HDR_0: u8 = 0x30; // '0'

pub const BLOCK_HEADER_HI: u32 = 0x00003141u32;
pub const BLOCK_HEADER_LO: u32 = 0x59265359u32;

pub const BLOCK_ENDMARK_HI: u32 = 0x00001772u32;
pub const BLOCK_ENDMARK_LO: u32 = 0x45385090u32;

pub const BZ_SPLIT_SYM: u8 = b'/';
pub const EOF: i32 = -1;

// Linux x86_64 POSIX open flags / mode
pub const O_WRONLY_CREAT_EXCL: i32 = 0xc1; // O_WRONLY (0x1) | O_CREAT (0x40) | O_EXCL (0x80)
pub const S_IRUSR_IWUSR: u32 = 0o600;

// ===========================================================================
// BitStream struct and linear permission token
// ===========================================================================

/// C: `typedef struct { FILE* handle; Int32 buffer; Int32 buffLive; Char mode; } BitStream;`
#[repr(C)]
#[derive(Copy, Clone)]
pub struct BitStream {
    pub handle: *mut CFile,
    pub buffer: i32,
    pub buffLive: i32,
    pub mode: u8,
}

/// Spec upper bound `2^k` for `0 <= k <= 8`.
pub open spec fn buf_upper_bound(k: int) -> int {
    if k <= 0 {
        1
    } else if k == 1 {
        2
    } else if k == 2 {
        4
    } else if k == 3 {
        8
    } else if k == 4 {
        16
    } else if k == 5 {
        32
    } else if k == 6 {
        64
    } else if k == 7 {
        128
    } else {
        256
    }
}

/// Linear permission owning both the heap-allocated `BitStream` (`PointsTo<BitStream>`)
/// and its underlying open `FILE*` (`FilePerm`).
/// Consumed by `bsClose`, statically preventing fd leaks, memory leaks, and use-after-close.
pub tracked struct BitStreamPerm {
    pub tracked pt: PointsTo<BitStream>,
    pub tracked file_perm: FilePerm,
}

impl BitStreamPerm {
    pub open spec fn wf(&self, bs: *mut BitStream) -> bool {
        &&& malloc_block(bs as *mut u8, vstd::layout::size_of::<BitStream>() as int)
        &&& bs@.addr != 0
        &&& bs@.metadata == ()
        &&& self.pt.ptr() == bs
        &&& self.pt.is_init()
        &&& self.pt.value().handle@.addr != 0
        &&& self.file_perm.ptr() == self.pt.value().handle
        &&& !self.file_perm.is_std()
        &&& (self.pt.value().mode == b'r' || self.pt.value().mode == b'w')
        &&& (self.pt.value().mode == b'r' ==> {
            &&& 0 <= self.pt.value().buffLive <= 7
            &&& 0 <= self.pt.value().buffer <= 255
        })
        &&& (self.pt.value().mode == b'w' ==> {
            &&& 0 <= self.pt.value().buffLive <= 8
            &&& 0 <= self.pt.value().buffer < buf_upper_bound(self.pt.value().buffLive as int)
        })
    }

    pub open spec fn is_read(&self) -> bool {
        self.pt.value().mode == b'r'
    }

    pub open spec fn is_write(&self) -> bool {
        self.pt.value().mode == b'w'
    }
}

// ===========================================================================
// RecoverState (replaces C globals progName, inFileName, outFileName, bytesIn, bytesOut)
// ===========================================================================

pub struct RecoverState {
    pub progName: [u8; 2000],
    pub progName_len: usize,
    pub inFileName: [u8; 2000],
    pub inFileName_len: usize,
    pub outFileName: [u8; 2000],
    pub outFileName_len: usize,
    pub bytesOut: u64,
    pub bytesIn: u64,
}

impl RecoverState {
    pub open spec fn wf(&self) -> bool {
        &&& self.progName_len < BZ_MAX_FILENAME
        &&& self.progName[self.progName_len as int] == 0u8
        &&& self.inFileName_len < BZ_MAX_FILENAME
        &&& self.inFileName[self.inFileName_len as int] == 0u8
        &&& self.outFileName_len < BZ_MAX_FILENAME
        &&& self.outFileName[self.outFileName_len as int] == 0u8
    }

    pub fn new() -> (r: RecoverState)
        ensures
            r.wf(),
    {
        let mut progName = [0u8; 2000];
        let def = b"bzip2recover";
        let mut i: usize = 0;
        while i < 12
            invariant
                0 <= i <= 12,
                progName[12] == 0u8,
            decreases 12 - i,
        {
            progName[i] = def[i];
            i = i + 1;
        }
        RecoverState {
            progName,
            progName_len: 12,
            inFileName: [0u8; 2000],
            inFileName_len: 0,
            outFileName: [0u8; 2000],
            outFileName_len: 0,
            bytesOut: 0,
            bytesIn: 0,
        }
    }
}

// ===========================================================================
// Verified C-string allocation & stderr formatting helpers
// ===========================================================================

/// Allocate `n` bytes via `c_malloc` and carve into `Arr<u8>`.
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

/// Allocate a NUL-terminated C string from `s[0..len]`.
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
        i = i + 1;
    }
    wr(p, len, 0u8, Tracked(&mut a));
    assert(a.init(len as int) && a.val(len as int) == 0u8);
    assert(forall|k: int| 0 <= k <= len as int ==> #[trigger] a.init(k));
    assert(cstr_valid(a));
    (p, Tracked(Some(a)))
}

/// Allocate a 2-byte NUL-terminated C string (e.g. `"rb"`, `"wb"`).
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

pub fn write_stderr_buf(buf: &[u8; 2000], len: usize)
    requires
        len <= BZ_MAX_FILENAME,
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
            n = n + 1;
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
        i = i + 1;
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

} // verus!
