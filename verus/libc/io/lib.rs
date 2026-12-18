// Minimal TCB crate for stdio (FILE*) and POSIX filesystem / process FFI.
// All `external_body` / `external_type_specification` items for stdio/POSIX
// live exclusively in this crate so that `bzlib_file` and `cli` verify with
// `--no-cheating`.
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

pub use verus_common::arr;

use arr::*;
use core::ffi::c_void;
use core::mem::MaybeUninit;
use vstd::prelude::*;
use vstd::raw_ptr::*;
use vstd::std_specs::maybe_uninit::MaybeUninitAdditionalSpecFns;

// Opaque C FILE handle
#[repr(C)]
pub struct CFile {
    _opaque: [u8; 0],
}

// Storage for Linux x86_64 struct stat (144 bytes). Initialize the entire
// wrapper before either system call, including the unused tail.
#[repr(C, align(8))]
#[derive(Copy, Clone)]
pub struct CStatBuf {
    pub raw: [u8; 256],
}

#[repr(C)]
struct UtimBuf {
    actime: i64,
    modtime: i64,
}

unsafe extern "C" {
    static stdin: *mut CFile;
    static stdout: *mut CFile;
    static stderr: *mut CFile;

    fn fopen(path: *const u8, mode: *const u8) -> *mut CFile;
    fn fdopen(fd: i32, mode: *const u8) -> *mut CFile;
    fn fclose(stream: *mut CFile) -> i32;
    fn fread(ptr: *mut c_void, size: usize, nmemb: usize, stream: *mut CFile) -> usize;
    fn fwrite(ptr: *const c_void, size: usize, nmemb: usize, stream: *mut CFile) -> usize;
    fn fgetc(stream: *mut CFile) -> i32;
    fn fputc(c: i32, stream: *mut CFile) -> i32;
    fn ungetc(c: i32, stream: *mut CFile) -> i32;
    fn ferror(stream: *mut CFile) -> i32;
    fn fflush(stream: *mut CFile) -> i32;
    fn rewind(stream: *mut CFile);
    fn fileno(stream: *mut CFile) -> i32;

    fn open(path: *const core::ffi::c_char, oflag: i32, ...) -> i32;
    fn close(fd: i32) -> i32;
    fn remove(path: *const u8) -> i32;
    fn isatty(fd: i32) -> i32;
    fn fchmod(fd: i32, mode: u32) -> i32;
    fn fchown(fd: i32, owner: u32, group: u32) -> i32;
    fn utime(path: *const u8, times: *const UtimBuf) -> i32;
    fn stat(path: *const u8, buf: *mut c_void) -> i32;
    fn lstat(path: *const u8, buf: *mut c_void) -> i32;

    fn getenv(name: *const u8) -> *const u8;
    fn exit(status: i32) -> !;
    fn __errno_location() -> *mut i32;
    fn strerror(errnum: i32) -> *const u8;
}

// Linux x86_64 struct stat field offsets (verified by C ABI on x86_64-linux-gnu):
// st_nlink: offset 16 (u64), st_mode: offset 24 (u32), st_uid: offset 28 (u32),
// st_gid: offset 32 (u32), st_atime: offset 72 (i64), st_mtime: offset 88 (i64).
fn stat_read_u32(buf: &CStatBuf, off: usize) -> u32 {
    let mut b = [0u8; 4];
    b.copy_from_slice(&buf.raw[off..off + 4]);
    u32::from_ne_bytes(b)
}
fn stat_read_u64(buf: &CStatBuf, off: usize) -> u64 {
    let mut b = [0u8; 8];
    b.copy_from_slice(&buf.raw[off..off + 8]);
    u64::from_ne_bytes(b)
}
fn stat_read_i64(buf: &CStatBuf, off: usize) -> i64 {
    let mut b = [0u8; 8];
    b.copy_from_slice(&buf.raw[off..off + 8]);
    i64::from_ne_bytes(b)
}

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCFile(CFile);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCStatBuf(CStatBuf);

/// Only libc can issue a stream permission. Standard streams are borrowed
/// from the process and may be acquired repeatedly, so they cannot be closed.
pub tracked struct FilePerm {
    ghost ptr: *mut CFile,
    ghost is_std: bool,
}

/// Exclusive permission for an open descriptor, consumed by close or fdopen.
pub tracked struct FdPerm {
    ghost fd: i32,
}

impl FilePerm {
    pub closed spec fn ptr(self) -> *mut CFile { self.ptr }
    pub closed spec fn is_std(self) -> bool { self.is_std }
}

impl FdPerm {
    pub closed spec fn fd(self) -> i32 { self.fd }
}

pub open spec fn cstr_valid(a: Arr<u8>) -> bool {
    &&& a.wf()
    &&& a.n > 0
    &&& exists|z: int| 0 <= z < a.n
        && (forall|k: int| 0 <= k <= z ==> #[trigger] a.init(k))
        && a.val(z) == 0u8
}

#[verifier::external_body]
pub fn c_stdin() -> (r: (*mut CFile, Tracked<FilePerm>))
    ensures
        r.0@.addr != 0,
        r.1@.ptr() == r.0,
        r.1@.is_std() == true,
{
    (unsafe { stdin }, Tracked::assume_new())
}

#[verifier::external_body]
pub fn c_stdout() -> (r: (*mut CFile, Tracked<FilePerm>))
    ensures
        r.0@.addr != 0,
        r.1@.ptr() == r.0,
        r.1@.is_std() == true,
{
    (unsafe { stdout }, Tracked::assume_new())
}

#[verifier::external_body]
pub fn c_stderr() -> (r: (*mut CFile, Tracked<FilePerm>))
    ensures
        r.0@.addr != 0,
        r.1@.ptr() == r.0,
        r.1@.is_std() == true,
{
    (unsafe { stderr }, Tracked::assume_new())
}

#[verifier::external_body]
pub fn c_fopen(
    path: *const u8,
    mode: *const u8,
    Tracked(_pa): Tracked<&Arr<u8>>,
    Tracked(_ma): Tracked<&Arr<u8>>,
) -> (r: (*mut CFile, Tracked<FilePerm>))
    requires
        cstr_valid(*_pa),
        _pa.base as *const u8 == path,
        cstr_valid(*_ma),
        _ma.base as *const u8 == mode,
    ensures
        r.1@.ptr() == r.0,
        !r.1@.is_std(),
{
    (unsafe { fopen(path, mode) }, Tracked::assume_new())
}

#[verifier::external_body]
pub fn c_fdopen_owned(
    fd: i32,
    mode: *const u8,
    Tracked(_fdp): Tracked<FdPerm>,
    Tracked(_ma): Tracked<&Arr<u8>>,
) -> (r: (*mut CFile, Tracked<FilePerm>))
    requires
        fd >= 0,
        _fdp.fd() == fd,
        cstr_valid(*_ma),
        _ma.base as *const u8 == mode,
    ensures
        r.1@.ptr() == r.0,
        !r.1@.is_std(),
{
    // POSIX leaves fd open on failure. Both CLI callers transfer ownership
    // unconditionally. Preserve the fdopen error across cleanup.
    let f = unsafe { fdopen(fd, mode) };
    if f.is_null() {
        unsafe {
            let saved = *__errno_location();
            close(fd);
            *__errno_location() = saved;
        }
    }
    (f, Tracked::assume_new())
}

#[verifier::external_body]
pub fn c_fclose(f: *mut CFile, Tracked(_fp): Tracked<FilePerm>) -> (r: i32)
    requires
        f@.addr != 0,
        _fp.ptr() == f,
        !_fp.is_std(),
{
    unsafe { fclose(f) }
}

/// C: `fread(buf, 1, n, f)`. Writes `r <= n` initialized bytes into `buf[0..r)`.
#[verifier::external_body]
pub fn c_fread(
    buf: *mut u8,
    n: usize,
    f: *mut CFile,
    Tracked(ba): Tracked<&mut Arr<u8>>,
    Tracked(fp): Tracked<&FilePerm>,
) -> (r: usize)
    requires
        f@.addr != 0,
        fp.ptr() == f,
        old(ba).wf(),
        old(ba).base == buf,
        n <= old(ba).n,
    ensures
        r <= n,
        final(ba).wf(),
        final(ba).base == old(ba).base,
        final(ba).n == old(ba).n,
        forall|k: int| 0 <= k < r ==> (#[trigger] final(ba).m[k]).is_init(),
        forall|k: int| r <= k < old(ba).n ==> #[trigger] final(ba).m[k] == old(ba).m[k],
{
    unsafe { fread(buf as *mut c_void, 1, n, f) }
}

/// C: `fwrite(buf, 1, n, f)`. Requires `buf[0..n)` to be initialized.
#[verifier::external_body]
pub fn c_fwrite(
    buf: *const u8,
    n: usize,
    f: *mut CFile,
    Tracked(ba): Tracked<&Arr<u8>>,
    Tracked(fp): Tracked<&FilePerm>,
) -> (r: usize)
    requires
        f@.addr != 0,
        fp.ptr() == f,
        ba.wf(),
        ba.base as *const u8 == buf,
        n <= ba.n,
        forall|k: int| 0 <= k < n ==> #[trigger] ba.init(k),
    ensures
        r <= n,
{
    unsafe { fwrite(buf as *const c_void, 1, n, f) }
}

#[verifier::external_body]
pub fn c_fgetc(f: *mut CFile, Tracked(fp): Tracked<&FilePerm>) -> (r: i32)
    requires
        f@.addr != 0,
        fp.ptr() == f,
    ensures
        r == -1 || (0 <= r <= 255),
{
    unsafe { fgetc(f) }
}

#[verifier::external_body]
pub fn c_fputc(c: i32, f: *mut CFile, Tracked(fp): Tracked<&FilePerm>) -> (r: i32)
    requires
        f@.addr != 0,
        fp.ptr() == f,
        0 <= c <= 255,
{
    unsafe { fputc(c, f) }
}

#[verifier::external_body]
pub fn c_ungetc(c: i32, f: *mut CFile, Tracked(fp): Tracked<&FilePerm>) -> (r: i32)
    requires
        f@.addr != 0,
        fp.ptr() == f,
        0 <= c <= 255,
{
    unsafe { ungetc(c, f) }
}

#[verifier::external_body]
pub fn c_ferror(f: *mut CFile, Tracked(fp): Tracked<&FilePerm>) -> (r: i32)
    requires
        f@.addr != 0,
        fp.ptr() == f,
{
    unsafe { ferror(f) }
}

#[verifier::external_body]
pub fn c_fflush(f: *mut CFile, Tracked(fp): Tracked<&FilePerm>) -> (r: i32)
    requires
        f@.addr != 0,
        fp.ptr() == f,
{
    unsafe { fflush(f) }
}

#[verifier::external_body]
pub fn c_rewind(f: *mut CFile, Tracked(fp): Tracked<&FilePerm>)
    requires
        f@.addr != 0,
        fp.ptr() == f,
{
    unsafe { rewind(f) }
}

#[verifier::external_body]
pub fn c_fileno(f: *mut CFile, Tracked(fp): Tracked<&FilePerm>) -> (r: i32)
    requires
        f@.addr != 0,
        fp.ptr() == f,
{
    unsafe { fileno(f) }
}

#[verifier::external_body]
pub fn c_open_excl(
    path: *const u8,
    oflag: i32,
    mode: u32,
    Tracked(_pa): Tracked<&Arr<u8>>,
) -> (r: (i32, Tracked<FdPerm>))
    requires
        cstr_valid(*_pa),
        _pa.base as *const u8 == path,
    ensures
        r.1@.fd() == r.0,
{
    let fd = unsafe { open(path.cast(), oflag, mode) };
    (fd, Tracked::assume_new())
}

#[verifier::external_body]
pub fn c_close(fd: i32, Tracked(_fdp): Tracked<FdPerm>) -> (r: i32)
    requires
        fd >= 0,
        _fdp.fd() == fd,
{
    unsafe { close(fd) }
}

#[verifier::external_body]
pub fn c_remove(path: *const u8, Tracked(_pa): Tracked<&Arr<u8>>) -> (r: i32)
    requires
        cstr_valid(*_pa),
        _pa.base as *const u8 == path,
{
    unsafe { remove(path) }
}

#[verifier::external_body]
pub fn c_isatty(fd: i32) -> (r: i32) {
    unsafe { isatty(fd) }
}

#[verifier::external_body]
pub fn c_fchmod(fd: i32, mode: u32) -> (r: i32) {
    unsafe { fchmod(fd, mode) }
}

#[verifier::external_body]
pub fn c_fchown(fd: i32, owner: u32, group: u32) -> (r: i32) {
    unsafe { fchown(fd, owner, group) }
}

#[verifier::external_body]
pub fn c_utime(
    path: *const u8,
    actime: i64,
    modtime: i64,
    Tracked(_pa): Tracked<&Arr<u8>>,
) -> (r: i32)
    requires
        cstr_valid(*_pa),
        _pa.base as *const u8 == path,
{
    let u = UtimBuf { actime, modtime };
    unsafe { utime(path, &u) }
}

/// C: `stat(path, buf)`. `buf` is guaranteed initialized ONLY when `r == 0`
/// (catches patches/cli-0002 uninitialized `st_mode` read).
#[verifier::external_body]
pub fn c_stat(
    path: *const u8,
    buf: &mut MaybeUninit<CStatBuf>,
    Tracked(_pa): Tracked<&Arr<u8>>,
) -> (r: i32)
    requires
        cstr_valid(*_pa),
        _pa.base as *const u8 == path,
    ensures
        r == 0 ==> final(buf).mem_contents().is_init(),
{
    buf.write(CStatBuf { raw: [0; 256] });
    unsafe { stat(path, buf.as_mut_ptr() as *mut c_void) }
}

/// C: `lstat(path, buf)`. `buf` is guaranteed initialized ONLY when `r == 0`.
#[verifier::external_body]
pub fn c_lstat(
    path: *const u8,
    buf: &mut MaybeUninit<CStatBuf>,
    Tracked(_pa): Tracked<&Arr<u8>>,
) -> (r: i32)
    requires
        cstr_valid(*_pa),
        _pa.base as *const u8 == path,
    ensures
        r == 0 ==> final(buf).mem_contents().is_init(),
{
    buf.write(CStatBuf { raw: [0; 256] });
    unsafe { lstat(path, buf.as_mut_ptr() as *mut c_void) }
}

#[verifier::external_body]
pub fn stat_mode(buf: &CStatBuf) -> (r: u32) {
    stat_read_u32(buf, 24)
}

#[verifier::external_body]
pub fn stat_nlink(buf: &CStatBuf) -> (r: u64) {
    stat_read_u64(buf, 16)
}

#[verifier::external_body]
pub fn stat_uid(buf: &CStatBuf) -> (r: u32) {
    stat_read_u32(buf, 28)
}

#[verifier::external_body]
pub fn stat_gid(buf: &CStatBuf) -> (r: u32) {
    stat_read_u32(buf, 32)
}

#[verifier::external_body]
pub fn stat_atime(buf: &CStatBuf) -> (r: i64) {
    stat_read_i64(buf, 72)
}

#[verifier::external_body]
pub fn stat_mtime(buf: &CStatBuf) -> (r: i64) {
    stat_read_i64(buf, 88)
}

#[verifier::external_body]
pub fn c_errno() -> (r: i32) {
    unsafe { *__errno_location() }
}

#[verifier::external_body]
pub fn c_write_stderr_bytes(s: &[u8]) {
    unsafe {
        let _ = fwrite(s.as_ptr() as *const c_void, 1, s.len(), stderr);
    }
}

#[verifier::external_body]
pub fn c_exit(status: i32) -> ! {
    unsafe { exit(status) }
}

} // verus!
