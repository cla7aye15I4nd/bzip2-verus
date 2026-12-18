// Minimal TCB crate for OS / libc / C allocator FFI specifications.
// All `external_body` / `external_type_specification` / `assume_specification`
// items for the entire bzip2-verus project live exclusively in this crate so
// that every bzip2 business-logic crate can be verified with `--no-cheating`.
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

use core::ffi::c_void;
use vstd::prelude::*;
use vstd::raw_ptr::*;

unsafe extern "C" {
    fn malloc(size: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}

unsafe extern "C" fn c_default_bzalloc(_opaque: *mut c_void, items: i32, size: i32) -> *mut c_void {
    unsafe { malloc((items as usize) * (size as usize)) }
}

unsafe extern "C" fn c_default_bzfree(_opaque: *mut c_void, addr: *mut c_void) {
    if !addr.is_null() {
        unsafe { free(addr) }
    }
}

fn mk_default_alloc() -> AllocFn {
    AllocFn(Some(c_default_bzalloc))
}

fn mk_default_free() -> FreeFn {
    FreeFn(Some(c_default_bzfree))
}

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCVoid(c_void);

// `void *(*bzalloc)(void *,int,int)` and `void (*bzfree)(void *,void *)`:
// Verus has no function pointer types, so they are opaque to it.
#[verifier::external_body]
#[repr(transparent)]
pub struct AllocFn(pub Option<unsafe extern "C" fn(*mut c_void, i32, i32) -> *mut c_void>);

#[verifier::external_body]
#[repr(transparent)]
pub struct FreeFn(pub Option<unsafe extern "C" fn(*mut c_void, *mut c_void)>);

impl AllocFn {
    #[verifier::external_body]
    pub fn is_null(&self) -> (r: bool) {
        self.0.is_none()
    }

    #[verifier::external_body]
    pub fn default_alloc() -> (r: AllocFn) {
        mk_default_alloc()
    }
}

impl FreeFn {
    #[verifier::external_body]
    pub fn is_null(&self) -> (r: bool) {
        self.0.is_none()
    }

    #[verifier::external_body]
    pub fn default_free() -> (r: FreeFn) {
        mk_default_free()
    }
}

// bzlib.h:46-64
#[repr(C)]
pub struct BzStream {
    pub next_in: *mut i8,
    pub avail_in: u32,
    pub total_in_lo32: u32,
    pub total_in_hi32: u32,
    pub next_out: *mut i8,
    pub avail_out: u32,
    pub total_out_lo32: u32,
    pub total_out_hi32: u32,
    pub state: *mut c_void,
    pub bzalloc: AllocFn,
    pub bzfree: FreeFn,
    pub opaque: *mut c_void,
}

/// C: `BZALLOC(nnn)` = `(strm->bzalloc)(strm->opaque,(nnn),1)`.
/// TRUSTED: the allocator returns NULL or `n` fresh bytes, 8-byte aligned
/// (as malloc does on x86_64).
#[verifier::external_body]
pub fn call_bzalloc(strm: &BzStream, n: i32) -> (r: (*mut u8, Tracked<PointsToRaw>))
    requires
        n > 0,
    ensures
        r.0@.metadata == (),
        r.0@.addr != 0 ==> {
            &&& r.1@.is_range(r.0.addr() as int, n as int)
            &&& r.1@.provenance() == r.0@.provenance
            &&& r.0.addr() + n < usize::MAX
            &&& r.0.addr() as int % 8 == 0
        },
{
    let f = strm.bzalloc.0.unwrap();
    let p = unsafe { f(strm.opaque, n, 1) };
    (p as *mut u8, Tracked::assume_new())
}

/// C: `BZFREE(p)` = `(strm->bzfree)(strm->opaque, p)` when `p != NULL`.
/// TRUSTED: consumes the `PointsToRaw` permission so `p` cannot be used or freed again.
#[verifier::external_body]
pub fn call_bzfree(strm: &BzStream, p: *mut u8, Tracked(_raw): Tracked<PointsToRaw>)
    requires
        p@.addr != 0,
{
    let f = strm.bzfree.0.unwrap();
    unsafe { f(strm.opaque, p as *mut c_void) };
}

/// C: `malloc(n)`.
/// TRUSTED: returns NULL or `n` fresh 8-byte aligned bytes.
#[verifier::external_body]
pub fn c_malloc(n: usize) -> (r: (*mut u8, Tracked<PointsToRaw>))
    requires
        n > 0,
        n <= isize::MAX as usize,
    ensures
        r.0@.metadata == (),
        r.0@.addr != 0 ==> {
            &&& r.1@.is_range(r.0.addr() as int, n as int)
            &&& r.1@.provenance() == r.0@.provenance
            &&& r.0.addr() + n < usize::MAX
            &&& r.0.addr() as int % 8 == 0
        },
{
    let p = unsafe { malloc(n) };
    (p as *mut u8, Tracked::assume_new())
}

/// C: `if (p != NULL) free(p)`.
/// TRUSTED: consumes the `PointsToRaw` permission.
#[verifier::external_body]
pub fn c_free(p: *mut u8, Tracked(_raw): Tracked<PointsToRaw>)
    requires
        p@.addr != 0,
{
    unsafe { free(p as *mut c_void) };
}

} // verus!

const _: () = {
    use core::mem::{align_of, offset_of, size_of};
    assert!(size_of::<BzStream>() == 80);
    assert!(align_of::<BzStream>() == 8);
    assert!(offset_of!(BzStream, bzalloc) == 56);
    assert!(offset_of!(BzStream, opaque) == 72);
};
