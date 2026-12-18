// Trusted contracts for libc allocation. The immutable allocation metadata
// is shared by clients that call other allocators through FFI.
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

use core::ffi::c_void;
use vstd::prelude::*;
use vstd::raw_ptr::*;

unsafe extern "C" {
    fn malloc(size: usize) -> *mut c_void;
    fn free(ptr: *mut c_void);
}

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExCVoid(c_void);

pub enum Allocator {
    Libc,
    Callback,
}

// A fresh provenance identifies one allocation even after address reuse.
// Splitting raw permissions does not change the original base or extent.
uninterp spec fn allocation(prov: Provenance) -> (usize, int, Allocator);

pub open spec fn allocated_by(p: *mut u8, n: int, allocator: Allocator) -> bool {
    n > 0 && allocation_size(p) == n && base_and_allocator(p) == (p.addr(), allocator)
}

pub open spec fn malloc_block(p: *mut u8, n: int) -> bool {
    allocated_by(p, n, Allocator::Libc)
}

pub closed spec fn base_and_allocator(p: *mut u8) -> (usize, Allocator) {
    let info = allocation(p@.provenance);
    (info.0, info.2)
}

pub closed spec fn allocation_size(p: *mut u8) -> int {
    allocation(p@.provenance).1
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
            &&& malloc_block(r.0, n as int)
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
        malloc_block(p, allocation_size(p)),
        _raw.provenance() == p@.provenance,
        _raw.is_range(p.addr() as int, allocation_size(p)),
{
    unsafe { free(p as *mut c_void) };
}

} // verus!
