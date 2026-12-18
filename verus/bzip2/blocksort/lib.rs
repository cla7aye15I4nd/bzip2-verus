// BZ2_blockSort (blocksort.c) in Verus: crate root, checked entries, and
// extern "C" boundaries (trusted).
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

pub use verus_common::arr;
pub mod block_sort;
pub use verus_common::estate;
pub mod fallback;
pub mod fallback_mem;
pub mod fallback_spec;
pub mod gtu;
pub mod main_sort;
pub mod main_sort_proof;
pub mod qsort;
pub mod shell_proof;
pub mod spec;

use crate::arr::*;
use crate::block_sort::*;
use crate::estate::*;
use crate::main_sort::*;
use crate::spec::*;
use vstd::prelude::*;
use vstd::raw_ptr::*;

verus! {

broadcast use {
    vstd::raw_ptr::group_raw_ptr_axioms,
    vstd::layout::layout_of_primitives,
    vstd::set_lib::range_set_properties,
};

/// What the C boundary hands over for mainSort: for 10000 <= nblock <= 899986,
/// ptr[0..nblock), block[0..nblock+34) (with [0..nblock) written),
/// quadrant[0..nblock+34), and ftab[0..65537).
pub open spec fn boundary_mainSort(
    pa: Arr<u32>,
    ptr: *mut u32,
    ba: Arr<u8>,
    block: *mut u8,
    qa: Arr<u16>,
    quadrant: *mut u16,
    fa: Arr<u32>,
    ftab: *mut u32,
    nblock: int,
) -> bool {
    nb_ok(nblock) ==> {
        &&& pa_ok(pa, ptr, nblock)
        &&& ba.wf()
        &&& ba.base == block
        &&& ba.n >= nblock + 34
        &&& forall|k: int| #![trigger ba.m[k]] 0 <= k < nblock ==> ba.init(k)
        &&& qa.wf()
        &&& qa.base == quadrant
        &&& qa.n >= nblock + 34
        &&& fa.wf()
        &&& fa.base == ftab
        &&& fa.n >= 65537
    }
}

/// Checks at run time the value part of mainSort's precondition
/// (10000 <= nblock <= 899986 and *budget >= 0), then calls mainSort.
/// 0: done; -1: preconditions not met, nothing done.
pub fn mainSort_checked(
    ptr: *mut u32,
    block: *mut u8,
    quadrant: *mut u16,
    ftab: *mut u32,
    nblock: i32,
    verb: i32,
    budget: &mut i32,
    Tracked(pa): Tracked<&mut Arr<u32>>,
    Tracked(ba): Tracked<&mut Arr<u8>>,
    Tracked(qa): Tracked<&mut Arr<u16>>,
    Tracked(fa): Tracked<&mut Arr<u32>>,
) -> (r: i32)
    requires
        boundary_mainSort(*old(pa), ptr, *old(ba), block, *old(qa), quadrant, *old(fa), ftab, nblock as int),
    ensures
        r == 0 || r == -1,
        r == 0 ==> {
            &&& nb_ok(nblock as int)
            &&& pa_ok(*final(pa), ptr, nblock as int)
            &&& range_ok(*final(pa), 0, nblock as int - 1, nblock as int)
            &&& bq_ok(*final(ba), block, *final(qa), quadrant, nblock as int)
            &&& forall|k: int| #![trigger final(ba).m[k]] 0 <= k < nblock ==> final(ba).m[k] == old(ba).m[k]
        },
{
    if nblock < 10000 || nblock > 899986 || *budget < 0 {
        return -1;
    }
    mainSort(ptr, block, quadrant, ftab, nblock, verb, budget, Tracked(pa), Tracked(ba), Tracked(qa), Tracked(fa));
    0
}

/// What the C boundary hands over for BZ2_blockSort: valid EState fields and
/// disjoint permissions for arr1, arr2, ftab whenever the value checks pass.
pub open spec fn boundary_blockSort(
    e: EState,
    a1: Arr<u32>,
    a2: Arr<u8>,
    ft: Arr<u32>,
) -> bool {
    let n = 100000 * e.blockSize100k;
    &&& ini(e.arr1)
    &&& ini(e.arr2)
    &&& ini(e.ftab)
    &&& ini(e.workFactor)
    &&& ini(e.verbosity)
    &&& (1 <= e.blockSize100k <= 9
        && 1 <= e.nblock <= n - 14
        && val(e.arr1).addr() == e.ptr.addr()
        && val(e.arr2).addr() == e.block.addr()
        && val(e.arr2).addr() as int % 4 == 0) ==> block_sort_pre(e, a1, a2, ft)
}

/// Checks at run time the value part of BZ2_blockSort's precondition, then
/// calls BZ2_blockSort. 0: done; -1: preconditions not met, nothing done.
pub fn blockSort_checked(
    s: *mut EState,
    Tracked(sp): Tracked<&mut PointsTo<EState>>,
    Tracked(a1): Tracked<&mut Arr<u32>>,
    Tracked(a2): Tracked<&mut Arr<u8>>,
    Tracked(ft): Tracked<&mut Arr<u32>>,
) -> (r: i32)
    requires
        old(sp).ptr() == s,
        old(sp).is_init(),
        boundary_blockSort(old(sp).value(), *old(a1), *old(a2), *old(ft)),
    ensures
        r == 0 || r == -1,
        final(sp).ptr() == s,
        final(sp).is_init(),
        r == 0 ==> {
            &&& block_sort_pre(old(sp).value(), *old(a1), *old(a2), *old(ft))
            &&& final(sp).value() == (EState { origPtr: final(sp).value().origPtr, ..old(sp).value() })
            &&& perm_ok(*final(a1), old(sp).value().nblock as int)
            &&& forall|k: int|
                #![trigger final(a2).m[k]]
                0 <= k < old(sp).value().nblock ==> final(a2).init(k) && final(a2).val(k) == old(a2).val(k)
            &&& ini(final(sp).value().origPtr)
            &&& 0 <= val(final(sp).value().origPtr) < old(sp).value().nblock
        },
{
    let ok: bool;
    {
        let e: &EState = ptr_ref(s, Tracked(&*sp));
        let bs = e.blockSize100k;
        if bs < 1 || bs > 9 {
            ok = false;
        } else {
            let n = 100000 * bs;
            let nb = e.nblock;
            let arr1 = unsafe { e.arr1.assume_init() };
            let arr2 = unsafe { e.arr2.assume_init() };
            ok = nb >= 1
                && nb <= n - 14
                && arr1.addr() == e.ptr.addr()
                && arr2.addr() == e.block.addr()
                && (arr2.addr() % 4) == 0;
        }
    }
    if !ok {
        return -1;
    }
    BZ2_blockSort(s, Tracked(sp), Tracked(a1), Tracked(a2), Tracked(ft));
    0
}

} // verus!

/// TRUSTED (the C boundary, not verified): `BZ2_blockSort` with a status.
/// The C caller passes a valid non-null EState pointer with initialized fields
/// and disjoint arr1, arr2, ftab allocations matching bzlib_private.h.
#[unsafe(no_mangle)]
pub extern "C" fn verus_blockSort(s: *mut EState) -> i32 {
    if s.is_null() {
        return -1;
    }
    unsafe {
        blockSort_checked(
            s,
            Tracked::assume_new(),
            Tracked::assume_new(),
            Tracked::assume_new(),
            Tracked::assume_new(),
        )
    }
}

/// TRUSTED (the C boundary, not verified): `mainSort` with a status.
/// The C caller passes disjoint arrays ptr[0..nblock), block[0..nblock+34)
/// (with block[0..nblock) initialized), quadrant[0..nblock+34), ftab[0..65537),
/// and a non-null budget pointer, and does not touch them during the call.
#[unsafe(no_mangle)]
pub extern "C" fn verus_mainSort(
    ptr: *mut u32,
    block: *mut u8,
    quadrant: *mut u16,
    ftab: *mut u32,
    nblock: i32,
    verb: i32,
    budget: *mut i32,
) -> i32 {
    if budget.is_null() {
        return -1;
    }
    unsafe {
        mainSort_checked(
            ptr,
            block,
            quadrant,
            ftab,
            nblock,
            verb,
            &mut *budget,
            Tracked::assume_new(),
            Tracked::assume_new(),
            Tracked::assume_new(),
            Tracked::assume_new(),
        )
    }
}
