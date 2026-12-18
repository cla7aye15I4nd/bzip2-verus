// generateMTFValues of bzip2 compress.c in Verus: the crate root, the checked
// entry, and the extern "C" boundary (the only trusted code; NOTES.md).
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

#[path = "../common/arr.rs"]
pub mod arr;
pub mod compress;
#[path = "../common/estate.rs"]
pub mod estate;
pub mod mem;

use arr::*;
use compress::*;
use estate::*;
use mem::*;
use vstd::prelude::*;
use vstd::raw_ptr::*;

verus! {

broadcast use {vstd::raw_ptr::group_raw_ptr_axioms, vstd::layout::layout_of_primitives};

/// What the C boundary hands over (assumed, see NOTES.md): the EState behind
/// s, and, for a block size in 1..9, the allocations of BZ2_bzCompressInit:
/// arr1 of n = 100000 * blockSize100k u32 cells, viewed by ptr and mtfv, and
/// arr2 of (n + BZ_N_OVERSHOOT) * 4 bytes, viewed by block; ptr[0 .. nblock)
/// and block[0 .. nblock) are written (as far as the arrays reach).
pub open spec fn boundary(e: EState, a1: Arr<u32>, a2: Arr<u8>) -> bool {
    1 <= e.blockSize100k <= 9 ==> {
        &&& a1.wf()
        &&& a1.base == e.ptr
        &&& a1.n == 100000 * e.blockSize100k
        &&& alias_ok(e.ptr, e.mtfv, a1.n as int)
        &&& a2.wf()
        &&& a2.base == e.block
        &&& a2.n == 4 * (100000 * e.blockSize100k + 34)
        &&& forall|k: int| #![trigger a1.m[k]] 0 <= k < e.nblock && k < a1.n ==> a1.init(k)
        &&& forall|k: int| #![trigger a2.m[k]] 0 <= k < e.nblock && k < a2.n ==> a2.init(k)
    }
}

/// Checks at run time the part of `pre` that is about values (block size,
/// nblock, ptr in range, block bytes marked in use), then runs
/// generateMTFValues. 0: done; -1: the state does not meet `pre`, nothing done.
#[verifier::loop_isolation(false)]
pub fn generateMTFValues_checked(
    s: *mut EState,
    Tracked(sp): Tracked<&mut PointsTo<EState>>,
    Tracked(a1): Tracked<Arr<u32>>,
    Tracked(a2): Tracked<&Arr<u8>>,
) -> (r: i32)
    requires
        old(sp).ptr() == s,
        old(sp).is_init(),
        boundary(old(sp).value(), a1, *a2),
    ensures
        final(sp).ptr() == s,
        final(sp).is_init(),
        r == 0 || r == -1,
{
    let e: &EState = ptr_ref(s, Tracked(&*sp));
    let bs = e.blockSize100k;
    let nblock = e.nblock;
    let ptr = e.ptr;
    let block = e.block;
    if bs < 1 || bs > 9 {
        return -1;
    }
    let n: i32 = 100000 * bs;
    if nblock < 0 || nblock > n {
        return -1;
    }
    let mut k: i32 = 0;
    while k < nblock
        invariant
            0 <= k <= nblock,
            forall|q: int| #![trigger a1.m[q]] 0 <= q < k ==> (a1.val(q) as int) < nblock,
            forall|q: int| #![trigger a2.m[q]] 0 <= q < k ==> e.inUse[a2.val(q) as int] != 0,
        decreases nblock - k,
    {
        if rd(ptr, k as usize, Tracked(&a1)) >= nblock as u32 {
            return -1;
        }
        if e.inUse[rd(block, k as usize, Tracked(a2)) as usize] == 0 {
            return -1;
        }
        k = k + 1;
    }
    let Tracked(out) = generateMTFValues(s, Tracked(&mut *sp), Tracked(a1), Tracked(a2));
    0
}

} // verus!

/// TRUSTED (the C boundary, not verified): `void generateMTFValues(EState* s)`
/// with a status. The C caller passes an EState as BZ2_compressBlock does,
/// with `boundary` (lib.rs) true of it; it does not touch the EState, arr1 or
/// arr2 during the call. The permissions are made out of nothing here.
#[unsafe(no_mangle)]
pub extern "C" fn verus_generateMTFValues(s: *mut EState) -> i32 {
    generateMTFValues_checked(s, Tracked::assume_new(), Tracked::assume_new(), Tracked::assume_new())
}
