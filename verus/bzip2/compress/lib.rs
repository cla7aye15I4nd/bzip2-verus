// generateMTFValues of bzip2 compress.c in Verus: the crate root, the checked
// entry, and the extern "C" boundary (the only trusted code; NOTES.md).
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

pub use verus_common::arr;
pub mod bits;
pub mod block;
pub mod compress;
pub use verus_common::estate;
pub mod mem;
pub mod send;

use arr::*;
use bits::*;
use block::*;
use compress::*;
use estate::*;
use mem::*;
use send::*;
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

/// What the C boundary hands over for sendMTFValues.
pub open spec fn boundary_send(e: EState, lo: Arr<u16>, z: Arr<u8>) -> bool {
    1 <= e.blockSize100k <= 9 ==> {
        let n = 100000 * e.blockSize100k;
        &&& lo.wf()
        &&& lo.base == e.mtfv
        &&& lo.n == 2 * n
        &&& z.wf()
        &&& z.base == e.block
        &&& z.n == 4 * (n + 34)
        &&& ini(e.nMTF)
        &&& ini(e.nInUse)
        &&& ini(e.verbosity)
        &&& ini(e.zbits)
        &&& ini(e.numZ)
        &&& ini(e.bsLive)
        &&& ini(e.bsBuff)
        &&& (0 <= e.nblock <= z.n ==> val(e.zbits) == elem(z.base, e.nblock as int))
        &&& forall|c: int| #![trigger lo.m[c]] 0 <= c < val(e.nMTF) && c < lo.n ==> lo.init(c)
        &&& forall|k: int| #![trigger e.mtfFreq[k]] 0 <= k < val(e.nInUse) + 2 && k < 258 ==> ini(
            e.mtfFreq[k],
        )
        &&& forall|k: int|
            #![trigger z.m[k]]
            0 <= e.nblock && e.nblock <= k && k < e.nblock + val(e.numZ) && k < z.n ==> z.init(k)
    }
}

/// Checks at run time the value preconditions of sendMTFValues, then runs it.
#[verifier::loop_isolation(false)]
pub fn sendMTFValues_checked(
    s: *mut EState,
    Tracked(sp): Tracked<&mut PointsTo<EState>>,
    Tracked(lo): Tracked<&Arr<u16>>,
    Tracked(z): Tracked<&mut Arr<u8>>,
) -> (r: i32)
    requires
        old(sp).ptr() == s,
        old(sp).is_init(),
        boundary_send(old(sp).value(), *lo, *old(z)),
    ensures
        final(sp).ptr() == s,
        final(sp).is_init(),
        r == 0 || r == -1,
{
    let e: &EState = ptr_ref(s, Tracked(&*sp));
    let bs = e.blockSize100k;
    if bs < 1 || bs > 9 {
        return -1;
    }
    let n: i32 = 100000 * bs;
    let zn: i32 = 4 * (n + 34);
    let nb: i32 = e.nblock;
    if nb < 0 || nb > zn {
        return -1;
    }
    let nMTF: i32 = fld(&e.nMTF);
    if nMTF < 1 || nMTF > 900000 || nMTF > 2 * n {
        return -1;
    }
    let nInUse: i32 = fld(&e.nInUse);
    if nInUse < 0 || nInUse > 256 {
        return -1;
    }
    let numZ: i32 = fld(&e.numZ);
    if numZ < 0 || numZ > zn - nb {
        return -1;
    }
    let bsLive: i32 = fld(&e.bsLive);
    if bsLive < 0 || bsLive > 31 {
        return -1;
    }
    let room_bits: i64 = 8 * ((zn - nb) as i64) - (8 * (numZ as i64) + (bsLive as i64));
    let need_bits: i64 = 51404 + 23 * (nMTF as i64);
    if room_bits < need_bits {
        return -1;
    }
    let mtfv = e.mtfv;
    let mut c: i32 = 0;
    while c < nMTF
        invariant
            0 <= c <= nMTF,
            forall|q: int|
                #![trigger lo.m[q]]
                0 <= q < c ==> lo.init(q) && (lo.val(q) as int) <= nInUse + 1,
        decreases nMTF - c,
    {
        if (rd(mtfv, c as usize, Tracked(lo)) as i32) > nInUse + 1 {
            return -1;
        }
        c = c + 1;
    }
    let mut k: i32 = 0;
    while k < nInUse + 2
        invariant
            0 <= k <= nInUse + 2,
            forall|q: int|
                #![trigger e.mtfFreq[q]]
                0 <= q < k ==> ini(e.mtfFreq[q]) && 0 <= val(e.mtfFreq[q]) <= nMTF,
        decreases nInUse + 2 - k,
    {
        let f = at(&e.mtfFreq, k as usize);
        if f < 0 || f > nMTF {
            return -1;
        }
        k = k + 1;
    }
    sendMTFValues(s, Tracked(&mut *sp), Tracked(lo), Tracked(&mut *z), Ghost(nb as int));
    0
}

/// What the C boundary hands over for BZ2_compressBlock.
pub open spec fn boundary_cb(e: EState, a1: Arr<u32>, a2: Arr<u8>, ft: Arr<u32>) -> bool {
    1 <= e.blockSize100k <= 9 ==> {
        let n = 100000 * e.blockSize100k;
        &&& ini(e.arr1)
        &&& val(e.arr1) == e.ptr
        &&& a1.wf()
        &&& a1.base == e.ptr
        &&& a1.n == n
        &&& alias_ok(e.ptr, e.mtfv, n)
        &&& ini(e.arr2)
        &&& val(e.arr2) as *mut u8 == e.block
        &&& val(e.arr2)@.metadata == ()
        &&& a2.wf()
        &&& a2.base == e.block
        &&& a2.n == 4 * (n + 34)
        &&& ini(e.ftab)
        &&& ft.wf()
        &&& ft.base == val(e.ftab)
        &&& ft.n == 65537
        &&& forall|k: int| #![trigger a2.m[k]] 0 <= k < e.nblock && k < a2.n ==> a2.init(k)
        &&& ini(e.workFactor)
        &&& ini(e.verbosity)
        &&& ini(e.blockNo)
        &&& ini(e.blockCRC)
        &&& ini(e.combinedCRC)
        &&& ini(e.firstBlock)
        &&& ini(e.numZ)
        &&& (val(e.firstBlock) == 0 ==> ini(e.bsLive) && ini(e.bsBuff))
    }
}

/// Checks at run time the value preconditions of BZ2_compressBlock, then runs it.
#[verifier::loop_isolation(false)]
pub fn BZ2_compressBlock_checked(
    s: *mut EState,
    is_last_block: u8,
    Tracked(sp): Tracked<&mut PointsTo<EState>>,
    Tracked(a1): Tracked<&mut Arr<u32>>,
    Tracked(a2): Tracked<&mut Arr<u8>>,
    Tracked(ft): Tracked<&mut Arr<u32>>,
) -> (r: i32)
    requires
        old(sp).ptr() == s,
        old(sp).is_init(),
        boundary_cb(old(sp).value(), *old(a1), *old(a2), *old(ft)),
    ensures
        final(sp).ptr() == s,
        final(sp).is_init(),
        r == 0 || r == -1,
{
    let e: &EState = ptr_ref(s, Tracked(&*sp));
    let bs = e.blockSize100k;
    if bs < 1 || bs > 9 {
        return -1;
    }
    let n: i32 = 100000 * bs;
    let nblock: i32 = e.nblock;
    if nblock < 0 || nblock > n - 14 {
        return -1;
    }
    let wf: i32 = fld(&e.workFactor);
    if wf < 1 || wf > 250 {
        return -1;
    }
    if (fld(&e.arr2).addr() % 4) != 0 {
        return -1;
    }
    if fld(&e.numZ) != 0 {
        return -1;
    }
    if fld(&e.firstBlock) == 0 {
        let bsl = fld(&e.bsLive);
        if bsl < 0 || bsl > 31 {
            return -1;
        }
    }
    let block = e.block;
    let mut k: i32 = 0;
    while k < nblock
        invariant
            0 <= k <= nblock,
            forall|q: int| #![trigger a2.m[q]] 0 <= q < k ==> e.inUse[a2.val(q) as int] != 0,
        decreases nblock - k,
    {
        if e.inUse[rd(block, k as usize, Tracked(&*a2)) as usize] == 0 {
            return -1;
        }
        k = k + 1;
    }
    BZ2_compressBlock(
        s,
        is_last_block,
        Tracked(&mut *sp),
        Tracked(&mut *a1),
        Tracked(&mut *a2),
        Tracked(&mut *ft),
    );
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

/// TRUSTED (the C boundary, not verified): `void sendMTFValues(EState* s)`
/// with a status.
#[unsafe(no_mangle)]
pub extern "C" fn verus_sendMTFValues(s: *mut EState) -> i32 {
    sendMTFValues_checked(s, Tracked::assume_new(), Tracked::assume_new(), Tracked::assume_new())
}

/// TRUSTED (the C boundary, not verified): `void BZ2_compressBlock(EState* s, Bool is_last_block)`
/// with a status.
#[unsafe(no_mangle)]
pub extern "C" fn verus_compressBlock(s: *mut EState, is_last_block: u8) -> i32 {
    BZ2_compressBlock_checked(
        s,
        is_last_block,
        Tracked::assume_new(),
        Tracked::assume_new(),
        Tracked::assume_new(),
        Tracked::assume_new(),
    )
}
