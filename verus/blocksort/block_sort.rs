// BZ2_blockSort (blocksort.c:1031-1096 of build/src/blocksort.c),
// translated statement by statement.
use crate::arr::*;
use crate::estate::*;
use crate::fallback::*;
use crate::fallback_mem::*;
use crate::fallback_spec::*;
use crate::main_sort::*;
use crate::spec::*;
use core::mem::MaybeUninit;
use vstd::prelude::*;
use vstd::raw_ptr::*;
use vstd::std_specs::maybe_uninit::MaybeUninitAdditionalSpecFns;

verus! {

broadcast use {
    vstd::raw_ptr::group_raw_ptr_axioms,
    vstd::layout::layout_of_primitives,
    vstd::set_lib::range_set_properties,
};

#[inline(always)]
fn fld<T: Copy>(m: &MaybeUninit<T>) -> (v: T)
    requires
        ini(*m),
    ensures
        v == val(*m),
{
    unsafe { m.assume_init() }
}

#[inline(always)]
fn mk<T>(v: T) -> (m: MaybeUninit<T>)
    ensures
        ini(m),
        val(m) == v,
{
    MaybeUninit::new(v)
}

/// What BZ2_blockSort needs of the state (matching BZ2_compressBlock's call site).
pub open spec fn block_sort_pre(e: EState, a1: Arr<u32>, a2: Arr<u8>, ft: Arr<u32>) -> bool {
    let n = 100000 * e.blockSize100k;
    &&& 1 <= e.blockSize100k <= 9
    // arr1 holds n u32 cells and ptr == arr1
    &&& ini(e.arr1)
    &&& val(e.arr1) == e.ptr
    &&& a1.wf()
    &&& a1.base == e.ptr
    &&& a1.n == n
    // arr2 holds (n + 34) * 4 bytes, 4-byte aligned, and block == (UChar*)arr2
    &&& ini(e.arr2)
    &&& val(e.arr2) as *mut u8 == e.block
    &&& val(e.arr2)@.metadata == ()
    &&& val(e.arr2).addr() as int % 4 == 0
    &&& a2.wf()
    &&& a2.base == e.block
    &&& a2.n == 4 * (n + 34)
    // ftab holds 65537 u32 cells (cells may be uninitialized)
    &&& ini(e.ftab)
    &&& ft.wf()
    &&& ft.base == val(e.ftab)
    &&& ft.n == 65537
    // 1 <= nblock <= n - 14; block[0 .. nblock) initialized
    &&& 1 <= e.nblock <= n - 14
    &&& forall|k: int| #![trigger a2.m[k]] 0 <= k < e.nblock ==> a2.init(k)
    // workFactor and verbosity initialized
    &&& ini(e.workFactor)
    &&& ini(e.verbosity)
}

/// ptr[0 .. nb) is written and a permutation of 0 .. nb-1 (in range and injective).
pub open spec fn perm_ok(a1: Arr<u32>, nb: int) -> bool {
    &&& forall|k: int| #![trigger a1.m[k]] 0 <= k < nb ==> a1.init(k) && (a1.val(k) as int) < nb
    &&& forall|k1: int, k2: int|
        #![trigger a1.m[k1], a1.m[k2]]
        0 <= k1 < nb && 0 <= k2 < nb && k1 != k2 ==> a1.val(k1) != a1.val(k2)
}

/* C, blocksort.c:1031-1096
void BZ2_blockSort ( EState* s )
*/
pub fn BZ2_blockSort(
    s: *mut EState,
    Tracked(sp): Tracked<&mut PointsTo<EState>>,
    Tracked(a1): Tracked<&mut Arr<u32>>,
    Tracked(a2): Tracked<&mut Arr<u8>>,
    Tracked(ft): Tracked<&mut Arr<u32>>,
)
    requires
        old(sp).ptr() == s,
        old(sp).is_init(),
        block_sort_pre(old(sp).value(), *old(a1), *old(a2), *old(ft)),
    ensures
        final(sp).ptr() == s,
        final(sp).is_init(),
        final(sp).value() == (EState { origPtr: final(sp).value().origPtr, ..old(sp).value() }),
        perm_ok(*final(a1), old(sp).value().nblock as int),
        forall|k: int|
            #![trigger final(a2).m[k]]
            0 <= k < old(sp).value().nblock ==> final(a2).init(k) && final(a2).val(k) == old(a2).val(k),
        ini(final(sp).value().origPtr) && 0 <= val(final(sp).value().origPtr) < old(sp).value().nblock,
        final(a1).wf(),
        final(a1).base == old(a1).base,
        final(a1).n == old(a1).n,
        final(a2).wf(),
        final(a2).base == old(a2).base,
        final(a2).n == old(a2).n,
        final(ft).wf(),
        final(ft).base == old(ft).base,
        final(ft).n == old(ft).n,
{
    let ghost e0 = sp.value();
    let ghost a20 = *a2;
    let ghost nb: int = e0.nblock as int;

    let ptr: *mut u32;
    let block: *mut u8;
    let ftab: *mut u32;
    let arr1: *mut u32;
    let arr2: *mut u32;
    let nblock: i32;
    let verb: i32;
    let mut wfact: i32;
    {
        let e: &EState = ptr_ref(s, Tracked(&*sp));
        ptr = e.ptr;
        block = e.block;
        ftab = fld(&e.ftab);
        arr1 = fld(&e.arr1);
        arr2 = fld(&e.arr2);
        nblock = e.nblock;
        verb = fld(&e.verbosity);
        wfact = fld(&e.workFactor);
    }

    if nblock < 10000 {
        let _inv = fallbackSort(
            arr1,
            arr2,
            ftab,
            nblock,
            verb,
            Tracked(&mut *a1),
            Tracked(&mut *a2),
            Tracked(&mut *ft),
        );
    } else {
        let i0: i32 = nblock + BZ_N_OVERSHOOT;
        let i: i32 = if (i0 & 1i32) != 0 { i0 + 1 } else { i0 };
        assert((i as int) % 2 == 0) by (bit_vector)
            requires
                0 <= i0 <= 900100,
                i == if (i0 & 1i32) != 0 { add(i0, 1i32) } else { i0 },
        ;
        let off: usize = i as usize;
        let quadrant: *mut u16 = block.with_addr(block.addr() + off) as *mut u16;

        if wfact < 1 {
            wfact = 1;
        }
        if wfact > 100 {
            wfact = 100;
        }
        let wdiv: i32 = (wfact - 1) / 3;
        assert(0 <= nblock * wdiv <= 899986 * 33) by (nonlinear_arith)
            requires
                10000 <= nblock <= 899986,
                0 <= wdiv <= 33,
        ;
        let budgetInit: i32 = nblock * wdiv;
        let mut budget: i32 = budgetInit;

        let ghost orig_a2_n = a2.n;
        let ghost qlen: nat = (nblock + BZ_N_OVERSHOOT) as nat;
        let tracked mut ba: Arr<u8>;
        let tracked mut qa: Arr<u16>;
        proof {
            assert(off + 2 * qlen <= orig_a2_n);
            assert((block.addr() + off) % 2 == 0) by (nonlinear_arith)
                requires
                    block.addr() as int % 4 == 0,
                    off as int % 2 == 0,
            ;
            ba = take_prefix_u8(&mut a2.m, block, off as nat);
            qa = bytes_to_u16s(&mut a2.m, block, quadrant, off as int, qlen);
        }

        mainSort(
            ptr,
            block,
            quadrant,
            ftab,
            nblock,
            verb,
            &mut budget,
            Tracked(&mut *a1),
            Tracked(&mut ba),
            Tracked(&mut qa),
            Tracked(&mut *ft),
        );

        proof {
            u16s_to_bytes(qa, &mut a2.m, block, quadrant, off as int);
            put_prefix_u8(ba, &mut a2.m);
            assert(a2.wf());
            assert forall|k: int| #![trigger a2.m[k]] 0 <= k < nb implies a2.init(k) && a2.val(k) == a20.val(k) by {
                assert(a2.m[k] == a20.m[k]);
            }
        }

        // if (verb >= 3) VPrintf3(...);
        let _ = verb >= 3;

        if budget < 0 {
            // if (verb >= 2) VPrintf0(...);
            let _ = verb >= 2;
            let _inv = fallbackSort(
                arr1,
                arr2,
                ftab,
                nblock,
                verb,
                Tracked(&mut *a1),
                Tracked(&mut *a2),
                Tracked(&mut *ft),
            );
        }
    }

    // Prove 0 occurs in ptr[0..nblock).
    proof {
        lemma_range_ok_surj(*a1, nb, 0);
    }
    let ghost zero_pos: int = choose|k: int| 0 <= k < nb && a1.val(k) == 0u32;

    let mut origPtr: i32 = -1;
    let mut i: i32 = 0;
    while i < nblock
        invariant_except_break
            origPtr == -1,
            i <= zero_pos,
        invariant
            1 <= nb <= 899986,
            nb == nblock,
            0 <= i <= nblock,
            0 <= zero_pos < nb,
            a1.wf(),
            a1.base == ptr,
            a1.n >= nb,
            range_ok(*a1, 0, nb - 1, nb),
            a1.val(zero_pos) == 0u32,
        ensures
            0 <= origPtr < nblock,
        decreases nblock - i,
    {
        if rd(ptr, i as usize, Tracked(&*a1)) == 0u32 {
            origPtr = i;
            break;
        }
        i = i + 1;
    }

    let e: &mut EState = ptr_mut_ref(s, Tracked(&mut *sp));
    e.origPtr = mk(origPtr);

    // AssertH( s->origPtr != -1, 1003 );
    if origPtr == -1 {
        BZ2_bz__AssertH__fail(1003);
    }
}

} // verus!
