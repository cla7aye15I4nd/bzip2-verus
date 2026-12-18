// Fallback O(N log(N)^2) sorting path of blocksort.c (lines 28-358 of
// build/src/blocksort.c): fallbackSimpleSort, fvswap, fallbackQSort3,
// fallbackSort.
use crate::arr::*;
use crate::fallback_mem::*;
use crate::fallback_spec::*;
use crate::spec::*;
use vstd::prelude::*;

verus! {

broadcast use {
    vstd::raw_ptr::group_raw_ptr_axioms,
    vstd::layout::layout_of_primitives,
    vstd::set_lib::range_set_properties,
};

// ---------------------------------------------------------------------------
// fallbackSimpleSort (blocksort.c:28-58)
// ---------------------------------------------------------------------------

/* C, blocksort.c:28-58
static
__inline__
void fallbackSimpleSort ( UInt32* fmap,
                          UInt32* eclass,
                          Int32   lo,
                          Int32   hi )
*/
pub fn fallbackSimpleSort(
    fmap: *mut u32,
    eclass: *mut u32,
    lo: i32,
    hi: i32,
    nb: Ghost<int>,
    inv: Ghost<Seq<int>>,
    Tracked(fa): Tracked<&mut Arr<u32>>,
    Tracked(ea): Tracked<&Arr<u32>>,
) -> (inv2: Ghost<Seq<int>>)
    requires
        1 <= nb@ <= 899986,
        0 <= lo <= hi + 1 <= nb@,
        old(fa).wf(),
        old(fa).base == fmap,
        perm(*old(fa), inv@, nb@),
        ea.wf(),
        ea.base == eclass,
        ea.n >= nb@,
        forall|k: int| #![trigger ea.m[k]] 0 <= k < nb@ ==> ea.init(k),
    ensures
        final(fa).wf(),
        final(fa).base == fmap,
        final(fa).n == old(fa).n,
        perm(*final(fa), inv2@, nb@),
        fb_same_outside(*old(fa), *final(fa), lo as int, hi as int),
{
    let ghost mut cur_inv: Seq<int> = inv@;

    if lo == hi {
        return Ghost(cur_inv);
    }

    if hi - lo > 3 {
        let mut i: i32 = hi - 4;
        while i >= lo
            invariant
                1 <= nb@ <= 899986,
                0 <= lo <= hi < nb@,
                lo - 1 <= i <= hi - 4,
                fa.wf(),
                fa.base == fmap,
                fa.n == old(fa).n,
                perm(*fa, cur_inv, nb@),
                fb_same_outside(*old(fa), *fa, lo as int, hi as int),
                ea.wf(),
                ea.base == eclass,
                ea.n >= nb@,
                forall|k: int| #![trigger ea.m[k]] 0 <= k < nb@ ==> ea.init(k),
            decreases i - lo + 1,
        {
            let tmp: i32 = rd(fmap, i as usize, Tracked(&*fa)) as i32;
            let ec_tmp: u32 = rd(eclass, tmp as usize, Tracked(ea));
            proof {
                lemma_perm_to_h(*fa, cur_inv, nb@, i as int);
            }
            let mut j: i32 = i + 4;
            while j <= hi
                invariant
                    1 <= nb@ <= 899986,
                    0 <= lo <= i <= hi - 4,
                    hi < nb@,
                    i + 4 <= j <= hi + 4,
                    0 <= tmp < nb@,
                    fa.wf(),
                    fa.base == fmap,
                    fa.n == old(fa).n,
                    permh(*fa, cur_inv, nb@, (j - 4) as int, tmp as int),
                    fb_same_outside(*old(fa), *fa, lo as int, hi as int),
                    ea.wf(),
                    ea.base == eclass,
                    ea.n >= nb@,
                    forall|k: int| #![trigger ea.m[k]] 0 <= k < nb@ ==> ea.init(k),
                decreases hi + 4 - j,
            {
                assert(hv(*fa, (j - 4) as int, tmp as int, j as int) == fa.val(j as int) as int);
                let fj: u32 = rd(fmap, j as usize, Tracked(&*fa));
                let ec_fj: u32 = rd(eclass, fj as usize, Tracked(ea));
                if !(ec_tmp > ec_fj) {
                    break;
                }
                let ghost fa_pre = *fa;
                wr(fmap, (j - 4) as usize, fj, Tracked(&mut *fa));
                proof {
                    lemma_shift(fa_pre, *fa, cur_inv, nb@, (j - 4) as int, j as int, tmp as int);
                    cur_inv = cur_inv.update(fj as int, (j - 4) as int).update(tmp as int, j as int);
                }
                j = j + 4;
            }
            let ghost fa_pre = *fa;
            wr(fmap, (j - 4) as usize, tmp as u32, Tracked(&mut *fa));
            proof {
                lemma_h_to_perm(fa_pre, *fa, cur_inv, nb@, (j - 4) as int, tmp as int);
            }
            i = i - 1;
        }
    }

    let mut i: i32 = hi - 1;
    while i >= lo
        invariant
            1 <= nb@ <= 899986,
            0 <= lo <= hi + 1 <= nb@,
            lo - 2 <= i <= hi - 1,
            fa.wf(),
            fa.base == fmap,
            fa.n == old(fa).n,
            perm(*fa, cur_inv, nb@),
            fb_same_outside(*old(fa), *fa, lo as int, hi as int),
            ea.wf(),
            ea.base == eclass,
            ea.n >= nb@,
            forall|k: int| #![trigger ea.m[k]] 0 <= k < nb@ ==> ea.init(k),
        decreases i - lo + 2,
    {
        let tmp: i32 = rd(fmap, i as usize, Tracked(&*fa)) as i32;
        let ec_tmp: u32 = rd(eclass, tmp as usize, Tracked(ea));
        proof {
            lemma_perm_to_h(*fa, cur_inv, nb@, i as int);
        }
        let mut j: i32 = i + 1;
        while j <= hi
            invariant
                1 <= nb@ <= 899986,
                0 <= lo <= i <= hi - 1,
                hi < nb@,
                i + 1 <= j <= hi + 1,
                0 <= tmp < nb@,
                fa.wf(),
                fa.base == fmap,
                fa.n == old(fa).n,
                permh(*fa, cur_inv, nb@, (j - 1) as int, tmp as int),
                fb_same_outside(*old(fa), *fa, lo as int, hi as int),
                ea.wf(),
                ea.base == eclass,
                ea.n >= nb@,
                forall|k: int| #![trigger ea.m[k]] 0 <= k < nb@ ==> ea.init(k),
            decreases hi + 1 - j,
        {
            assert(hv(*fa, (j - 1) as int, tmp as int, j as int) == fa.val(j as int) as int);
            let fj: u32 = rd(fmap, j as usize, Tracked(&*fa));
            let ec_fj: u32 = rd(eclass, fj as usize, Tracked(ea));
            if !(ec_tmp > ec_fj) {
                break;
            }
            let ghost fa_pre = *fa;
            wr(fmap, (j - 1) as usize, fj, Tracked(&mut *fa));
            proof {
                lemma_shift(fa_pre, *fa, cur_inv, nb@, (j - 1) as int, j as int, tmp as int);
                cur_inv = cur_inv.update(fj as int, (j - 1) as int).update(tmp as int, j as int);
            }
            j = j + 1;
        }
        let ghost fa_pre = *fa;
        wr(fmap, (j - 1) as usize, tmp as u32, Tracked(&mut *fa));
        proof {
            lemma_h_to_perm(fa_pre, *fa, cur_inv, nb@, (j - 1) as int, tmp as int);
        }
        i = i - 1;
    }

    Ghost(cur_inv)
}

// ---------------------------------------------------------------------------
// fswap and fvswap (blocksort.c:62-75)
// ---------------------------------------------------------------------------

#[inline(always)]
fn fswap_arr(
    fmap: *mut u32,
    p: i32,
    q: i32,
    lo: Ghost<int>,
    hi: Ghost<int>,
    nb: Ghost<int>,
    inv: Ghost<Seq<int>>,
    Tracked(fa): Tracked<&mut Arr<u32>>,
) -> (inv2: Ghost<Seq<int>>)
    requires
        1 <= nb@ <= 899986,
        0 <= lo@ <= hi@ < nb@,
        lo@ <= p <= hi@,
        lo@ <= q <= hi@,
        old(fa).wf(),
        old(fa).base == fmap,
        perm(*old(fa), inv@, nb@),
    ensures
        final(fa).wf(),
        final(fa).base == fmap,
        final(fa).n == old(fa).n,
        swapped(*old(fa), *final(fa), p as int, q as int),
        inv2@ == swap_inv(*old(fa), inv@, p as int, q as int),
        perm(*final(fa), inv2@, nb@),
        fb_same_outside(*old(fa), *final(fa), lo@, hi@),
{
    let vp: u32 = rd(fmap, p as usize, Tracked(&*fa));
    let vq: u32 = rd(fmap, q as usize, Tracked(&*fa));
    wr(fmap, p as usize, vq, Tracked(&mut *fa));
    wr(fmap, q as usize, vp, Tracked(&mut *fa));
    proof {
        lemma_swap(*old(fa), *fa, inv@, nb@, p as int, q as int);
    }
    Ghost(swap_inv(*old(fa), inv@, p as int, q as int))
}

/* C, blocksort.c:65-75
#define fvswap(zzp1, zzp2, zzn)       \
{                                     \
   Int32 yyp1 = (zzp1);               \
   Int32 yyp2 = (zzp2);               \
   Int32 yyn  = (zzn);                \
   while (yyn > 0) {                  \
      fswap(fmap[yyp1], fmap[yyp2]);  \
      yyp1++; yyp2++; yyn--;          \
   }                                  \
}
*/
#[inline(always)]
pub fn fvswap(
    fmap: *mut u32,
    zzp1: i32,
    zzp2: i32,
    zzn: i32,
    lo: Ghost<int>,
    hi: Ghost<int>,
    nb: Ghost<int>,
    inv: Ghost<Seq<int>>,
    Tracked(fa): Tracked<&mut Arr<u32>>,
) -> (inv2: Ghost<Seq<int>>)
    requires
        1 <= nb@ <= 899986,
        0 <= lo@ <= hi@ < nb@,
        zzn >= 0,
        zzn > 0 ==> lo@ <= zzp1 && zzp1 + zzn - 1 <= hi@,
        zzn > 0 ==> lo@ <= zzp2 && zzp2 + zzn - 1 <= hi@,
        old(fa).wf(),
        old(fa).base == fmap,
        perm(*old(fa), inv@, nb@),
    ensures
        final(fa).wf(),
        final(fa).base == fmap,
        final(fa).n == old(fa).n,
        perm(*final(fa), inv2@, nb@),
        fb_same_outside(*old(fa), *final(fa), lo@, hi@),
{
    let mut yyp1: i32 = zzp1;
    let mut yyp2: i32 = zzp2;
    let mut yyn: i32 = zzn;
    let ghost mut cur_inv: Seq<int> = inv@;
    while yyn > 0
        invariant
            1 <= nb@ <= 899986,
            0 <= lo@ <= hi@ < nb@,
            0 <= yyn <= zzn,
            yyn > 0 ==> lo@ <= yyp1 && yyp1 + yyn - 1 <= hi@,
            yyn > 0 ==> lo@ <= yyp2 && yyp2 + yyn - 1 <= hi@,
            fa.wf(),
            fa.base == fmap,
            fa.n == old(fa).n,
            perm(*fa, cur_inv, nb@),
            fb_same_outside(*old(fa), *fa, lo@, hi@),
        decreases yyn,
    {
        let next_inv = fswap_arr(fmap, yyp1, yyp2, lo, hi, nb, Ghost(cur_inv), Tracked(&mut *fa));
        proof {
            cur_inv = next_inv@;
        }
        yyp1 = yyp1 + 1;
        yyp2 = yyp2 + 1;
        yyn = yyn - 1;
    }
    Ghost(cur_inv)
}

// ---------------------------------------------------------------------------
// fallbackQSort3 (blocksort.c:89-182)
// ---------------------------------------------------------------------------

const FALLBACK_QSORT_SMALL_THRESH: i32 = 10;

const FALLBACK_QSORT_STACK_SIZE: usize = 100;

/* C, blocksort.c:89-182
static
void fallbackQSort3 ( UInt32* fmap,
                      UInt32* eclass,
                      Int32   loSt,
                      Int32   hiSt )
*/
pub fn fallbackQSort3(
    fmap: *mut u32,
    eclass: *mut u32,
    loSt: i32,
    hiSt: i32,
    nb: Ghost<int>,
    inv: Ghost<Seq<int>>,
    Tracked(fa): Tracked<&mut Arr<u32>>,
    Tracked(ea): Tracked<&Arr<u32>>,
) -> (inv2: Ghost<Seq<int>>)
    requires
        1 <= nb@ <= 899986,
        0 <= loSt <= hiSt < nb@,
        old(fa).wf(),
        old(fa).base == fmap,
        perm(*old(fa), inv@, nb@),
        ea.wf(),
        ea.base == eclass,
        ea.n >= nb@,
        forall|k: int| #![trigger ea.m[k]] 0 <= k < nb@ ==> ea.init(k) && (ea.val(k) as int) < nb@,
    ensures
        final(fa).wf(),
        final(fa).base == fmap,
        final(fa).n == old(fa).n,
        perm(*final(fa), inv2@, nb@),
        fb_same_outside(*old(fa), *final(fa), loSt as int, hiSt as int),
{
    let mut stackLo: [i32; FALLBACK_QSORT_STACK_SIZE] = [0i32; FALLBACK_QSORT_STACK_SIZE];
    let mut stackHi: [i32; FALLBACK_QSORT_STACK_SIZE] = [0i32; FALLBACK_QSORT_STACK_SIZE];
    let mut r: u32 = 0;
    let mut sp: i32 = 0;
    let ghost mut cur_inv: Seq<int> = inv@;
    let ghost total_n: int = (hiSt - loSt + 1) as int;

    // fpush(loSt, hiSt)
    stackLo[sp as usize] = loSt;
    stackHi[sp as usize] = hiSt;
    sp = sp + 1;
    let ghost mut st: Seq<(int, int)> = Seq::empty().push((loSt as int, hiSt as int));

    proof {
        lemma_msr_push(Seq::empty(), (loSt as int, hiSt as int));
        lemma_msr_nonneg(st);
    }

    while sp > 0
        invariant
            1 <= nb@ <= 899986,
            0 <= loSt <= hiSt < nb@,
            total_n == hiSt - loSt + 1,
            0 <= r < 32768,
            0 <= sp < 99,
            st.len() == sp,
            sp > 0 ==> p2(sp - 2) <= total_n,
            forall|k: int|
                #![trigger st[k]]
                0 <= k < sp ==> {
                    &&& stackLo[k] == st[k].0
                    &&& stackHi[k] == st[k].1
                    &&& loSt <= st[k].0 <= st[k].1 + 1 <= hiSt + 1
                    &&& esz(st[k]) * p2(k) <= total_n
                },
            fa.wf(),
            fa.base == fmap,
            fa.n == old(fa).n,
            perm(*fa, cur_inv, nb@),
            fb_same_outside(*old(fa), *fa, loSt as int, hiSt as int),
            ea.wf(),
            ea.base == eclass,
            ea.n >= nb@,
            forall|k: int| #![trigger ea.m[k]] 0 <= k < nb@ ==> ea.init(k) && (ea.val(k) as int) < nb@,
        decreases msr(st),
    {
        proof {
            lemma_msr_nonneg(st);
        }

        // AssertH ( sp < FALLBACK_QSORT_STACK_SIZE - 1, 1004 );
        if !(sp < (FALLBACK_QSORT_STACK_SIZE as i32) - 1) {
            BZ2_bz__AssertH__fail(1004);
        }

        // fpop(lo, hi)
        sp = sp - 1;
        let lo: i32 = stackLo[sp as usize];
        let hi: i32 = stackHi[sp as usize];
        let ghost popped = st.last();
        let ghost st_pop = st.drop_last();
        proof {
            assert(popped == (lo as int, hi as int));
            assert(st =~= st_pop.push(popped));
            lemma_msr_push(st_pop, popped);
            lemma_msr_nonneg(st_pop);
            st = st_pop;
        }

        if hi - lo < FALLBACK_QSORT_SMALL_THRESH {
            let next_inv = fallbackSimpleSort(
                fmap,
                eclass,
                lo,
                hi,
                nb,
                Ghost(cur_inv),
                Tracked(&mut *fa),
                Tracked(ea),
            );
            proof {
                cur_inv = next_inv@;
                if sp > 0 {
                    lemma_p2_mono(sp - 2, sp - 1);
                }
            }
            continue;
        }

        // Now hi - lo >= 10, so S = hi - lo + 1 >= 11.
        let ghost s_sz: int = (hi - lo + 1) as int;
        proof {
            assert(s_sz == esz(popped));
            assert(s_sz * p2(sp as int) <= total_n);
            lemma_p2_pos(sp as int);
            assert(p2(sp as int) <= s_sz * p2(sp as int)) by (nonlinear_arith)
                requires
                    s_sz >= 11,
                    p2(sp as int) >= 1,
            ;
            assert(p2(sp as int) <= total_n);
        }

        r = ((r * 7621u32) + 1u32) % 32768u32;
        let r3: u32 = r % 3u32;
        let med_idx: i32 = if r3 == 0 {
            lo
        } else if r3 == 1 {
            proof {
                lemma_mid_shr1((lo + hi) as i32);
            }
            (lo + hi) >> 1i32
        } else {
            hi
        };
        let ghost med_val: u32 = fa.val(med_idx as int);
        let med: u32 = rd(eclass, rd(fmap, med_idx as usize, Tracked(&*fa)) as usize, Tracked(ea));

        let mut unLo: i32 = lo;
        let mut ltLo: i32 = lo;
        let mut unHi: i32 = hi;
        let mut gtHi: i32 = hi;

        loop
            invariant
                1 <= nb@ <= 899986,
                0 <= loSt <= lo <= hi <= hiSt < nb@,
                lo <= ltLo <= unLo <= hi + 1,
                lo - 1 <= unHi <= gtHi <= hi,
                unLo <= unHi + 1,
                (med as int) < nb@,
                (med_val as int) < nb@,
                ea.val(med_val as int) == med,
                lo <= cur_inv[med_val as int] <= hi,
                forall|t: int|
                    #![trigger fa.m[t]]
                    ltLo <= t < unLo ==> (ea.val(fa.val(t) as int) as int) < (med as int),
                forall|t: int|
                    #![trigger fa.m[t]]
                    unHi < t <= gtHi ==> (ea.val(fa.val(t) as int) as int) > (med as int),
                fa.wf(),
                fa.base == fmap,
                fa.n == old(fa).n,
                perm(*fa, cur_inv, nb@),
                fb_same_outside(*old(fa), *fa, loSt as int, hiSt as int),
                ea.wf(),
                ea.base == eclass,
                ea.n >= nb@,
                forall|k: int| #![trigger ea.m[k]] 0 <= k < nb@ ==> ea.init(k) && (ea.val(k) as int) < nb@,
            ensures
                unLo > unHi,
            decreases unHi - unLo + 2,
        {
            let ghost d0: int = unHi - unLo;
            loop
                invariant
                    unHi - unLo <= d0,
                    1 <= nb@ <= 899986,
                    0 <= loSt <= lo <= hi <= hiSt < nb@,
                    lo <= ltLo <= unLo <= hi + 1,
                    lo - 1 <= unHi <= gtHi <= hi,
                    unLo <= unHi + 1,
                    (med as int) < nb@,
                    (med_val as int) < nb@,
                    ea.val(med_val as int) == med,
                    lo <= cur_inv[med_val as int] <= hi,
                    forall|t: int|
                        #![trigger fa.m[t]]
                        ltLo <= t < unLo ==> (ea.val(fa.val(t) as int) as int) < (med as int),
                    forall|t: int|
                        #![trigger fa.m[t]]
                        unHi < t <= gtHi ==> (ea.val(fa.val(t) as int) as int) > (med as int),
                    fa.wf(),
                    fa.base == fmap,
                    fa.n == old(fa).n,
                    perm(*fa, cur_inv, nb@),
                    fb_same_outside(*old(fa), *fa, loSt as int, hiSt as int),
                    ea.wf(),
                    ea.base == eclass,
                    ea.n >= nb@,
                    forall|k: int| #![trigger ea.m[k]] 0 <= k < nb@ ==> ea.init(k) && (ea.val(k) as int) < nb@,
                ensures
                    unLo <= unHi ==> (ea.val(fa.val(unLo as int) as int) as int) > (med as int),
                decreases unHi - unLo + 1,
            {
                if unLo > unHi {
                    break;
                }
                let n: i32 = (rd(eclass, rd(fmap, unLo as usize, Tracked(&*fa)) as usize, Tracked(ea)) as i32)
                    - (med as i32);
                if n == 0 {
                    let ghost fa_pre = *fa;
                    let ghost inv_pre = cur_inv;
                    let next_inv = fswap_arr(
                        fmap,
                        unLo,
                        ltLo,
                        Ghost(lo as int),
                        Ghost(hi as int),
                        nb,
                        Ghost(cur_inv),
                        Tracked(&mut *fa),
                    );
                    proof {
                        cur_inv = next_inv@;
                        lemma_stay(fa_pre, inv_pre, *fa, cur_inv, nb@, lo as int, hi as int);
                        assert forall|t: int|
                            #![trigger fa.m[t]]
                            ltLo + 1 <= t < unLo + 1 implies (ea.val(fa.val(t) as int) as int) < (med as int) by {
                            if t == unLo {
                                assert(ltLo < unLo);
                                assert(fa.val(unLo as int) == fa_pre.val(ltLo as int));
                            } else {
                                assert(fa.m[t] == fa_pre.m[t]);
                            }
                        }
                    }
                    ltLo = ltLo + 1;
                    unLo = unLo + 1;
                    continue;
                }
                if n > 0 {
                    break;
                }
                unLo = unLo + 1;
            }
            // If unLo <= unHi, then eclass[fmap[unLo]] > med.
            let ghost unLo_gt: bool = unLo <= unHi;
            assert(unLo_gt ==> (ea.val(fa.val(unLo as int) as int) as int) > (med as int));

            loop
                invariant
                    unHi - unLo <= d0,
                    1 <= nb@ <= 899986,
                    0 <= loSt <= lo <= hi <= hiSt < nb@,
                    lo <= ltLo <= unLo <= hi + 1,
                    lo - 1 <= unHi <= gtHi <= hi,
                    unLo <= unHi + 1,
                    (med as int) < nb@,
                    (med_val as int) < nb@,
                    ea.val(med_val as int) == med,
                    lo <= cur_inv[med_val as int] <= hi,
                    unLo <= unHi ==> (ea.val(fa.val(unLo as int) as int) as int) > (med as int),
                    forall|t: int|
                        #![trigger fa.m[t]]
                        ltLo <= t < unLo ==> (ea.val(fa.val(t) as int) as int) < (med as int),
                    forall|t: int|
                        #![trigger fa.m[t]]
                        unHi < t <= gtHi ==> (ea.val(fa.val(t) as int) as int) > (med as int),
                    fa.wf(),
                    fa.base == fmap,
                    fa.n == old(fa).n,
                    perm(*fa, cur_inv, nb@),
                    fb_same_outside(*old(fa), *fa, loSt as int, hiSt as int),
                    ea.wf(),
                    ea.base == eclass,
                    ea.n >= nb@,
                    forall|k: int| #![trigger ea.m[k]] 0 <= k < nb@ ==> ea.init(k) && (ea.val(k) as int) < nb@,
                ensures
                    unLo <= unHi ==> (ea.val(fa.val(unHi as int) as int) as int) < (med as int),
                decreases unHi - unLo + 1,
            {
                if unLo > unHi {
                    break;
                }
                let n: i32 = (rd(eclass, rd(fmap, unHi as usize, Tracked(&*fa)) as usize, Tracked(ea)) as i32)
                    - (med as i32);
                if n == 0 {
                    let ghost fa_pre = *fa;
                    let ghost inv_pre = cur_inv;
                    let next_inv = fswap_arr(
                        fmap,
                        unHi,
                        gtHi,
                        Ghost(lo as int),
                        Ghost(hi as int),
                        nb,
                        Ghost(cur_inv),
                        Tracked(&mut *fa),
                    );
                    proof {
                        cur_inv = next_inv@;
                        lemma_stay(fa_pre, inv_pre, *fa, cur_inv, nb@, lo as int, hi as int);
                        assert(unLo != unHi);
                        assert forall|t: int|
                            #![trigger fa.m[t]]
                            unHi - 1 < t <= gtHi - 1 implies (ea.val(fa.val(t) as int) as int) > (med as int) by {
                            if t == unHi {
                                assert(unHi < gtHi);
                                assert(fa.val(unHi as int) == fa_pre.val(gtHi as int));
                            } else {
                                assert(fa.m[t] == fa_pre.m[t]);
                            }
                        }
                    }
                    gtHi = gtHi - 1;
                    unHi = unHi - 1;
                    continue;
                }
                if n < 0 {
                    break;
                }
                unHi = unHi - 1;
            }
            if unLo > unHi {
                break;
            }
            // Here unLo <= unHi, eclass[fmap[unLo]] > med, eclass[fmap[unHi]] < med, so unLo < unHi.
            assert(unLo < unHi);
            let ghost fa_pre = *fa;
            let ghost inv_pre = cur_inv;
            let next_inv = fswap_arr(
                fmap,
                unLo,
                unHi,
                Ghost(lo as int),
                Ghost(hi as int),
                nb,
                Ghost(cur_inv),
                Tracked(&mut *fa),
            );
            proof {
                cur_inv = next_inv@;
                lemma_stay(fa_pre, inv_pre, *fa, cur_inv, nb@, lo as int, hi as int);
            }
            unLo = unLo + 1;
            unHi = unHi - 1;
        }

        // AssertD ( unHi == unLo-1, "fallbackQSort3(2)" );
        assert(unHi == unLo - 1);

        if gtHi < ltLo {
            proof {
                if sp > 0 {
                    lemma_p2_mono(sp - 2, sp - 1);
                }
            }
            continue;
        }

        // Prove (ltLo - lo) + (hi - gtHi) >= 1 using med_val at q = cur_inv[med_val].
        proof {
            let q = cur_inv[med_val as int];
            assert(lo <= q <= hi);
            assert(fa.val(q) == med_val);
            assert(ea.val(fa.val(q) as int) == med);
            if ltLo <= q && q < unLo {
                assert(false);
            }
            if unHi < q && q <= gtHi {
                assert(false);
            }
            assert(q < ltLo || q > gtHi);
        }

        let n_sw: i32 = if (ltLo - lo) < (unLo - ltLo) { ltLo - lo } else { unLo - ltLo };
        let next_inv1 = fvswap(
            fmap,
            lo,
            unLo - n_sw,
            n_sw,
            Ghost(lo as int),
            Ghost(hi as int),
            nb,
            Ghost(cur_inv),
            Tracked(&mut *fa),
        );
        proof {
            cur_inv = next_inv1@;
        }

        let m_sw: i32 = if (hi - gtHi) < (gtHi - unHi) { hi - gtHi } else { gtHi - unHi };
        let next_inv2 = fvswap(
            fmap,
            unLo,
            hi - m_sw + 1,
            m_sw,
            Ghost(lo as int),
            Ghost(hi as int),
            nb,
            Ghost(cur_inv),
            Tracked(&mut *fa),
        );
        proof {
            cur_inv = next_inv2@;
        }

        let n: i32 = lo + unLo - ltLo - 1;
        let m: i32 = hi - (gtHi - unHi) + 1;

        let ghost a_sz: int = (n - lo + 1) as int;
        let ghost b_sz: int = (hi - m + 1) as int;
        proof {
            assert(a_sz == unLo - ltLo);
            assert(b_sz == gtHi - unHi);
            assert(a_sz >= 0 && b_sz >= 0);
            assert(a_sz + b_sz <= s_sz - 1);
            lemma_split_cost(a_sz, b_sz, s_sz);
            if sp >= 31 {
                lemma_p2_big(sp as int);
                assert(false);
            }
            assert(sp < 31);
        }

        if n - lo > hi - m {
            // fpush(lo, n); fpush(m, hi);
            stackLo[sp as usize] = lo;
            stackHi[sp as usize] = n;
            sp = sp + 1;
            stackLo[sp as usize] = m;
            stackHi[sp as usize] = hi;
            sp = sp + 1;
            proof {
                let st1 = st.push((lo as int, n as int));
                let st2 = st1.push((m as int, hi as int));
                lemma_msr_push(st, (lo as int, n as int));
                lemma_msr_push(st1, (m as int, hi as int));
                assert(a_sz * p2(sp - 2) <= total_n) by (nonlinear_arith)
                    requires
                        a_sz <= s_sz,
                        s_sz * p2(sp - 2) <= total_n,
                        p2(sp - 2) >= 1,
                ;
                assert(b_sz * p2(sp - 1) <= total_n) by (nonlinear_arith)
                    requires
                        2 * b_sz <= a_sz + b_sz,
                        a_sz + b_sz <= s_sz - 1,
                        p2(sp - 1) == 2 * p2(sp - 2),
                        s_sz * p2(sp - 2) <= total_n,
                        p2(sp - 2) >= 1,
                ;
                st = st2;
            }
        } else {
            // fpush(m, hi); fpush(lo, n);
            stackLo[sp as usize] = m;
            stackHi[sp as usize] = hi;
            sp = sp + 1;
            stackLo[sp as usize] = lo;
            stackHi[sp as usize] = n;
            sp = sp + 1;
            proof {
                let st1 = st.push((m as int, hi as int));
                let st2 = st1.push((lo as int, n as int));
                lemma_msr_push(st, (m as int, hi as int));
                lemma_msr_push(st1, (lo as int, n as int));
                assert(b_sz * p2(sp - 2) <= total_n) by (nonlinear_arith)
                    requires
                        b_sz <= s_sz,
                        s_sz * p2(sp - 2) <= total_n,
                        p2(sp - 2) >= 1,
                ;
                assert(a_sz * p2(sp - 1) <= total_n) by (nonlinear_arith)
                    requires
                        2 * a_sz <= a_sz + b_sz,
                        a_sz + b_sz <= s_sz - 1,
                        p2(sp - 1) == 2 * p2(sp - 2),
                        s_sz * p2(sp - 2) <= total_n,
                        p2(sp - 2) >= 1,
                ;
                st = st2;
            }
        }
    }

    Ghost(cur_inv)
}

// ---------------------------------------------------------------------------
// bhtab bit helpers (blocksort.c:205-209)
// ---------------------------------------------------------------------------

#[inline(always)]
fn set_bh(bhtab: *mut u32, zz: i32, Tracked(bh): Tracked<&mut Arr<u32>>)
    requires
        0 <= zz,
        old(bh).wf(),
        old(bh).base == bhtab,
        (zz as int) / 32 < old(bh).n,
        old(bh).init((zz as int) / 32),
    ensures
        final(bh).wf(),
        final(bh).base == bhtab,
        final(bh).n == old(bh).n,
        forall|w: int| 0 <= w < old(bh).n && w != (zz as int) / 32 ==> #[trigger] final(bh).m[w] == old(bh).m[w],
        final(bh).init((zz as int) / 32),
        isset(*final(bh), zz as int),
        forall|z: int|
            0 <= z && z / 32 < old(bh).n && old(bh).init(z / 32) ==>
                #[trigger] isset(*final(bh), z) == (z == zz || isset(*old(bh), z)),
{
    proof {
        lemma_idx(zz);
    }
    let w: usize = (zz >> 5i32) as usize;
    let b: u32 = (zz & 31i32) as u32;
    let old_w: u32 = rd(bhtab, w, Tracked(&*bh));
    let new_w: u32 = old_w | (1u32 << b);
    wr(bhtab, w, new_w, Tracked(&mut *bh));
    proof {
        assert forall|z: int|
            0 <= z && z / 32 < old(bh).n && old(bh).init(z / 32) implies
                #[trigger] isset(*bh, z) == (z == zz || isset(*old(bh), z)) by {
            if z / 32 == w as int {
                lemma_or_bit(old_w, b, (z % 32) as u32);
                assert((z % 32 == b as int) <==> (z == zz));
            }
        }
        lemma_or_bit(old_w, b, b);
    }
}

#[inline(always)]
fn clear_bh(bhtab: *mut u32, zz: i32, Tracked(bh): Tracked<&mut Arr<u32>>)
    requires
        0 <= zz,
        old(bh).wf(),
        old(bh).base == bhtab,
        (zz as int) / 32 < old(bh).n,
        old(bh).init((zz as int) / 32),
    ensures
        final(bh).wf(),
        final(bh).base == bhtab,
        final(bh).n == old(bh).n,
        forall|w: int| 0 <= w < old(bh).n && w != (zz as int) / 32 ==> #[trigger] final(bh).m[w] == old(bh).m[w],
        final(bh).init((zz as int) / 32),
        !isset(*final(bh), zz as int),
        forall|z: int|
            0 <= z && z / 32 < old(bh).n && old(bh).init(z / 32) ==>
                #[trigger] isset(*final(bh), z) == (z != zz && isset(*old(bh), z)),
{
    proof {
        lemma_idx(zz);
    }
    let w: usize = (zz >> 5i32) as usize;
    let b: u32 = (zz & 31i32) as u32;
    let old_w: u32 = rd(bhtab, w, Tracked(&*bh));
    let new_w: u32 = old_w & !(1u32 << b);
    wr(bhtab, w, new_w, Tracked(&mut *bh));
    proof {
        assert forall|z: int|
            0 <= z && z / 32 < old(bh).n && old(bh).init(z / 32) implies
                #[trigger] isset(*bh, z) == (z != zz && isset(*old(bh), z)) by {
            if z / 32 == w as int {
                lemma_andnot_bit(old_w, b, (z % 32) as u32);
                assert((z % 32 != b as int) <==> (z != zz));
            }
        }
        lemma_andnot_bit(old_w, b, b);
    }
}

#[inline(always)]
fn isset_bh(bhtab: *mut u32, zz: i32, Tracked(bh): Tracked<&Arr<u32>>) -> (res: bool)
    requires
        0 <= zz,
        bh.wf(),
        bh.base == bhtab,
        (zz as int) / 32 < bh.n,
        bh.init((zz as int) / 32),
    ensures
        res == isset(*bh, zz as int),
{
    proof {
        lemma_idx(zz);
    }
    let w: usize = (zz >> 5i32) as usize;
    let b: u32 = (zz & 31i32) as u32;
    (rd(bhtab, w, Tracked(bh)) & (1u32 << b)) != 0
}

#[inline(always)]
fn word_bh(bhtab: *mut u32, zz: i32, Tracked(bh): Tracked<&Arr<u32>>) -> (res: u32)
    requires
        0 <= zz,
        bh.wf(),
        bh.base == bhtab,
        (zz as int) / 32 < bh.n,
        bh.init((zz as int) / 32),
    ensures
        res == bh.val((zz as int) / 32),
{
    proof {
        lemma_idx(zz);
    }
    rd(bhtab, (zz >> 5i32) as usize, Tracked(bh))
}

#[inline(always)]
fn unaligned_bh(zz: i32) -> (res: bool)
    requires
        0 <= zz,
    ensures
        res == ((zz as int) % 32 != 0),
{
    proof {
        lemma_idx(zz);
    }
    (zz & 0x1fi32) != 0
}

// ---------------------------------------------------------------------------
// fallbackSort (blocksort.c:211-358)
// ---------------------------------------------------------------------------

/* C, blocksort.c:211-358
static
void fallbackSort ( UInt32* fmap,
                    UInt32* eclass,
                    UInt32* bhtab,
                    Int32   nblock,
                    Int32   verb )
*/
pub fn fallbackSort(
    fmap: *mut u32,
    eclass: *mut u32,
    bhtab: *mut u32,
    nblock: i32,
    verb: i32,
    Tracked(fa): Tracked<&mut Arr<u32>>,
    Tracked(ba): Tracked<&mut Arr<u8>>,
    Tracked(bh): Tracked<&mut Arr<u32>>,
) -> (inv: Ghost<Seq<int>>)
    requires
        1 <= nblock <= 899986,
        pa_ok(*old(fa), fmap, nblock as int),
        alias_ok(eclass as *mut u8, eclass, nblock as int),
        old(ba).wf(),
        old(ba).base == eclass as *mut u8,
        old(ba).n >= 4 * nblock,
        forall|k: int| #![trigger old(ba).m[k]] 0 <= k < nblock ==> old(ba).init(k),
        old(bh).wf(),
        old(bh).base == bhtab,
        old(bh).n >= 65537,
    ensures
        pa_ok(*final(fa), fmap, nblock as int),
        final(fa).n == old(fa).n,
        perm(*final(fa), inv@, nblock as int),
        range_ok(*final(fa), 0, nblock as int - 1, nblock as int),
        final(ba).wf(),
        final(ba).base == old(ba).base,
        final(ba).n == old(ba).n,
        forall|k: int|
            #![trigger final(ba).m[k]]
            0 <= k < nblock ==> final(ba).init(k) && final(ba).val(k) == old(ba).val(k),
        final(bh).wf(),
        final(bh).base == old(bh).base,
        final(bh).n == old(bh).n,
{
    let mut ftab: [i32; 257] = [0i32; 257];
    let mut ftabCopy: [i32; 256] = [0i32; 256];
    let eclass8: *mut u8 = eclass as *mut u8;
    let ghost nb: int = nblock as int;
    let ghost s: Seq<u8> = Seq::new(nb as nat, |k: int| old(ba).val(k));

    // if (verb >= 4) VPrintf0 ( "        bucket sorting ...\n" );
    let _ = verb >= 4;

    // for (i = 0; i < 257; i++) ftab[i] = 0;
    let mut i: i32 = 0;
    while i < 257
        invariant
            0 <= i <= 257,
            forall|c: int| 0 <= c < i ==> ftab[c] == 0,
        decreases 257 - i,
    {
        ftab[i as usize] = 0;
        i = i + 1;
    }

    // for (i = 0; i < nblock; i++) ftab[eclass8[i]]++;
    i = 0;
    while i < nblock
        invariant
            1 <= nb <= 899986,
            nb == nblock,
            0 <= i <= nblock,
            s.len() == nb,
            ba.wf(),
            ba.base == eclass8,
            ba.n == old(ba).n,
            ba.n >= 4 * nb,
            ba.m == old(ba).m,
            forall|k: int| #![trigger ba.m[k]] 0 <= k < nb ==> ba.init(k) && ba.val(k) == s[k],
            forall|c: int| 0 <= c < 257 ==> ftab[c] == cnt(s, c, i as int),
        decreases nblock - i,
    {
        let ch: u8 = rd(eclass8, i as usize, Tracked(&*ba));
        proof {
            lemma_cnt_bounds(s, ch as int, i as int);
        }
        ftab[ch as usize] = ftab[ch as usize] + 1;
        proof {
            assert forall|c: int| 0 <= c < 257 implies ftab[c] == cnt(s, c, (i + 1) as int) by {
                lemma_cnt_step(s, c, i as int);
            }
        }
        i = i + 1;
    }

    // for (i = 0; i < 256; i++) ftabCopy[i] = ftab[i];
    i = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            forall|c: int| 0 <= c < 257 ==> ftab[c] == cnt(s, c, nb),
            forall|c: int| 0 <= c < i ==> ftabCopy[c] == cnt(s, c, nb),
        decreases 256 - i,
    {
        ftabCopy[i as usize] = ftab[i as usize];
        i = i + 1;
    }

    // for (i = 1; i < 257; i++) ftab[i] += ftab[i-1];
    assert(cum(s, nb, 0) == 0);
    assert(ftab[0] == cum(s, nb, 1));
    i = 1;
    while i < 257
        invariant
            1 <= nb <= 899986,
            1 <= i <= 257,
            s.len() == nb,
            forall|c: int| 0 <= c < i ==> ftab[c] == cum(s, nb, c + 1),
            forall|c: int| i <= c < 257 ==> ftab[c] == cnt(s, c, nb),
        decreases 257 - i,
    {
        proof {
            lemma_cum_bounds(s, i as int);
            lemma_cum_bounds(s, (i + 1) as int);
        }
        ftab[i as usize] = ftab[i as usize] + ftab[(i - 1) as usize];
        i = i + 1;
    }

    // for (i = 0; i < nblock; i++) { j = eclass8[i]; k = ftab[j] - 1; ftab[j] = k; fmap[k] = i; }
    i = 0;
    while i < nblock
        invariant
            1 <= nb <= 899986,
            nb == nblock,
            0 <= i <= nblock,
            s.len() == nb,
            ba.wf(),
            ba.base == eclass8,
            ba.n == old(ba).n,
            ba.n >= 4 * nb,
            ba.m == old(ba).m,
            forall|k: int| #![trigger ba.m[k]] 0 <= k < nb ==> ba.init(k) && ba.val(k) == s[k],
            pa_ok(*fa, fmap, nb),
            fa.n == old(fa).n,
            forall|c: int| 0 <= c < 256 ==> ftab[c] == cum(s, nb, c + 1) - cnt(s, c, i as int),
            forall|t: int|
                0 <= t < i ==> fa.init(#[trigger] pos(s, t)) && fa.val(pos(s, t)) == t as u32,
        decreases nblock - i,
    {
        let j: i32 = rd(eclass8, i as usize, Tracked(&*ba)) as i32;
        proof {
            lemma_pos(s, i as int);
        }
        let k: i32 = ftab[j as usize] - 1;
        assert(k == pos(s, i as int));
        ftab[j as usize] = k;
        let ghost fa_pre = *fa;
        wr(fmap, k as usize, i as u32, Tracked(&mut *fa));
        proof {
            assert forall|c: int| 0 <= c < 256 implies ftab[c] == cum(s, nb, c + 1) - cnt(s, c, (i + 1) as int) by {
                lemma_cnt_step(s, c, i as int);
            }
            assert forall|t: int| 0 <= t < i + 1 implies fa.init(#[trigger] pos(s, t)) && fa.val(pos(s, t)) == t as u32 by {
                if t < i {
                    if pos(s, t) == k {
                        lemma_pos_inj(s, t, i as int);
                        assert(false);
                    }
                    assert(fa.m[pos(s, t)] == fa_pre.m[pos(s, t)]);
                }
            }
        }
        i = i + 1;
    }

    // Build the inverse permutation inv[x] = pos(s, x) and prove perm + bucket membership.
    let ghost mut cur_inv: Seq<int> = Seq::new(nb as nat, |x: int| pos(s, x));
    proof {
        assert forall|c: int| 0 <= c < 256 implies ftab[c] == cum(s, nb, c) by {
            assert(cum(s, nb, c + 1) == cum(s, nb, c) + cnt(s, c, nb));
        }
        assert forall|x: int| 0 <= x < nb implies 0 <= #[trigger] cur_inv[x] < nb && fa.val(cur_inv[x]) as int == x by {
            lemma_pos(s, x);
        }
        assert forall|k: int| 0 <= k < nb implies #[trigger] fa.m[k] == fa.m[k] && fa.init(k) && (fa.val(k) as int) < nb && cur_inv[fa.val(k) as int] == k by {
            let t = lemma_pos_surj(s, k);
            assert(fa.init(pos(s, t)) && fa.val(pos(s, t)) == t as u32);
        }
        assert(perm(*fa, cur_inv, nb));
        assert forall|k: int| 0 <= k < nb implies s[fa.val(k) as int] as int == #[trigger] bk(s, k) by {
            let x = fa.val(k) as int;
            assert(cur_inv[x] == k);
            lemma_pos(s, x);
        }
    }

    // nBhtab = 2 + (nblock / 32);
    // Note: the sentinel loop below writes bits up to nblock + 63, which reaches
    // word (nblock + 63) / 32 == nBhtab when nblock % 32 != 0. Zeroing up to
    // wtop(nblock) = (nblock + 63) / 32 + 1 avoids reading an uninitialized word.
    let nBhtab: i32 = 2 + (nblock / 32);
    proof {
        lemma_idx(nblock);
    }
    let nBhtabInit: i32 = if (nblock & 31) != 0 { nBhtab + 1 } else { nBhtab };
    assert(nBhtabInit == wtop(nb));
    assert(wtop(nb) <= 28127);

    i = 0;
    while i < nBhtabInit
        invariant
            1 <= nb <= 899986,
            nBhtabInit == wtop(nb),
            0 <= i <= nBhtabInit,
            bh.wf(),
            bh.base == bhtab,
            bh.n == old(bh).n,
            bh.n >= 65537,
            forall|w: int| #![trigger bh.m[w]] 0 <= w < i ==> bh.init(w) && bh.val(w) == 0u32,
        decreases nBhtabInit - i,
    {
        wr(bhtab, i as usize, 0u32, Tracked(&mut *bh));
        i = i + 1;
    }

    // for (i = 0; i < 256; i++) SET_BH(ftab[i]);
    i = 0;
    while i < 256
        invariant
            1 <= nb <= 899986,
            s.len() == nb,
            0 <= i <= 256,
            forall|c: int| 0 <= c < 256 ==> ftab[c] == cum(s, nb, c),
            bh.wf(),
            bh.base == bhtab,
            bh.n == old(bh).n,
            bh.n >= 65537,
            forall|w: int| #![trigger bh.m[w]] 0 <= w < wtop(nb) ==> bh.init(w),
            forall|c: int| 0 <= c < i ==> #[trigger] isset(*bh, cum(s, nb, c)),
        decreases 256 - i,
    {
        proof {
            lemma_cum_bounds(s, i as int);
        }
        let fti: i32 = ftab[i as usize];
        let ghost bh_pre = *bh;
        set_bh(bhtab, fti, Tracked(&mut *bh));
        proof {
            assert forall|c: int| 0 <= c < i + 1 implies #[trigger] isset(*bh, cum(s, nb, c)) by {
                lemma_cum_bounds(s, c);
                if c < i {
                    assert(isset(bh_pre, cum(s, nb, c)));
                }
            }
        }
        i = i + 1;
    }

    proof {
        assert(isset(*bh, 0)) by {
            assert(cum(s, nb, 0) == 0);
        }
        assert(heads(*bh, s)) by {
            assert forall|z: int| 1 <= z < nb && !#[trigger] isset(*bh, z) implies bk(s, z) == bk(s, z - 1) by {
                if bk(s, z) != bk(s, z - 1) {
                    lemma_bk_change(s, z);
                    lemma_bk(s, z);
                    assert(isset(*bh, cum(s, nb, bk(s, z))));
                    assert(false);
                }
            }
        }
    }

    // /*-- set sentinel bits for block-end detection --*/
    // for (i = 0; i < 32; i++) {
    //    SET_BH(nblock + 2*i);
    //    CLEAR_BH(nblock + 2*i + 1);
    // }
    i = 0;
    while i < 32
        invariant
            1 <= nb <= 899986,
            nb == nblock,
            s.len() == nb,
            0 <= i <= 32,
            bh.wf(),
            bh.base == bhtab,
            bh.n == old(bh).n,
            bh.n >= 65537,
            forall|w: int| #![trigger bh.m[w]] 0 <= w < wtop(nb) ==> bh.init(w),
            isset(*bh, 0),
            heads(*bh, s),
            i >= 1 ==> isset(*bh, nb) && !isset(*bh, nb + 1),
        decreases 32 - i,
    {
        set_bh(bhtab, nblock + 2 * i, Tracked(&mut *bh));
        clear_bh(bhtab, nblock + 2 * i + 1, Tracked(&mut *bh));
        i = i + 1;
    }

    // Retype eclass8[0..4*nblock) bytes into eclass[0..nblock) u32 cells.
    let ghost ba_n = ba.n;
    let tracked mut ea: Arr<u32>;
    proof {
        ea = bytes_to_words(&mut ba.m, eclass8, eclass, nb as nat);
    }

    // /*-- the log(N) loop --*/
    let mut H: i32 = 1;
    loop
        invariant_except_break
            1 <= H <= nblock,
        invariant
            1 <= nb <= 899986,
            nb == nblock,
            s.len() == nb,
            pa_ok(*fa, fmap, nb),
            fa.n == old(fa).n,
            perm(*fa, cur_inv, nb),
            forall|k: int| 0 <= k < nb ==> s[fa.val(k) as int] as int == #[trigger] bk(s, k),
            ea.wf(),
            ea.base == eclass,
            ea.n == nb,
            bh.wf(),
            bh.base == bhtab,
            bh.n == old(bh).n,
            bh.n >= 65537,
            forall|w: int| #![trigger bh.m[w]] 0 <= w < wtop(nb) ==> bh.init(w),
            isset(*bh, 0),
            isset(*bh, nb),
            !isset(*bh, nb + 1),
            heads(*bh, s),
        decreases nb + 1 - H,
    {
        // if (verb >= 4) VPrintf1 ( "        depth %6d has ", H );
        let _ = verb >= 4;

        // j = 0;
        // for (i = 0; i < nblock; i++) {
        //    if (ISSET_BH(i)) j = i;
        //    k = fmap[i] - H; if (k < 0) k += nblock;
        //    eclass[k] = j;
        // }
        let mut j: i32 = 0;
        i = 0;
        while i < nblock
            invariant
                1 <= nb <= 899986,
                nb == nblock,
                1 <= H <= nblock,
                0 <= i <= nblock,
                0 <= j < nblock,
                pa_ok(*fa, fmap, nb),
                perm(*fa, cur_inv, nb),
                ea.wf(),
                ea.base == eclass,
                ea.n == nb,
                forall|t: int|
                    #![trigger fa.m[t]]
                    0 <= t < i ==> {
                        let k_t: int = if (fa.val(t) as int) - H < 0 {
                            (fa.val(t) as int) - H + nb
                        } else {
                            (fa.val(t) as int) - H
                        };
                        ea.init(k_t) && (ea.val(k_t) as int) < nb
                    },
                bh.wf(),
                bh.base == bhtab,
                bh.n >= 65537,
                forall|w: int| #![trigger bh.m[w]] 0 <= w < wtop(nb) ==> bh.init(w),
            decreases nblock - i,
        {
            if isset_bh(bhtab, i, Tracked(&*bh)) {
                j = i;
            }
            let mut k: i32 = (rd(fmap, i as usize, Tracked(&*fa)) as i32) - H;
            if k < 0 {
                k = k + nblock;
            }
            wr(eclass, k as usize, j as u32, Tracked(&mut ea));
            i = i + 1;
        }

        // Prove every eclass[0..nb) is now initialized and < nb.
        proof {
            assert forall|p: int| #![trigger ea.m[p]] 0 <= p < nb implies ea.init(p) && (ea.val(p) as int) < nb by {
                let x: int = if p + H >= nb { p + H - nb } else { p + H };
                assert(0 <= x < nb);
                let t = cur_inv[x];
                assert(0 <= t < nb && fa.val(t) as int == x);
                let k_t: int = if x - H < 0 { x - H + nb } else { x - H };
                assert(k_t == p);
            }
        }

        let mut nNotDone: i32 = 0;
        let mut r: i32 = -1;
        loop
            invariant
                1 <= nb <= 899986,
                nb == nblock,
                s.len() == nb,
                -1 <= r < nblock,
                0 <= nNotDone <= r + 1,
                pa_ok(*fa, fmap, nb),
                fa.n == old(fa).n,
                perm(*fa, cur_inv, nb),
                forall|k: int| 0 <= k < nb ==> s[fa.val(k) as int] as int == #[trigger] bk(s, k),
                ea.wf(),
                ea.base == eclass,
                ea.n == nb,
                forall|k: int| #![trigger ea.m[k]] 0 <= k < nb ==> ea.init(k) && (ea.val(k) as int) < nb,
                bh.wf(),
                bh.base == bhtab,
                bh.n == old(bh).n,
                bh.n >= 65537,
                forall|w: int| #![trigger bh.m[w]] 0 <= w < wtop(nb) ==> bh.init(w),
                isset(*bh, 0),
                isset(*bh, nb),
                !isset(*bh, nb + 1),
                isset(*bh, r + 1),
                heads(*bh, s),
            decreases nb - 1 - r,
        {
            // /*-- find the next non-singleton bucket --*/
            let mut k: i32 = r + 1;
            while isset_bh(bhtab, k, Tracked(&*bh)) && unaligned_bh(k)
                invariant
                    1 <= nb <= 899986,
                    -1 <= r < nb,
                    r + 1 <= k <= nb + 1,
                    k == r + 1 ==> isset(*bh, k as int),
                    bh.wf(),
                    bh.base == bhtab,
                    bh.n >= 65537,
                    forall|w: int| #![trigger bh.m[w]] 0 <= w < wtop(nb) ==> bh.init(w),
                    !isset(*bh, nb + 1),
                decreases nb + 1 - k,
            {
                k = k + 1;
            }
            if isset_bh(bhtab, k, Tracked(&*bh)) {
                assert((k as int) % 32 == 0 && k <= nb);
                while word_bh(bhtab, k, Tracked(&*bh)) == 0xffff_ffffu32
                    invariant
                        1 <= nb <= 899986,
                        -1 <= r < nb,
                        r + 1 <= k <= nb + 1,
                        (k as int) % 32 == 0,
                        bh.wf(),
                        bh.base == bhtab,
                        bh.n >= 65537,
                        forall|w: int| #![trigger bh.m[w]] 0 <= w < wtop(nb) ==> bh.init(w),
                        !isset(*bh, nb + 1),
                    decreases nb + 1 - k,
                {
                    proof {
                        lemma_word_ones(*bh, k as int);
                    }
                    k = k + 32;
                }
                while isset_bh(bhtab, k, Tracked(&*bh))
                    invariant
                        1 <= nb <= 899986,
                        -1 <= r < nb,
                        r + 1 <= k <= nb + 1,
                        bh.wf(),
                        bh.base == bhtab,
                        bh.n >= 65537,
                        forall|w: int| #![trigger bh.m[w]] 0 <= w < wtop(nb) ==> bh.init(w),
                        !isset(*bh, nb + 1),
                    decreases nb + 1 - k,
                {
                    k = k + 1;
                }
            }
            assert(!isset(*bh, k as int));
            assert(k >= r + 2);
            let l: i32 = k - 1;
            if l >= nblock {
                break;
            }
            assert(r + 1 <= l < nb);
            assert(k == l + 1 && k < nb);

            while !isset_bh(bhtab, k, Tracked(&*bh)) && unaligned_bh(k)
                invariant
                    1 <= nb <= 899986,
                    0 <= l < nb,
                    l + 1 <= k <= nb,
                    forall|z: int| l < z < k ==> !#[trigger] isset(*bh, z),
                    bh.wf(),
                    bh.base == bhtab,
                    bh.n >= 65537,
                    forall|w: int| #![trigger bh.m[w]] 0 <= w < wtop(nb) ==> bh.init(w),
                    isset(*bh, nb),
                decreases nb - k,
            {
                k = k + 1;
            }
            if !isset_bh(bhtab, k, Tracked(&*bh)) {
                assert((k as int) % 32 == 0 && k < nb);
                while word_bh(bhtab, k, Tracked(&*bh)) == 0x0000_0000u32
                    invariant
                        1 <= nb <= 899986,
                        0 <= l < nb,
                        l + 1 <= k <= nb,
                        (k as int) % 32 == 0,
                        forall|z: int| l < z < k ==> !#[trigger] isset(*bh, z),
                        bh.wf(),
                        bh.base == bhtab,
                        bh.n >= 65537,
                        forall|w: int| #![trigger bh.m[w]] 0 <= w < wtop(nb) ==> bh.init(w),
                        isset(*bh, nb),
                    decreases nb - k,
                {
                    proof {
                        lemma_word_zero(*bh, k as int);
                    }
                    k = k + 32;
                }
                while !isset_bh(bhtab, k, Tracked(&*bh))
                    invariant
                        1 <= nb <= 899986,
                        0 <= l < nb,
                        l + 1 <= k <= nb,
                        forall|z: int| l < z < k ==> !#[trigger] isset(*bh, z),
                        bh.wf(),
                        bh.base == bhtab,
                        bh.n >= 65537,
                        forall|w: int| #![trigger bh.m[w]] 0 <= w < wtop(nb) ==> bh.init(w),
                        isset(*bh, nb),
                    decreases nb - k,
                {
                    k = k + 1;
                }
            }
            r = k - 1;
            if r >= nblock {
                break;
            }

            // /*-- now [l, r] bracket current bucket --*/
            if r > l {
                nNotDone = nNotDone + (r - l + 1);
                let ghost fa_pre = *fa;
                let ghost inv_pre = cur_inv;
                let next_inv = fallbackQSort3(
                    fmap,
                    eclass,
                    l,
                    r,
                    Ghost(nb),
                    Ghost(cur_inv),
                    Tracked(&mut *fa),
                    Tracked(&ea),
                );
                proof {
                    cur_inv = next_inv@;
                    lemma_chain(*bh, s, l as int, r as int);
                    lemma_stay(fa_pre, inv_pre, *fa, cur_inv, nb, l as int, r as int);
                    assert forall|z: int| 0 <= z < nb implies s[fa.val(z) as int] as int == #[trigger] bk(s, z) by {
                        if l <= z <= r {
                            let x = fa.val(z) as int;
                            assert(cur_inv[x] == z);
                            assert(l <= inv_pre[x] <= r);
                            assert(fa_pre.val(inv_pre[x]) as int == x);
                            assert(s[x] as int == bk(s, inv_pre[x]));
                            assert(bk(s, inv_pre[x]) == bk(s, l as int));
                            assert(bk(s, z) == bk(s, l as int));
                        } else {
                            assert(fa.m[z] == fa_pre.m[z]);
                        }
                    }
                }

                // /*-- scan bucket and generate header bits --*/
                let mut cc: i32 = -1;
                i = l;
                while i <= r
                    invariant
                        1 <= nb <= 899986,
                        0 <= l <= i <= r + 1 <= nb,
                        s.len() == nb,
                        pa_ok(*fa, fmap, nb),
                        perm(*fa, cur_inv, nb),
                        ea.wf(),
                        ea.base == eclass,
                        ea.n == nb,
                        forall|k: int| #![trigger ea.m[k]] 0 <= k < nb ==> ea.init(k) && (ea.val(k) as int) < nb,
                        bh.wf(),
                        bh.base == bhtab,
                        bh.n == old(bh).n,
                        bh.n >= 65537,
                        forall|w: int| #![trigger bh.m[w]] 0 <= w < wtop(nb) ==> bh.init(w),
                        isset(*bh, 0),
                        isset(*bh, nb),
                        !isset(*bh, nb + 1),
                        isset(*bh, r + 1),
                        heads(*bh, s),
                    decreases r + 1 - i,
                {
                    let cc1: i32 = rd(eclass, rd(fmap, i as usize, Tracked(&*fa)) as usize, Tracked(&ea)) as i32;
                    if cc != cc1 {
                        set_bh(bhtab, i, Tracked(&mut *bh));
                        cc = cc1;
                    }
                    i = i + 1;
                }
            }
        }

        // if (verb >= 4) VPrintf1 ( "%6d unresolved strings\n", nNotDone );
        let _ = verb >= 4;

        H = H * 2;
        if H > nblock || nNotDone == 0 {
            break;
        }
    }

    // Retype eclass[0..nblock) u32 cells back into eclass8[0..4*nblock) bytes.
    proof {
        words_to_bytes(ea, &mut ba.m, eclass8, eclass);
        assert(ba.wf());
    }

    // /*-- Reconstruct the original block in eclass8[0 .. nblock-1] --*/
    // if (verb >= 4) VPrintf0 ( "        reconstructing block ...\n" );
    let _ = verb >= 4;

    let mut j: i32 = 0;
    i = 0;
    proof {
        lemma_bk(s, 0);
        assert forall|c: int| 0 <= c < bk(s, 0) implies cnt(s, c, nb) == 0 by {
            lemma_cnt_bounds(s, c, nb);
            lemma_cum_mono(s, nb, 0, c);
            lemma_cum_mono(s, nb, c + 1, bk(s, 0));
            assert(cum(s, nb, 0) == 0);
            assert(cum(s, nb, c + 1) == cum(s, nb, c) + cnt(s, c, nb));
        }
        assert(cum(s, nb, bk(s, 0)) == 0) by {
            lemma_cum_mono(s, nb, 0, bk(s, 0));
        }
        assert(cum(s, nb, bk(s, 0) + 1) == cum(s, nb, bk(s, 0)) + cnt(s, bk(s, 0), nb));
    }
    while i < nblock
        invariant
            1 <= nb <= 899986,
            nb == nblock,
            s.len() == nb,
            0 <= i <= nblock,
            0 <= j <= 255,
            i < nblock ==> j <= bk(s, i as int),
            i < nblock ==> forall|c: int|
                0 <= c < 256 ==> ftabCopy[c] == if c < bk(s, i as int) {
                    0
                } else if c == bk(s, i as int) {
                    cum(s, nb, c + 1) - i
                } else {
                    cnt(s, c, nb)
                },
            pa_ok(*fa, fmap, nb),
            perm(*fa, cur_inv, nb),
            forall|k: int| 0 <= k < nb ==> s[fa.val(k) as int] as int == #[trigger] bk(s, k),
            ba.wf(),
            ba.base == eclass8,
            ba.n == ba_n,
            ba.n >= 4 * nb,
            forall|t: int|
                0 <= t < i ==> ba.init(fa.val(t) as int) && ba.val(fa.val(t) as int) == s[fa.val(t) as int],
        decreases nblock - i,
    {
        proof {
            lemma_bk(s, i as int);
        }
        while ftabCopy[j as usize] == 0
            invariant
                1 <= nb <= 899986,
                s.len() == nb,
                0 <= i < nb,
                0 <= j <= bk(s, i as int),
                bk(s, i as int) <= 255,
                cum(s, nb, bk(s, i as int) + 1) > i,
                forall|c: int|
                    0 <= c < 256 ==> ftabCopy[c] == if c < bk(s, i as int) {
                        0
                    } else if c == bk(s, i as int) {
                        cum(s, nb, c + 1) - i
                    } else {
                        cnt(s, c, nb)
                    },
            decreases bk(s, i as int) - j,
        {
            j = j + 1;
        }
        assert(j == bk(s, i as int));
        ftabCopy[j as usize] = ftabCopy[j as usize] - 1;
        let fi: u32 = rd(fmap, i as usize, Tracked(&*fa));
        let ghost ba_pre = *ba;
        wr(eclass8, fi as usize, j as u8, Tracked(&mut *ba));
        proof {
            assert(j as u8 == s[fi as int]);
            assert forall|t: int|
                0 <= t < i + 1 implies ba.init(fa.val(t) as int) && ba.val(fa.val(t) as int) == s[fa.val(t) as int] by {
                if t < i {
                    assert(cur_inv[fa.val(t) as int] == t);
                    assert(cur_inv[fi as int] == i);
                    assert(fa.val(t) != fi);
                    assert(ba.m[fa.val(t) as int] == ba_pre.m[fa.val(t) as int]);
                }
            }
            if i + 1 < nb {
                lemma_bk(s, (i + 1) as int);
                let b_cur = bk(s, i as int);
                let b_nxt = bk(s, (i + 1) as int);
                if i + 1 < cum(s, nb, b_cur + 1) {
                    lemma_bk_unique(s, (i + 1) as int, b_cur);
                    assert(b_nxt == b_cur);
                } else {
                    assert(i + 1 == cum(s, nb, b_cur + 1));
                    if b_nxt <= b_cur {
                        lemma_cum_mono(s, nb, b_nxt + 1, b_cur + 1);
                        assert(false);
                    }
                    assert(b_nxt > b_cur);
                    assert forall|c: int| b_cur < c < b_nxt implies cnt(s, c, nb) == 0 by {
                        lemma_cnt_bounds(s, c, nb);
                        lemma_cum_mono(s, nb, b_cur + 1, c);
                        lemma_cum_mono(s, nb, c + 1, b_nxt);
                        assert(cum(s, nb, c + 1) == cum(s, nb, c) + cnt(s, c, nb));
                    }
                    assert(cum(s, nb, b_nxt) == i + 1) by {
                        lemma_cum_mono(s, nb, b_cur + 1, b_nxt);
                    }
                    assert(cum(s, nb, b_nxt + 1) == cum(s, nb, b_nxt) + cnt(s, b_nxt, nb));
                }
            }
        }
        i = i + 1;
    }

    // AssertH ( j < 256, 1005 );
    if !(j < 256) {
        BZ2_bz__AssertH__fail(1005);
    }

    proof {
        lemma_perm_to_range_ok(*fa, cur_inv, nb);
        assert forall|k: int| #![trigger ba.m[k]] 0 <= k < nb implies ba.init(k) && ba.val(k) == old(ba).val(k) by {
            let t = cur_inv[k];
            assert(0 <= t < nb && fa.val(t) as int == k);
            assert(ba.init(k) && ba.val(k) == s[k]);
        }
    }

    Ghost(cur_inv)
}

} // verus!
