// mainSimpleSort, mmed3 and mainQSort3 (blocksort.c:472-728 of the patched
// tree build/blocksort/src), with the macros they use, translated statement
// by statement. The C is in the comments, with file:line, above the Rust.
use crate::arr::*;
use crate::estate::{ini, val};
use crate::gtu::*;
use crate::shell_proof::*;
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

/// sigma with the images of a and b exchanged.
pub open spec fn swap_map(sg: Map<int, int>, a: int, b: int) -> Map<int, int> {
    sg.insert(a, sg[b]).insert(b, sg[a])
}

/// Exchanging two cells of [lo, hi] keeps perm_of, with sigma swapped.
pub proof fn lemma_swap(o: Arr<u32>, p: Arr<u32>, q: Arr<u32>, lo: int, hi: int, sg: Map<int, int>, a: int, b: int)
    requires
        perm_of(o, p, lo, hi, sg),
        lo <= a <= hi,
        lo <= b <= hi,
        q.wf(),
        q.base == p.base,
        q.n == p.n,
        q.init(a),
        q.init(b),
        q.val(a) == p.val(b),
        q.val(b) == p.val(a),
        forall|t: int| #![trigger q.m[t]] t != a && t != b ==> q.m[t] == p.m[t],
    ensures
        perm_of(o, q, lo, hi, swap_map(sg, a, b)),
{
    let s = swap_map(sg, a, b);
    assert(lo <= sg[a] <= hi && lo <= sg[b] <= hi);
    assert forall|t: int| #![trigger s[t]] lo <= t <= hi implies lo <= s[t]
        <= hi by {
        assert(lo <= sg[t] <= hi);
    }
    assert forall|t1: int, t2: int|
        #![trigger s[t1], s[t2]]
        lo <= t1 <= hi && lo <= t2 <= hi && t1 != t2 implies s[t1] != s[t2] by {
        assert(lo <= sg[t1] <= hi && lo <= sg[t2] <= hi);
        if a != b {
            assert(sg[a] != sg[b]);
        }
        if t1 != a && t1 != b {
            assert(sg[t1] != sg[a] && sg[t1] != sg[b]);
        }
        if t2 != a && t2 != b {
            assert(sg[t2] != sg[a] && sg[t2] != sg[b]);
        }
    }
    assert forall|t: int| #![trigger q.m[t]] lo <= t <= hi implies q.init(t) && q.val(t) == o.val(
        s[t],
    ) by {
        if t == b {
            assert(s[t] == sg[a]);
            assert(p.m[a] == p.m[a]);
        } else if t == a {
            assert(s[t] == sg[b]);
            assert(p.m[b] == p.m[b]);
        } else {
            assert(s[t] == sg[t]);
            assert(q.m[t] == p.m[t]);
            assert(p.m[t] == p.m[t]);
        }
    }
    assert(forall|t: int|
        #![trigger s[t]]
        lo <= t <= hi ==> lo <= s[t] <= hi);
    assert(forall|t1: int, t2: int|
        #![trigger s[t1], s[t2]]
        lo <= t1 <= hi && lo <= t2 <= hi && t1 != t2 ==> s[t1] != s[t2]);
    assert(sigma_ok(s, lo, hi));
    assert(same_outside(o, q, lo, hi));
}

/* C, blocksort.c:567-568
#define mswap(zz1, zz2) \
   { Int32 zztmp = zz1; zz1 = zz2; zz2 = zztmp; }
*/
// mswap(ptr[a], ptr[b]), the only use: the macro's block as a function.
// zztmp is an Int32: the UInt32 ptr[a] is converted to Int32 and back (the
// values are below nblock, so both conversions keep them).
#[inline(always)]
pub fn mswap(ptr: *mut u32, a: i32, b: i32, Tracked(pa): Tracked<&mut Arr<u32>>)
    requires
        old(pa).wf(),
        old(pa).base == ptr,
        0 <= a < old(pa).n,
        0 <= b < old(pa).n,
        old(pa).init(a as int),
        old(pa).init(b as int),
        old(pa).val(a as int) < 0x8000_0000,
    ensures
        final(pa).wf(),
        final(pa).base == ptr,
        final(pa).n == old(pa).n,
        final(pa).init(a as int),
        final(pa).init(b as int),
        final(pa).val(a as int) == old(pa).val(b as int),
        final(pa).val(b as int) == old(pa).val(a as int),
        forall|t: int| #![trigger final(pa).m[t]] t != a && t != b ==> final(pa).m[t] == old(pa).m[t],
{
    let zztmp: i32 = rd(ptr, a as usize, Tracked(&*pa)) as i32;
    let zz2: u32 = rd(ptr, b as usize, Tracked(&*pa));
    wr(ptr, a as usize, zz2, Tracked(&mut *pa));
    wr(ptr, b as usize, zztmp as u32, Tracked(&mut *pa));
}

/* C, blocksort.c:570-579
#define mvswap(zzp1, zzp2, zzn)       \
{                                     \
   Int32 yyp1 = (zzp1);               \
   Int32 yyp2 = (zzp2);               \
   Int32 yyn  = (zzn);                \
   while (yyn > 0) {                  \
      mswap(ptr[yyp1], ptr[yyp2]);    \
      yyp1++; yyp2++; yyn--;          \
   }                                  \
}
*/
// The macro's block as a function; ghost: the permutation of [lo, hi].
pub fn mvswap(
    ptr: *mut u32,
    zzp1: i32,
    zzp2: i32,
    zzn: i32,
    Tracked(pa): Tracked<&mut Arr<u32>>,
    Ghost(pa0): Ghost<Arr<u32>>,
    Ghost(lo): Ghost<int>,
    Ghost(hi): Ghost<int>,
    Ghost(nblock): Ghost<int>,
    Ghost(sg): Ghost<Map<int, int>>,
) -> (sg2: Ghost<Map<int, int>>)
    requires
        perm_of(pa0, *old(pa), lo, hi, sg),
        range_ok(pa0, lo, hi, nblock),
        old(pa).base == ptr,
        0 <= lo,
        hi < old(pa).n,
        hi < 0x7fff_ffff,
        nblock <= 0x8000_0000,
        zzn >= 0,
        lo <= zzp1,
        zzp1 + zzn - 1 <= hi,
        lo <= zzp2,
        zzp2 + zzn - 1 <= hi,
    ensures
        perm_of(pa0, *final(pa), lo, hi, sg2@),
{
    let mut yyp1: i32 = zzp1;
    let mut yyp2: i32 = zzp2;
    let mut yyn: i32 = zzn;
    let ghost mut s = sg;
    while yyn > 0
        invariant
            perm_of(pa0, *pa, lo, hi, s),
            range_ok(pa0, lo, hi, nblock),
            pa.base == ptr,
            0 <= lo,
            hi < pa.n,
            hi < 0x7fff_ffff,
            nblock <= 0x8000_0000,
            yyn >= 0,
            lo <= yyp1,
            yyp1 + yyn - 1 <= hi,
            lo <= yyp2,
            yyp2 + yyn - 1 <= hi,
        decreases yyn,
    {
        proof {
            lemma_perm_range_ok(pa0, *pa, lo, hi, s, nblock);
        }
        let ghost p = *pa;
        mswap(ptr, yyp1, yyp2, Tracked(&mut *pa));
        proof {
            lemma_swap(pa0, p, *pa, lo, hi, s, yyp1 as int, yyp2 as int);
            s = swap_map(s, yyp1 as int, yyp2 as int);
        }
        yyp1 = yyp1 + 1;
        yyp2 = yyp2 + 1;
        yyn = yyn - 1;
    }
    Ghost(s)
}

/// The state of an insertion of mainSimpleSort: ptr[lo ..= hi] is pa0's
/// permuted by sg, except at the hole j, which holds a copy of a neighbour;
/// v, taken out at the start, belongs at sg[j].
pub open spec fn holey(pa0: Arr<u32>, pa: Arr<u32>, lo: int, hi: int, sg: Map<int, int>, j: int, v: u32) -> bool {
    &&& same_outside(pa0, pa, lo, hi)
    &&& sigma_ok(sg, lo, hi)
    &&& lo <= j <= hi
    &&& pa0.val(sg[j]) == v
    &&& forall|t: int|
        #![trigger pa.m[t]]
        lo <= t <= hi ==> pa.init(t) && (t != j ==> pa.val(t) == pa0.val(sg[t]))
}

/// No hole: holey at any j is perm_of.
pub proof fn lemma_fill(pa0: Arr<u32>, p: Arr<u32>, q: Arr<u32>, lo: int, hi: int, sg: Map<int, int>, j: int, v: u32)
    requires
        holey(pa0, p, lo, hi, sg, j, v),
        q.wf(),
        q.base == p.base,
        q.n == p.n,
        q.init(j),
        q.val(j) == v,
        forall|t: int| #![trigger q.m[t]] t != j ==> q.m[t] == p.m[t],
    ensures
        perm_of(pa0, q, lo, hi, sg),
{
    assert forall|t: int| #![trigger q.m[t]] lo <= t <= hi implies q.init(t) && q.val(t) == pa0.val(
        sg[t],
    ) by {
        if t != j {
            assert(p.m[t] == p.m[t]);
        }
    }
}

/// Taking v out of a full permutation leaves a hole at its place.
pub proof fn lemma_take(pa0: Arr<u32>, p: Arr<u32>, lo: int, hi: int, sg: Map<int, int>, i: int)
    requires
        perm_of(pa0, p, lo, hi, sg),
        lo <= i <= hi,
    ensures
        holey(pa0, p, lo, hi, sg, i, p.val(i)),
{
    assert(p.m[i] == p.m[i]);
}

/// ptr[j] = ptr[j-h]: the hole moves to j - h, sigma swapped.
pub proof fn lemma_shift(pa0: Arr<u32>, p: Arr<u32>, q: Arr<u32>, lo: int, hi: int, sg: Map<int, int>, j: int, h: int, v: u32)
    requires
        holey(pa0, p, lo, hi, sg, j, v),
        lo <= j - h,
        h >= 1,
        q.wf(),
        q.base == p.base,
        q.n == p.n,
        q.init(j),
        q.val(j) == p.val(j - h),
        forall|t: int| #![trigger q.m[t]] t != j ==> q.m[t] == p.m[t],
    ensures
        holey(pa0, q, lo, hi, swap_map(sg, j, j - h), j - h, v),
{
    let s2 = swap_map(sg, j, j - h);
    assert(lo <= sg[j - h] <= hi && lo <= sg[j] <= hi);
    assert forall|t: int| #![trigger s2[t]] lo <= t <= hi implies lo <= s2[t]
        <= hi by {
        assert(lo <= sg[t] <= hi);
    }
    assert forall|t1: int, t2: int|
        #![trigger s2[t1], s2[t2]]
        lo <= t1 <= hi && lo <= t2 <= hi && t1 != t2 implies s2[t1] != s2[t2] by {
        assert(lo <= sg[t1] <= hi && lo <= sg[t2] <= hi);
        assert(sg[j] != sg[j - h]);
        if t1 != j && t1 != j - h {
            assert(sg[t1] != sg[j] && sg[t1] != sg[j - h]);
        }
        if t2 != j && t2 != j - h {
            assert(sg[t2] != sg[j] && sg[t2] != sg[j - h]);
        }
    }
    assert forall|t: int| #![trigger q.m[t]] lo <= t <= hi implies q.init(t) && (t != j - h ==> q.val(t)
        == pa0.val(s2[t])) by {
        assert(p.m[t] == p.m[t]);
        assert(p.m[j - h] == p.m[j - h]);
    }
}

/// The ptr value at t of a hole state differs from v when t is not the hole.
pub proof fn lemma_ne(pa0: Arr<u32>, p: Arr<u32>, lo: int, hi: int, sg: Map<int, int>, j: int, v: u32, t: int, nblock: int)
    requires
        holey(pa0, p, lo, hi, sg, j, v),
        range_ok(pa0, lo, hi, nblock),
        lo <= t <= hi,
        t != j,
    ensures
        p.val(t) != v,
        (p.val(t) as int) < nblock,
        (v as int) < nblock,
{
    assert(lo <= sg[t] <= hi && lo <= sg[j] <= hi);
    assert(sg[t] != sg[j]);
    assert(p.m[t] == p.m[t]);
    assert(pa0.m[sg[t]] == pa0.m[sg[t]]);
    assert(pa0.m[sg[j]] == pa0.m[sg[j]]);
}

/// The facts that do not change during the sorts.
pub open spec fn ctx(ba: Arr<u8>, block: *mut u8, qa: Arr<u16>, quadrant: *mut u16, pa: Arr<u32>, ptr: *mut u32, nblock: int) -> bool {
    &&& bq_ok(ba, block, qa, quadrant, nblock)
    &&& nb_ok(nblock)
    &&& pa_ok(pa, ptr, nblock)
}

/// The fixed facts of a mainSimpleSort call.
pub open spec fn sctx(pa0: Arr<u32>, ptr: *mut u32, lo: int, hi: int, d: int, nblock: int, bigN: int, cost: int, b0: int) -> bool {
    &&& 0 <= lo
    &&& hi < nblock
    &&& bigN == hi - lo + 1
    &&& 2 <= bigN <= nblock
    &&& 0 <= d <= 15
    &&& range_ok(pa0, lo, hi, nblock)
    &&& pa0.base == ptr
    &&& cost == gtu_cost(nblock)
    &&& 0 <= cost <= 112502
    &&& b0 >= 0
}

/* C, blocksort.c:472-482
/*--
   Knuth's increments seem to work better
   than Incerpi-Sedgewick here.  Possibly
   because the number of elems to sort is
   usually small, typically <= 20.
--*/
static
Int32 incs[14] = { 1, 4, 13, 40, 121, 364, 1093, 3280,
                   9841, 29524, 88573, 265720,
                   797161, 2391484 };
*/
// A local array in the translation (the static table is never written).
pub open spec fn incs_ok(incs: [i32; 14]) -> bool {
    incs@ =~= seq![1i32, 4, 13, 40, 121, 364, 1093, 3280, 9841, 29524, 88573, 265720, 797161, 2391484]
}

/* C, blocksort.c:484-495
static
void mainSimpleSort ( UInt32* ptr,
                      UChar*  block,
                      UInt16* quadrant,
                      Int32   nblock,
                      Int32   lo,
                      Int32   hi,
                      Int32   d,
                      Int32*  budget )
{
   Int32 i, j, h, bigN, hp;
   UInt32 v;
*/
#[verifier::rlimit(100)]
pub fn mainSimpleSort(
    ptr: *mut u32,
    block: *mut u8,
    quadrant: *mut u16,
    nblock: i32,
    lo: i32,
    hi: i32,
    d: i32,
    budget: &mut i32,
    Tracked(pa): Tracked<&mut Arr<u32>>,
    Tracked(ba): Tracked<&Arr<u8>>,
    Tracked(qa): Tracked<&Arr<u16>>,
) -> (sigma: Ghost<Map<int, int>>)
    requires
        ctx(*ba, block, *qa, quadrant, *old(pa), ptr, nblock as int),
        0 <= lo,
        hi < nblock,
        lo <= hi + 1,
        0 <= d <= 15,
        range_ok(*old(pa), lo as int, hi as int, nblock as int),
        *old(budget) >= 0,
    ensures
        perm_of(*old(pa), *final(pa), lo as int, hi as int, sigma@),
{
    let mut i: i32;
    let mut j: i32;
    let mut h: i32;
    let mut bigN: i32;
    let mut hp: i32;
    let mut v: u32;
    let incs: [i32; 14] = [
        1,
        4,
        13,
        40,
        121,
        364,
        1093,
        3280,
        9841,
        29524,
        88573,
        265720,
        797161,
        2391484,
    ];
    let ghost pa0 = *pa;
    let ghost mut sg: Map<int, int> = id_map(lo as int, hi as int);
    let ghost cost = gtu_cost(nblock as int);
    let ghost b0 = *budget as int;
    assert(perm_of(pa0, *pa, lo as int, hi as int, sg));

    /* C, blocksort.c:497-498
   bigN = hi - lo + 1;
   if (bigN < 2) return;
    */
    bigN = hi - lo + 1;
    if bigN < 2 {
        return Ghost(sg);
    }
    /* C, blocksort.c:500-502
   hp = 0;
   while (incs[hp] < bigN) hp++;
   hp--;
    */
    hp = 0;
    while incs[hp as usize] < bigN
        invariant
            0 <= hp <= 13,
            bigN == hi - lo + 1,
            2 <= bigN <= nblock,
            nb_ok(nblock as int),
            incs_ok(incs),
            forall|k: int| 0 <= k < hp ==> incs@[k] < bigN,
        decreases 13 - hp,
    {
        hp = hp + 1;
    }
    hp = hp - 1;

    let ghost mut first_pass: bool = true;
    let ghost mut prev_used: int = 0;
    proof {
        assert(incs@[hp as int + 1] >= bigN);
        assert(incs@[hp as int + 1] == 3 * incs@[hp as int] + 1);
        lemma_k_sorted_vacuous(*ba, *qa, nblock as int, d as int, *pa, lo as int, hi as int, 3 * incs@[hp as int] + 1);
        lemma_k_sorted_vacuous(*ba, *qa, nblock as int, d as int, *pa, lo as int, hi as int, 9 * incs@[hp as int] + 4);
    }

    /* C, blocksort.c:504-505
   for (; hp >= 0; hp--) {
      h = incs[hp];
    */
    while hp >= 0
        invariant
            ctx(*ba, block, *qa, quadrant, *pa, ptr, nblock as int),
            sctx(pa0, ptr, lo as int, hi as int, d as int, nblock as int, bigN as int, cost, b0),
            pa0 == *old(pa),
            -1 <= hp <= 12,
            hp >= 0 ==> incs@[hp as int] < bigN,
            hp >= 0 ==> is_knuth_inc(incs@[hp as int] as int),
            hp >= 0 ==> k_sorted(*ba, *qa, nblock as int, d as int, *pa, lo as int, hi as int, 3 * incs@[hp as int] + 1),
            hp >= 0 ==> k_sorted(*ba, *qa, nblock as int, d as int, *pa, lo as int, hi as int, 9 * incs@[hp as int] + 4),
            hp >= 0 ==> 0 <= prev_used <= 2 * (step_bound(3 * incs@[hp as int] + 1) + 1),
            hp >= 0 ==> *budget >= -prev_used * cost,
            first_pass ==> prev_used == 0,
            hp >= 0 && !first_pass ==> bigN > 3 * incs@[hp as int] + 1,
            incs_ok(incs),
            perm_of(pa0, *pa, lo as int, hi as int, sg),
        decreases hp + 1,
    {
        h = incs[hp as usize];
        let ghost pa_pass = *pa;
        let ghost mut sg_pass: Map<int, int> = id_map(lo as int, hi as int);
        assert(perm_of(pa_pass, *pa, lo as int, hi as int, sg_pass));
        proof {
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(0, h as int);
            assert(h_perm(sg_pass, lo as int, hi as int, lo as int + h as int, h as int));
            reveal(h_sorted_upto);
            assert(h_sorted_upto(*ba, *qa, nblock as int, d as int, *pa, lo as int, lo as int + h as int, h as int));
        }
        let ghost mut next_prev_used: int = 0;

        /* C, blocksort.c:507-508
      i = lo + h;
      while (True) {
        */
        i = lo + h;
        loop
            invariant_except_break
                i == lo + h ==> *budget >= -prev_used * cost,
                i > lo + h ==> *budget >= 0,
            invariant
                ctx(*ba, block, *qa, quadrant, *pa, ptr, nblock as int),
                sctx(pa0, ptr, lo as int, hi as int, d as int, nblock as int, bigN as int, cost, b0),
                pa0 == *old(pa),
                0 <= hp <= 12,
                h == incs@[hp as int],
                is_knuth_inc(h as int),
                1 <= h < bigN,
                lo + h <= i <= hi + 1,
                incs_ok(incs),
                perm_of(pa0, *pa, lo as int, hi as int, sg),
                perm_of(pa_pass, *pa, lo as int, hi as int, sg_pass),
                h_perm(sg_pass, lo as int, hi as int, i as int, h as int),
                k_sorted(*ba, *qa, nblock as int, d as int, pa_pass, lo as int, hi as int, 3 * h + 1),
                k_sorted(*ba, *qa, nblock as int, d as int, pa_pass, lo as int, hi as int, 9 * h + 4),
                h_sorted_upto(*ba, *qa, nblock as int, d as int, *pa, lo as int, i as int, h as int),
                0 <= prev_used <= 2 * (step_bound(3 * h + 1) + 1),
                first_pass ==> prev_used == 0,
                !first_pass ==> bigN > 3 * h + 1,
            ensures
                i == hi + 1,
                0 <= next_prev_used <= 2 * (step_bound(h as int) + 1),
                *budget >= -next_prev_used * cost,
            decreases hi + 1 - i,
        {
            let ghost base_prev: int = if i == lo + h { prev_used } else { 0 };
            let ghost mut iter_used: int = 0;
            assert(*budget >= -(base_prev * cost)) by {
                if i == lo + h {
                    assert(-(prev_used * cost) == -prev_used * cost) by (nonlinear_arith);
                } else {
                    assert(base_prev * cost == 0);
                }
            }

            /* C, blocksort.c:510-522
         /*-- copy 1 --*/
         if (i > hi) break;
         v = ptr[i];
         j = i;
         while ( mainGtU (
                    ptr[j-h]+d, v+d, block, quadrant, nblock, budget
                 ) ) {
            ptr[j] = ptr[j-h];
            j = j - h;
            if (j <= (lo + h - 1)) break;
         }
         ptr[j] = v;
         i++;
            */
            if i > hi {
                proof {
                    assert(i > lo + h);
                    next_prev_used = 0;
                }
                break;
            }
            v = rd(ptr, i as usize, Tracked(&*pa));
            j = i;
            let ghost bnd: int = step_bound(h as int);
            let ghost j_stop: int = i as int - (bnd + 1) * (h as int);
            let ghost pa_pre = *pa;
            let ghost mut steps: int = 0;
            proof {
                if j_stop >= lo {
                    lemma_insertion_stop(
                        *ba, *qa, nblock as int, d as int,
                        pa_pass, *pa, sg_pass, lo as int, hi as int, h as int, i as int,
                    );
                }
                lemma_holey_sorted_init(*ba, *qa, nblock as int, d as int, *pa, lo as int, i as int, h as int, v);
                lemma_take(pa0, *pa, lo as int, hi as int, sg, i as int);
                lemma_take(pa_pass, *pa, lo as int, hi as int, sg_pass, i as int);
            }
            loop
                invariant_except_break
                    lo + h <= j,
                    j > j_stop,
                    j == i as int - steps * (h as int),
                    0 <= steps <= bnd,
                invariant
                    ctx(*ba, block, *qa, quadrant, *pa, ptr, nblock as int),
                    sctx(pa0, ptr, lo as int, hi as int, d as int, nblock as int, bigN as int, cost, b0),
                    pa0 == *old(pa),
                    is_knuth_inc(h as int),
                    bnd == step_bound(h as int),
                    j_stop == i as int - (bnd + 1) * (h as int),
                    1 <= h,
                    lo <= j <= i <= hi,
                    0 <= steps <= bnd + 1,
                    j_stop >= lo ==> pa.m[j_stop] == pa_pre.m[j_stop] && !gt_at(*ba, *qa, nblock as int, d as int, pa_pre.val(j_stop) as int, v as int),
                    holey(pa0, *pa, lo as int, hi as int, sg, j as int, v),
                    holey(pa_pass, *pa, lo as int, hi as int, sg_pass, j as int, v),
                    h_perm(sg_pass, lo as int, hi as int, i as int + 1, h as int),
                    holey_sorted(*ba, *qa, nblock as int, d as int, *pa, lo as int, i as int, h as int, j as int, v),
                    0 <= base_prev <= 2 * (step_bound(3 * h + 1) + 1),
                    iter_used == 0,
                    *budget >= -((base_prev + steps) * cost),
                ensures
                    0 <= steps <= bnd + 1,
                    lo + h <= j ==> !gt_at(*ba, *qa, nblock as int, d as int, pa.val(j - h) as int, v as int),
                    *budget >= -((base_prev + steps) * cost),
                decreases j,
            {
                let pj: u32 = rd(ptr, (j - h) as usize, Tracked(&*pa));
                proof {
                    lemma_ne(pa0, *pa, lo as int, hi as int, sg, j as int, v, j - h, nblock as int);
                    lemma_shell_budget(h as int, cost, steps, base_prev);
                }
                let gt: bool = mainGtU(
                    pj + d as u32,
                    v + d as u32,
                    block,
                    quadrant,
                    nblock as u32,
                    budget,
                    Tracked(ba),
                    Tracked(qa),
                );
                proof {
                    assert((base_prev + steps + 1) * cost == (base_prev + steps) * cost + cost) by (nonlinear_arith);
                    steps = steps + 1;
                }
                if !gt {
                    break;
                }
                assert(j - h == i as int - steps * (h as int) && j - h >= j_stop) by (nonlinear_arith)
                    requires
                        j == i as int - (steps - 1) * (h as int),
                        j_stop == i as int - (bnd + 1) * (h as int),
                        steps <= bnd + 1,
                        h >= 1,
                ;
                assert(j - h > j_stop) by {
                    if j - h == j_stop {
                        assert(j_stop >= lo);
                        assert(pa.m[j_stop] == pa_pre.m[j_stop]);
                        assert(pj == pa_pre.val(j_stop));
                        assert(false);
                    }
                }
                let ghost p = *pa;
                wr(ptr, j as usize, pj, Tracked(&mut *pa));
                proof {
                    lemma_shift(pa0, p, *pa, lo as int, hi as int, sg, j as int, h as int, v);
                    lemma_shift(pa_pass, p, *pa, lo as int, hi as int, sg_pass, j as int, h as int, v);
                    lemma_h_perm_swap(sg_pass, lo as int, hi as int, i as int, h as int, j as int);
                    lemma_holey_sorted_shift(*ba, *qa, nblock as int, d as int, p, *pa, lo as int, i as int, h as int, j as int, v);
                    sg = swap_map(sg, j as int, j - h);
                    sg_pass = swap_map(sg_pass, j as int, j - h);
                }
                j = j - h;
                assert(steps <= bnd) by (nonlinear_arith)
                    requires
                        j > j_stop,
                        j == i as int - steps * (h as int),
                        j_stop == i as int - (bnd + 1) * (h as int),
                        h >= 1,
                ;
                if j <= (lo + h - 1) {
                    break;
                }
            }
            let ghost p = *pa;
            wr(ptr, j as usize, v, Tracked(&mut *pa));
            proof {
                lemma_fill(pa0, p, *pa, lo as int, hi as int, sg, j as int, v);
                lemma_fill(pa_pass, p, *pa, lo as int, hi as int, sg_pass, j as int, v);
                lemma_holey_sorted_fill(*ba, *qa, nblock as int, d as int, p, *pa, lo as int, i as int, h as int, j as int, v);
                iter_used = steps;
            }
            i = i + 1;

            /* C, blocksort.c:524-536
         /*-- copy 2 --*/
         if (i > hi) break;
         v = ptr[i];
         j = i;
         while ( mainGtU (
                    ptr[j-h]+d, v+d, block, quadrant, nblock, budget
                 ) ) {
            ptr[j] = ptr[j-h];
            j = j - h;
            if (j <= (lo + h - 1)) break;
         }
         ptr[j] = v;
         i++;
            */
            if i > hi {
                proof {
                    if i - 1 == lo + h {
                        assert(bigN == h + 1);
                        assert(first_pass);
                        assert(base_prev == 0);
                    }
                    assert(base_prev == 0);
                    next_prev_used = iter_used;
                    assert(-(next_prev_used * cost) == -next_prev_used * cost) by (nonlinear_arith);
                }
                break;
            }
            v = rd(ptr, i as usize, Tracked(&*pa));
            j = i;
            let ghost j_stop: int = i as int - (bnd + 1) * (h as int);
            let ghost pa_pre = *pa;
            let ghost mut steps: int = 0;
            proof {
                if j_stop >= lo {
                    lemma_insertion_stop(
                        *ba, *qa, nblock as int, d as int,
                        pa_pass, *pa, sg_pass, lo as int, hi as int, h as int, i as int,
                    );
                }
                lemma_holey_sorted_init(*ba, *qa, nblock as int, d as int, *pa, lo as int, i as int, h as int, v);
                lemma_take(pa0, *pa, lo as int, hi as int, sg, i as int);
                lemma_take(pa_pass, *pa, lo as int, hi as int, sg_pass, i as int);
            }
            loop
                invariant_except_break
                    lo + h <= j,
                    j > j_stop,
                    j == i as int - steps * (h as int),
                    0 <= steps <= bnd,
                invariant
                    ctx(*ba, block, *qa, quadrant, *pa, ptr, nblock as int),
                    sctx(pa0, ptr, lo as int, hi as int, d as int, nblock as int, bigN as int, cost, b0),
                    pa0 == *old(pa),
                    is_knuth_inc(h as int),
                    bnd == step_bound(h as int),
                    j_stop == i as int - (bnd + 1) * (h as int),
                    1 <= h,
                    lo <= j <= i <= hi,
                    0 <= steps <= bnd + 1,
                    j_stop >= lo ==> pa.m[j_stop] == pa_pre.m[j_stop] && !gt_at(*ba, *qa, nblock as int, d as int, pa_pre.val(j_stop) as int, v as int),
                    holey(pa0, *pa, lo as int, hi as int, sg, j as int, v),
                    holey(pa_pass, *pa, lo as int, hi as int, sg_pass, j as int, v),
                    h_perm(sg_pass, lo as int, hi as int, i as int + 1, h as int),
                    holey_sorted(*ba, *qa, nblock as int, d as int, *pa, lo as int, i as int, h as int, j as int, v),
                    0 <= base_prev <= 2 * (step_bound(3 * h + 1) + 1),
                    0 <= iter_used <= bnd + 1,
                    *budget >= -((base_prev + iter_used + steps) * cost),
                ensures
                    0 <= steps <= bnd + 1,
                    lo + h <= j ==> !gt_at(*ba, *qa, nblock as int, d as int, pa.val(j - h) as int, v as int),
                    *budget >= -((base_prev + iter_used + steps) * cost),
                decreases j,
            {
                let pj: u32 = rd(ptr, (j - h) as usize, Tracked(&*pa));
                proof {
                    lemma_ne(pa0, *pa, lo as int, hi as int, sg, j as int, v, j - h, nblock as int);
                    lemma_shell_budget(h as int, cost, iter_used + steps, base_prev);
                }
                let gt: bool = mainGtU(
                    pj + d as u32,
                    v + d as u32,
                    block,
                    quadrant,
                    nblock as u32,
                    budget,
                    Tracked(ba),
                    Tracked(qa),
                );
                proof {
                    assert((base_prev + iter_used + steps + 1) * cost == (base_prev + iter_used + steps) * cost + cost) by (nonlinear_arith);
                    steps = steps + 1;
                }
                if !gt {
                    break;
                }
                assert(j - h == i as int - steps * (h as int) && j - h >= j_stop) by (nonlinear_arith)
                    requires
                        j == i as int - (steps - 1) * (h as int),
                        j_stop == i as int - (bnd + 1) * (h as int),
                        steps <= bnd + 1,
                        h >= 1,
                ;
                assert(j - h > j_stop) by {
                    if j - h == j_stop {
                        assert(j_stop >= lo);
                        assert(pa.m[j_stop] == pa_pre.m[j_stop]);
                        assert(pj == pa_pre.val(j_stop));
                        assert(false);
                    }
                }
                let ghost p = *pa;
                wr(ptr, j as usize, pj, Tracked(&mut *pa));
                proof {
                    lemma_shift(pa0, p, *pa, lo as int, hi as int, sg, j as int, h as int, v);
                    lemma_shift(pa_pass, p, *pa, lo as int, hi as int, sg_pass, j as int, h as int, v);
                    lemma_h_perm_swap(sg_pass, lo as int, hi as int, i as int, h as int, j as int);
                    lemma_holey_sorted_shift(*ba, *qa, nblock as int, d as int, p, *pa, lo as int, i as int, h as int, j as int, v);
                    sg = swap_map(sg, j as int, j - h);
                    sg_pass = swap_map(sg_pass, j as int, j - h);
                }
                j = j - h;
                assert(steps <= bnd) by (nonlinear_arith)
                    requires
                        j > j_stop,
                        j == i as int - steps * (h as int),
                        j_stop == i as int - (bnd + 1) * (h as int),
                        h >= 1,
                ;
                if j <= (lo + h - 1) {
                    break;
                }
            }
            let ghost p = *pa;
            wr(ptr, j as usize, v, Tracked(&mut *pa));
            proof {
                lemma_fill(pa0, p, *pa, lo as int, hi as int, sg, j as int, v);
                lemma_fill(pa_pass, p, *pa, lo as int, hi as int, sg_pass, j as int, v);
                lemma_holey_sorted_fill(*ba, *qa, nblock as int, d as int, p, *pa, lo as int, i as int, h as int, j as int, v);
                iter_used = iter_used + steps;
            }
            i = i + 1;

            /* C, blocksort.c:538-550
         /*-- copy 3 --*/
         if (i > hi) break;
         v = ptr[i];
         j = i;
         while ( mainGtU (
                    ptr[j-h]+d, v+d, block, quadrant, nblock, budget
                 ) ) {
            ptr[j] = ptr[j-h];
            j = j - h;
            if (j <= (lo + h - 1)) break;
         }
         ptr[j] = v;
         i++;
            */
            if i > hi {
                proof {
                    if i - 2 == lo + h {
                        assert(bigN == h + 2);
                        assert(bigN <= 3 * h + 1);
                        assert(first_pass);
                        assert(base_prev == 0);
                    }
                    assert(base_prev == 0);
                    next_prev_used = iter_used;
                    assert(-(next_prev_used * cost) == -next_prev_used * cost) by (nonlinear_arith);
                }
                break;
            }
            v = rd(ptr, i as usize, Tracked(&*pa));
            j = i;
            let ghost j_stop: int = i as int - (bnd + 1) * (h as int);
            let ghost pa_pre = *pa;
            let ghost mut steps: int = 0;
            proof {
                if j_stop >= lo {
                    lemma_insertion_stop(
                        *ba, *qa, nblock as int, d as int,
                        pa_pass, *pa, sg_pass, lo as int, hi as int, h as int, i as int,
                    );
                }
                lemma_holey_sorted_init(*ba, *qa, nblock as int, d as int, *pa, lo as int, i as int, h as int, v);
                lemma_take(pa0, *pa, lo as int, hi as int, sg, i as int);
                lemma_take(pa_pass, *pa, lo as int, hi as int, sg_pass, i as int);
            }
            loop
                invariant_except_break
                    lo + h <= j,
                    j > j_stop,
                    j == i as int - steps * (h as int),
                    0 <= steps <= bnd,
                invariant
                    ctx(*ba, block, *qa, quadrant, *pa, ptr, nblock as int),
                    sctx(pa0, ptr, lo as int, hi as int, d as int, nblock as int, bigN as int, cost, b0),
                    pa0 == *old(pa),
                    is_knuth_inc(h as int),
                    bnd == step_bound(h as int),
                    j_stop == i as int - (bnd + 1) * (h as int),
                    1 <= h,
                    lo <= j <= i <= hi,
                    0 <= steps <= bnd + 1,
                    j_stop >= lo ==> pa.m[j_stop] == pa_pre.m[j_stop] && !gt_at(*ba, *qa, nblock as int, d as int, pa_pre.val(j_stop) as int, v as int),
                    holey(pa0, *pa, lo as int, hi as int, sg, j as int, v),
                    holey(pa_pass, *pa, lo as int, hi as int, sg_pass, j as int, v),
                    h_perm(sg_pass, lo as int, hi as int, i as int + 1, h as int),
                    holey_sorted(*ba, *qa, nblock as int, d as int, *pa, lo as int, i as int, h as int, j as int, v),
                    0 <= base_prev <= 2 * (step_bound(3 * h + 1) + 1),
                    0 <= iter_used <= 2 * (bnd + 1),
                    *budget >= -((base_prev + iter_used + steps) * cost),
                ensures
                    0 <= steps <= bnd + 1,
                    lo + h <= j ==> !gt_at(*ba, *qa, nblock as int, d as int, pa.val(j - h) as int, v as int),
                    *budget >= -((base_prev + iter_used + steps) * cost),
                decreases j,
            {
                let pj: u32 = rd(ptr, (j - h) as usize, Tracked(&*pa));
                proof {
                    lemma_ne(pa0, *pa, lo as int, hi as int, sg, j as int, v, j - h, nblock as int);
                    lemma_shell_budget(h as int, cost, iter_used + steps, base_prev);
                }
                let gt: bool = mainGtU(
                    pj + d as u32,
                    v + d as u32,
                    block,
                    quadrant,
                    nblock as u32,
                    budget,
                    Tracked(ba),
                    Tracked(qa),
                );
                proof {
                    assert((base_prev + iter_used + steps + 1) * cost == (base_prev + iter_used + steps) * cost + cost) by (nonlinear_arith);
                    steps = steps + 1;
                }
                if !gt {
                    break;
                }
                assert(j - h == i as int - steps * (h as int) && j - h >= j_stop) by (nonlinear_arith)
                    requires
                        j == i as int - (steps - 1) * (h as int),
                        j_stop == i as int - (bnd + 1) * (h as int),
                        steps <= bnd + 1,
                        h >= 1,
                ;
                assert(j - h > j_stop) by {
                    if j - h == j_stop {
                        assert(j_stop >= lo);
                        assert(pa.m[j_stop] == pa_pre.m[j_stop]);
                        assert(pj == pa_pre.val(j_stop));
                        assert(false);
                    }
                }
                let ghost p = *pa;
                wr(ptr, j as usize, pj, Tracked(&mut *pa));
                proof {
                    lemma_shift(pa0, p, *pa, lo as int, hi as int, sg, j as int, h as int, v);
                    lemma_shift(pa_pass, p, *pa, lo as int, hi as int, sg_pass, j as int, h as int, v);
                    lemma_h_perm_swap(sg_pass, lo as int, hi as int, i as int, h as int, j as int);
                    lemma_holey_sorted_shift(*ba, *qa, nblock as int, d as int, p, *pa, lo as int, i as int, h as int, j as int, v);
                    sg = swap_map(sg, j as int, j - h);
                    sg_pass = swap_map(sg_pass, j as int, j - h);
                }
                j = j - h;
                assert(steps <= bnd) by (nonlinear_arith)
                    requires
                        j > j_stop,
                        j == i as int - steps * (h as int),
                        j_stop == i as int - (bnd + 1) * (h as int),
                        h >= 1,
                ;
                if j <= (lo + h - 1) {
                    break;
                }
            }
            let ghost p = *pa;
            wr(ptr, j as usize, v, Tracked(&mut *pa));
            proof {
                lemma_fill(pa0, p, *pa, lo as int, hi as int, sg, j as int, v);
                lemma_fill(pa_pass, p, *pa, lo as int, hi as int, sg_pass, j as int, v);
                lemma_holey_sorted_fill(*ba, *qa, nblock as int, d as int, p, *pa, lo as int, i as int, h as int, j as int, v);
            }
            i = i + 1;

            /* C, blocksort.c:552
         if (*budget < 0) return;
            */
            if *budget < 0 {
                return Ghost(sg);
            }
        }
        proof {
            lemma_h_sorted_to_k_sorted(*ba, *qa, nblock as int, d as int, *pa, lo as int, hi as int, h as int);
            lemma_h_sort_preserves_g_sort(
                *ba, *qa, nblock as int, d as int,
                pa_pass, *pa, sg_pass, lo as int, hi as int, h as int, 3 * h + 1,
            );
            prev_used = next_prev_used;
            first_pass = false;
        }
        hp = hp - 1;
    }
    Ghost(sg)
}

/* C, blocksort.c:581-592
static
__inline__
UChar mmed3 ( UChar a, UChar b, UChar c )
{
   UChar t;
   if (a > b) { t = a; a = b; b = t; };
   if (b > c) {
      b = c;
      if (a > b) b = a;
   }
   return b;
}
*/
pub fn mmed3(a: u8, b: u8, c: u8) -> (r: u8)
    ensures
        r == a || r == b || r == c,
{
    let mut a: u8 = a;
    let mut b: u8 = b;
    let mut t: u8;
    if a > b {
        t = a;
        a = b;
        b = t;
    }
    if b > c {
        b = c;
        if a > b {
            b = a;
        }
    }
    b
}

pub open spec fn pow3(k: nat) -> int
    decreases k,
{
    if k == 0 {
        1
    } else {
        3 * pow3((k - 1) as nat)
    }
}

pub proof fn lemma_pow3_pos(a: nat)
    ensures
        1 <= pow3(a),
    decreases a,
{
    if a > 0 {
        lemma_pow3_pos((a - 1) as nat);
    }
}

pub proof fn lemma_pow3_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        1 <= pow3(a) <= pow3(b),
    decreases b,
{
    if a < b {
        lemma_pow3_mono(a, (b - 1) as nat);
    } else {
        lemma_pow3_pos(a);
    }
}

/// The byte at offset d of the suffix that ptr[t] points to.
pub open spec fn bkey(ba: Arr<u8>, pa: Arr<u32>, t: int, d: int) -> int {
    ba.val(pa.val(t) + d) as int
}

pub open spec fn sq(x: int) -> int {
    x * x
}

/// The stack of mainQSort3: entries [0, sp) written; each a range inside
/// [loSt, hiSt] (maybe empty), d <= 15; the potential: the count of entry
/// k, squared, times 3^k, is at most N0^2 (N0 = hiSt - loSt + 1), and
/// above three entries, 441 * 3^(sp-3) <= N0^2. Then sp <= 22.
pub open spec fn st_ok(
    stLo: [MaybeUninit<i32>; 100],
    stHi: [MaybeUninit<i32>; 100],
    stD: [MaybeUninit<i32>; 100],
    sp: int,
    loSt: int,
    hiSt: int,
) -> bool {
    &&& 0 <= sp <= 100
    &&& forall|k: int|
        #![trigger stLo[k]]
        #![trigger stHi[k]]
        #![trigger stD[k]]
        0 <= k < sp ==> {
            &&& ini(stLo[k])
            &&& ini(stHi[k])
            &&& ini(stD[k])
            &&& loSt <= val(stLo[k])
            &&& val(stLo[k]) <= val(stHi[k]) + 1
            &&& val(stHi[k]) <= hiSt
            &&& 0 <= val(stD[k]) <= 15
            &&& sq(val(stHi[k]) - val(stLo[k]) + 1) * pow3(k as nat) <= sq(hiSt - loSt + 1)
        }
    &&& (sp <= 3 || 441 * pow3((sp - 3) as nat) <= sq(hiSt - loSt + 1))
}

pub proof fn lemma_sp_small(sp: int, N0: int)
    requires
        sp <= 3 || 441 * pow3((sp - 3) as nat) <= sq(N0),
        0 <= N0 <= 899986,
        0 <= sp,
    ensures
        sp <= 22,
{
    if sp > 22 {
        lemma_pow3_mono(20, (sp - 3) as nat);
        assert(pow3(20) == 3486784401) by (compute_only);
        assert(sq(N0) <= 899986 * 899986) by (nonlinear_arith)
            requires
                0 <= N0 <= 899986,
        ;
    }
}

/// The potential of the three pushed parts: counts c0 >= c1 >= c2 summing
/// to the parent's N, which had N^2 3^p <= N0^2 and N >= 21.
pub proof fn lemma_push3(c0: int, c1: int, c2: int, N: int, p: nat, N0: int)
    requires
        0 <= c2 <= c1 <= c0,
        c0 + c1 + c2 == N,
        21 <= N,
        sq(N) * pow3(p) <= sq(N0),
    ensures
        sq(c0) * pow3(p) <= sq(N0),
        sq(c1) * pow3(p + 1) <= sq(N0),
        sq(c2) * pow3(p + 2) <= sq(N0),
        441 * pow3(p) <= sq(N0),
{
    let q = pow3(p);
    lemma_pow3_mono(0, p);
    assert(pow3(p + 1) == 3 * q);
    assert(pow3(p + 2) == 9 * q);
    assert(sq(c0) <= sq(N)) by (nonlinear_arith)
        requires
            0 <= c0 <= N,
    ;
    assert(sq(c0) * q <= sq(N) * q) by (nonlinear_arith)
        requires
            sq(c0) <= sq(N),
            q >= 1,
    ;
    assert(4 * sq(c1) <= sq(N)) by (nonlinear_arith)
        requires
            0 <= 2 * c1 <= N,
    ;
    assert(sq(c1) * (3 * q) <= sq(N) * q) by (nonlinear_arith)
        requires
            4 * sq(c1) <= sq(N),
            q >= 1,
            sq(c1) >= 0,
    ;
    assert(9 * sq(c2) <= sq(N)) by (nonlinear_arith)
        requires
            0 <= 3 * c2 <= N,
    ;
    assert(sq(c2) * (9 * q) <= sq(N) * q) by (nonlinear_arith)
        requires
            9 * sq(c2) <= sq(N),
            q >= 1,
    ;
    assert(441 <= sq(N)) by (nonlinear_arith)
        requires
            21 <= N,
    ;
    assert(441 * q <= sq(N) * q) by (nonlinear_arith)
        requires
            441 <= sq(N),
            q >= 1,
    ;
}

/// The fixed facts of a mainQSort3 call.
pub open spec fn qctx(pa0: Arr<u32>, ptr: *mut u32, loSt: int, hiSt: int, nblock: int) -> bool {
    &&& 0 <= loSt <= hiSt < nblock
    &&& range_ok(pa0, loSt, hiSt, nblock)
    &&& pa0.base == ptr
    &&& pa0.n >= nblock
}

/* C, blocksort.c:594
#define mmin(a,b) ((a) < (b)) ? (a) : (b)
*/
// Inline as a conditional expression at its two uses.

/* C, blocksort.c:596-618
#define mpush(lz,hz,dz) { stackLo[sp] = lz; \
                          stackHi[sp] = hz; \
                          stackD [sp] = dz; \
                          sp++; }

#define mpop(lz,hz,dz) { sp--;             \
                         lz = stackLo[sp]; \
                         hz = stackHi[sp]; \
                         dz = stackD [sp]; }


#define mnextsize(az) (nextHi[az]-nextLo[az])

#define mnextswap(az,bz)                                        \
   { Int32 tz;                                                  \
     tz = nextLo[az]; nextLo[az] = nextLo[bz]; nextLo[bz] = tz; \
     tz = nextHi[az]; nextHi[az] = nextHi[bz]; nextHi[bz] = tz; \
     tz = nextD [az]; nextD [az] = nextD [bz]; nextD [bz] = tz; }


#define MAIN_QSORT_SMALL_THRESH 20
#define MAIN_QSORT_DEPTH_THRESH (BZ_N_RADIX + BZ_N_QSORT)
#define MAIN_QSORT_STACK_SIZE 100
*/
// mpush, mpop and mnextswap are written out at their uses; the arrays are
// MaybeUninit (C locals), read with assume_init.
pub const MAIN_QSORT_SMALL_THRESH: i32 = 20;

pub const MAIN_QSORT_DEPTH_THRESH: i32 = BZ_N_RADIX + BZ_N_QSORT;

pub const MAIN_QSORT_STACK_SIZE: i32 = 100;

/// One of the three next parts: a range inside [lo, hi] (maybe empty).
pub open spec fn next_ok(nLo: [MaybeUninit<i32>; 3], nHi: [MaybeUninit<i32>; 3], nD: [MaybeUninit<i32>; 3], k: int, lo: int, hi: int, d: int) -> bool {
    &&& ini(nLo[k])
    &&& ini(nHi[k])
    &&& ini(nD[k])
    &&& lo <= val(nLo[k])
    &&& val(nLo[k]) <= val(nHi[k]) + 1
    &&& val(nHi[k]) <= hi
    &&& d <= val(nD[k]) <= d + 1
}

pub open spec fn next_cnt(nLo: [MaybeUninit<i32>; 3], nHi: [MaybeUninit<i32>; 3], k: int) -> int {
    val(nHi[k]) - val(nLo[k]) + 1
}

/// Termination potential for a single mainQSort3 stack entry:
/// 4 * max(0, hi - lo + 1) * (16 - d) + 1.
pub open spec fn entry_pot(lo: i32, hi: i32, d: i32) -> int {
    let n: int = if hi >= lo { hi as int - lo as int + 1 } else { 0 };
    4 * n * (16 - d as int) + 1
}

pub open spec fn stack_pot(
    stLo: [MaybeUninit<i32>; 100],
    stHi: [MaybeUninit<i32>; 100],
    stD: [MaybeUninit<i32>; 100],
    sp: int,
) -> int
    decreases (if sp > 0 { sp } else { 0 }),
{
    if sp <= 0 {
        0
    } else {
        stack_pot(stLo, stHi, stD, sp - 1)
            + entry_pot(val(stLo[sp - 1]), val(stHi[sp - 1]), val(stD[sp - 1]))
    }
}

pub proof fn lemma_stack_pot_eq(
    lo1: [MaybeUninit<i32>; 100],
    hi1: [MaybeUninit<i32>; 100],
    d1: [MaybeUninit<i32>; 100],
    lo2: [MaybeUninit<i32>; 100],
    hi2: [MaybeUninit<i32>; 100],
    d2: [MaybeUninit<i32>; 100],
    sp: int,
)
    requires
        0 <= sp <= 100,
        forall|k: int| 0 <= k < sp ==> lo1[k] == lo2[k] && hi1[k] == hi2[k] && d1[k] == d2[k],
    ensures
        stack_pot(lo1, hi1, d1, sp) == stack_pot(lo2, hi2, d2, sp),
    decreases sp,
{
    if sp > 0 {
        lemma_stack_pot_eq(lo1, hi1, d1, lo2, hi2, d2, sp - 1);
    }
}

pub proof fn lemma_stack_pot_nonneg(
    stLo: [MaybeUninit<i32>; 100],
    stHi: [MaybeUninit<i32>; 100],
    stD: [MaybeUninit<i32>; 100],
    sp: int,
)
    requires
        0 <= sp <= 100,
        forall|k: int| #![trigger stD[k]] 0 <= k < sp ==> 0 <= val(stD[k]) <= 15,
    ensures
        stack_pot(stLo, stHi, stD, sp) >= 0,
    decreases sp,
{
    if sp > 0 {
        lemma_stack_pot_nonneg(stLo, stHi, stD, sp - 1);
        assert(0 <= val(stD[sp - 1]) <= 15);
        assert(entry_pot(val(stLo[sp - 1]), val(stHi[sp - 1]), val(stD[sp - 1])) >= 1);
    }
}

/* C, blocksort.c:620-639
static
void mainQSort3 ( UInt32* ptr,
                  UChar*  block,
                  UInt16* quadrant,
                  Int32   nblock,
                  Int32   loSt,
                  Int32   hiSt,
                  Int32   dSt,
                  Int32*  budget )
{
   Int32 unLo, unHi, ltLo, gtHi, n, m, med;
   Int32 sp, lo, hi, d;

   Int32 stackLo[MAIN_QSORT_STACK_SIZE];
   Int32 stackHi[MAIN_QSORT_STACK_SIZE];
   Int32 stackD [MAIN_QSORT_STACK_SIZE];

   Int32 nextLo[3];
   Int32 nextHi[3];
   Int32 nextD [3];
*/
#[verifier::rlimit(150)]
pub fn mainQSort3(
    ptr: *mut u32,
    block: *mut u8,
    quadrant: *mut u16,
    nblock: i32,
    loSt: i32,
    hiSt: i32,
    dSt: i32,
    budget: &mut i32,
    Tracked(pa): Tracked<&mut Arr<u32>>,
    Tracked(ba): Tracked<&Arr<u8>>,
    Tracked(qa): Tracked<&Arr<u16>>,
) -> (sigma: Ghost<Map<int, int>>)
    requires
        ctx(*ba, block, *qa, quadrant, *old(pa), ptr, nblock as int),
        qctx(*old(pa), ptr, loSt as int, hiSt as int, nblock as int),
        0 <= dSt <= 14,
        *old(budget) >= 0,
    ensures
        perm_of(*old(pa), *final(pa), loSt as int, hiSt as int, sigma@),
{
    let mut unLo: i32;
    let mut unHi: i32;
    let mut ltLo: i32;
    let mut gtHi: i32;
    let mut n: i32;
    let mut m: i32;
    let mut med: i32;
    let mut sp: i32;
    let mut lo: i32;
    let mut hi: i32;
    let mut d: i32;
    let mut stackLo: [MaybeUninit<i32>; 100] = [MaybeUninit::uninit(); 100];
    let mut stackHi: [MaybeUninit<i32>; 100] = [MaybeUninit::uninit(); 100];
    let mut stackD: [MaybeUninit<i32>; 100] = [MaybeUninit::uninit(); 100];
    let mut nextLo: [MaybeUninit<i32>; 3] = [MaybeUninit::uninit(); 3];
    let mut nextHi: [MaybeUninit<i32>; 3] = [MaybeUninit::uninit(); 3];
    let mut nextD: [MaybeUninit<i32>; 3] = [MaybeUninit::uninit(); 3];
    let ghost pa0 = *pa;
    let ghost mut sg: Map<int, int> = id_map(loSt as int, hiSt as int);
    let ghost N0 = hiSt - loSt + 1;
    assert(perm_of(pa0, *pa, loSt as int, hiSt as int, sg));

    /* C, blocksort.c:641-642
   sp = 0;
   mpush ( loSt, hiSt, dSt );
    */
    sp = 0;
    stackLo[sp as usize] = MaybeUninit::new(loSt);
    stackHi[sp as usize] = MaybeUninit::new(hiSt);
    stackD[sp as usize] = MaybeUninit::new(dSt);
    sp = sp + 1;
    assert(sq(N0) * pow3(0) <= sq(N0));

    /* C, blocksort.c:644
   while (sp > 0) {
    */
    while sp > 0
        invariant
            ctx(*ba, block, *qa, quadrant, *pa, ptr, nblock as int),
            qctx(pa0, ptr, loSt as int, hiSt as int, nblock as int),
            pa0 == *old(pa),
            N0 == hiSt - loSt + 1,
            perm_of(pa0, *pa, loSt as int, hiSt as int, sg),
            st_ok(stackLo, stackHi, stackD, sp as int, loSt as int, hiSt as int),
            *budget >= 0,
        decreases stack_pot(stackLo, stackHi, stackD, sp as int),
    {
        let ghost pot_before = stack_pot(stackLo, stackHi, stackD, sp as int);
        proof {
            lemma_perm_range_ok(pa0, *pa, loSt as int, hiSt as int, sg, nblock as int);
            lemma_sp_small(sp as int, N0);
            lemma_stack_pot_nonneg(stackLo, stackHi, stackD, sp as int);
        }
        /* C, blocksort.c:646
      AssertH ( sp < MAIN_QSORT_STACK_SIZE - 2, 1001 );
        */
        if !(sp < MAIN_QSORT_STACK_SIZE - 2) {
            BZ2_bz__AssertH__fail(1001);
        }
        /* C, blocksort.c:648
      mpop ( lo, hi, d );
        */
        sp = sp - 1;
        assert(stackLo[sp as int] == stackLo[sp as int]);
        lo = unsafe { stackLo[sp as usize].assume_init() };
        hi = unsafe { stackHi[sp as usize].assume_init() };
        d = unsafe { stackD[sp as usize].assume_init() };
        assert(pot_before == stack_pot(stackLo, stackHi, stackD, sp as int) + entry_pot(lo, hi, d));
        assert(entry_pot(lo, hi, d) >= 1);
        let ghost N = hi - lo + 1;
        /* C, blocksort.c:649-654
      if (hi - lo < MAIN_QSORT_SMALL_THRESH ||
          d > MAIN_QSORT_DEPTH_THRESH) {
         mainSimpleSort ( ptr, block, quadrant, nblock, lo, hi, d, budget );
         if (*budget < 0) return;
         continue;
      }
        */
        if hi - lo < MAIN_QSORT_SMALL_THRESH || d > MAIN_QSORT_DEPTH_THRESH {
            let ghost p = *pa;
            let sg2 = mainSimpleSort(
                ptr,
                block,
                quadrant,
                nblock,
                lo,
                hi,
                d,
                budget,
                Tracked(&mut *pa),
                Tracked(ba),
                Tracked(qa),
            );
            proof {
                lemma_compose(pa0, p, *pa, sg, sg2@, loSt as int, hiSt as int, lo as int, hi as int);
                sg = compose(sg, sg2@, loSt as int, hiSt as int, lo as int, hi as int);
            }
            if *budget < 0 {
                return Ghost(sg);
            }
            proof {
                lemma_stack_pot_nonneg(stackLo, stackHi, stackD, sp as int);
            }
            continue;
        }
        /* C, blocksort.c:656-659
      med = (Int32)
            mmed3 ( block[ptr[ lo         ]+d],
                    block[ptr[ hi         ]+d],
                    block[ptr[ (lo+hi)>>1 ]+d] );
        */
        let p_lo: u32 = rd(ptr, lo as usize, Tracked(&*pa));
        let b_lo: u8 = rd(block, (p_lo + d as u32) as usize, Tracked(ba));
        let p_hi: u32 = rd(ptr, hi as usize, Tracked(&*pa));
        let b_hi: u8 = rd(block, (p_hi + d as u32) as usize, Tracked(ba));
        let lohi: i32 = lo + hi;
        assert(lohi >> 1 == lohi / 2) by (bit_vector)
            requires
                0 <= lohi,
        ;
        let p_mid: u32 = rd(ptr, (lohi >> 1) as usize, Tracked(&*pa));
        let b_mid: u8 = rd(block, (p_mid + d as u32) as usize, Tracked(ba));
        med = mmed3(b_lo, b_hi, b_mid) as i32;

        /* C, blocksort.c:661-662
      unLo = ltLo = lo;
      unHi = gtHi = hi;
        */
        ltLo = lo;
        unLo = ltLo;
        gtHi = hi;
        unHi = gtHi;

        /* C, blocksort.c:664
      while (True) {
        */
        assert(bkey(*ba, *pa, lo as int, d as int) == med || bkey(*ba, *pa, hi as int, d as int) == med || bkey(*ba, *pa, (lohi >> 1) as int, d as int) == med);
        loop
            invariant
                ctx(*ba, block, *qa, quadrant, *pa, ptr, nblock as int),
                qctx(pa0, ptr, loSt as int, hiSt as int, nblock as int),
                pa0 == *old(pa),
                perm_of(pa0, *pa, loSt as int, hiSt as int, sg),
                loSt <= lo,
                hi <= hiSt,
                0 <= d <= 14,
                0 <= med <= 255,
                lo <= ltLo <= unLo,
                unLo <= unHi + 1,
                unHi <= gtHi <= hi,
                ltLo > lo || gtHi < hi || exists|k: int| unLo <= k <= unHi && bkey(*ba, *pa, k, d as int) == med,
            ensures
                unHi == unLo - 1,
                ltLo > lo || gtHi < hi,
            decreases unHi + 1 - unLo,
        {
            proof {
                lemma_perm_range_ok(pa0, *pa, loSt as int, hiSt as int, sg, nblock as int);
            }
            let ghost u0 = unLo;
            let ghost h0 = unHi;
            /* C, blocksort.c:665-674
         while (True) {
            if (unLo > unHi) break;
            n = ((Int32)block[ptr[unLo]+d]) - med;
            if (n == 0) {
               mswap(ptr[unLo], ptr[ltLo]);
               ltLo++; unLo++; continue;
            };
            if (n >  0) break;
            unLo++;
         }
            */
            loop
                invariant
                    ctx(*ba, block, *qa, quadrant, *pa, ptr, nblock as int),
                    qctx(pa0, ptr, loSt as int, hiSt as int, nblock as int),
                    pa0 == *old(pa),
                    perm_of(pa0, *pa, loSt as int, hiSt as int, sg),
                    loSt <= lo,
                    hi <= hiSt,
                    0 <= d <= 14,
                    0 <= med <= 255,
                    lo <= ltLo <= unLo,
                    unLo <= unHi + 1,
                    unHi <= gtHi <= hi,
                    u0 <= unLo,
                    unHi == h0,
                    ltLo > lo || gtHi < hi || exists|k: int| unLo <= k <= unHi && bkey(*ba, *pa, k, d as int) == med,
                ensures
                    unLo <= unHi ==> bkey(*ba, *pa, unLo as int, d as int) > med,
                decreases unHi + 1 - unLo,
            {
                proof {
                    lemma_perm_range_ok(pa0, *pa, loSt as int, hiSt as int, sg, nblock as int);
                }
                if unLo > unHi {
                    break;
                }
                let pu: u32 = rd(ptr, unLo as usize, Tracked(&*pa));
                n = (rd(block, (pu + d as u32) as usize, Tracked(ba)) as i32) - med;
                if n == 0 {
                    let ghost p = *pa;
                    mswap(ptr, unLo, ltLo, Tracked(&mut *pa));
                    proof {
                        lemma_swap(pa0, p, *pa, loSt as int, hiSt as int, sg, unLo as int, ltLo as int);
                        sg = swap_map(sg, unLo as int, ltLo as int);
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
            /* C, blocksort.c:675-684
         while (True) {
            if (unLo > unHi) break;
            n = ((Int32)block[ptr[unHi]+d]) - med;
            if (n == 0) {
               mswap(ptr[unHi], ptr[gtHi]);
               gtHi--; unHi--; continue;
            };
            if (n <  0) break;
            unHi--;
         }
            */
            loop
                invariant
                    ctx(*ba, block, *qa, quadrant, *pa, ptr, nblock as int),
                    qctx(pa0, ptr, loSt as int, hiSt as int, nblock as int),
                    pa0 == *old(pa),
                    perm_of(pa0, *pa, loSt as int, hiSt as int, sg),
                    loSt <= lo,
                    hi <= hiSt,
                    0 <= d <= 14,
                    0 <= med <= 255,
                    lo <= ltLo <= unLo,
                    unLo <= unHi + 1,
                    unHi <= gtHi <= hi,
                    unLo <= unHi ==> bkey(*ba, *pa, unLo as int, d as int) > med,
                    u0 <= unLo,
                    unHi <= h0,
                    ltLo > lo || gtHi < hi || exists|k: int| unLo <= k <= unHi && bkey(*ba, *pa, k, d as int) == med,
                ensures
                    unLo <= unHi ==> bkey(*ba, *pa, unHi as int, d as int) < med,
                decreases unHi + 1 - unLo,
            {
                proof {
                    lemma_perm_range_ok(pa0, *pa, loSt as int, hiSt as int, sg, nblock as int);
                }
                if unLo > unHi {
                    break;
                }
                let pu: u32 = rd(ptr, unHi as usize, Tracked(&*pa));
                n = (rd(block, (pu + d as u32) as usize, Tracked(ba)) as i32) - med;
                if n == 0 {
                    let ghost p = *pa;
                    mswap(ptr, unHi, gtHi, Tracked(&mut *pa));
                    proof {
                        lemma_swap(pa0, p, *pa, loSt as int, hiSt as int, sg, unHi as int, gtHi as int);
                        sg = swap_map(sg, unHi as int, gtHi as int);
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
            /* C, blocksort.c:685-686
         if (unLo > unHi) break;
         mswap(ptr[unLo], ptr[unHi]); unLo++; unHi--;
            */
            if unLo > unHi {
                break;
            }
            assert(unLo < unHi);
            proof {
                lemma_perm_range_ok(pa0, *pa, loSt as int, hiSt as int, sg, nblock as int);
            }
            let ghost p = *pa;
            mswap(ptr, unLo, unHi, Tracked(&mut *pa));
            proof {
                lemma_swap(pa0, p, *pa, loSt as int, hiSt as int, sg, unLo as int, unHi as int);
                sg = swap_map(sg, unLo as int, unHi as int);
                if !(ltLo > lo || gtHi < hi) {
                    let k = choose|k: int| unLo <= k <= unHi && bkey(*ba, p, k, d as int) == med;
                    assert(k != unLo && k != unHi);
                    assert(pa.m[k] == p.m[k]);
                    assert(unLo + 1 <= k <= unHi - 1 && bkey(*ba, *pa, k, d as int) == med);
                }
            }
            unLo = unLo + 1;
            unHi = unHi - 1;
        }

        /* C, blocksort.c:689
      AssertD ( unHi == unLo-1, "mainQSort3(2)" );
        */
        assert(unHi == unLo - 1);

        /* C, blocksort.c:691-694
      if (gtHi < ltLo) {
         mpush(lo, hi, d+1 );
         continue;
      }
        */
        if gtHi < ltLo {
            let ghost old_lo = stackLo;
            let ghost old_hi = stackHi;
            let ghost old_d = stackD;
            let ghost sp_base = sp as int;
            stackLo[sp as usize] = MaybeUninit::new(lo);
            stackHi[sp as usize] = MaybeUninit::new(hi);
            stackD[sp as usize] = MaybeUninit::new(d + 1);
            sp = sp + 1;
            proof {
                lemma_stack_pot_eq(old_lo, old_hi, old_d, stackLo, stackHi, stackD, sp_base);
                lemma_stack_pot_nonneg(stackLo, stackHi, stackD, sp as int);
                assert(stack_pot(stackLo, stackHi, stackD, sp as int)
                    == stack_pot(old_lo, old_hi, old_d, sp_base) + entry_pot(lo, hi, (d + 1) as i32));
                assert(entry_pot(lo, hi, (d + 1) as i32) < entry_pot(lo, hi, d)) by (nonlinear_arith)
                    requires
                        hi - lo >= 20,
                        0 <= d <= 14,
                ;
                assert(stack_pot(stackLo, stackHi, stackD, sp as int) < pot_before);
            }
            continue;
        }

        /* C, blocksort.c:696-697
      n = mmin(ltLo-lo, unLo-ltLo); mvswap(lo, unLo-n, n);
      m = mmin(hi-gtHi, gtHi-unHi); mvswap(unLo, hi-m+1, m);
        */
        proof {
            lemma_perm_range_ok(pa0, *pa, loSt as int, hiSt as int, sg, nblock as int);
        }
        n = if (ltLo - lo) < (unLo - ltLo) {
            ltLo - lo
        } else {
            unLo - ltLo
        };
        let sg3 = mvswap(
            ptr,
            lo,
            unLo - n,
            n,
            Tracked(&mut *pa),
            Ghost(pa0),
            Ghost(loSt as int),
            Ghost(hiSt as int),
            Ghost(nblock as int),
            Ghost(sg),
        );
        proof {
            sg = sg3@;
        }
        m = if (hi - gtHi) < (gtHi - unHi) {
            hi - gtHi
        } else {
            gtHi - unHi
        };
        let sg4 = mvswap(
            ptr,
            unLo,
            hi - m + 1,
            m,
            Tracked(&mut *pa),
            Ghost(pa0),
            Ghost(loSt as int),
            Ghost(hiSt as int),
            Ghost(nblock as int),
            Ghost(sg),
        );
        proof {
            sg = sg4@;
        }

        /* C, blocksort.c:699-704
      n = lo + unLo - ltLo - 1;
      m = hi - (gtHi - unHi) + 1;

      nextLo[0] = lo;  nextHi[0] = n;   nextD[0] = d;
      nextLo[1] = m;   nextHi[1] = hi;  nextD[1] = d;
      nextLo[2] = n+1; nextHi[2] = m-1; nextD[2] = d+1;
        */
        n = lo + unLo - ltLo - 1;
        m = hi - (gtHi - unHi) + 1;
        nextLo[0] = MaybeUninit::new(lo);
        nextHi[0] = MaybeUninit::new(n);
        nextD[0] = MaybeUninit::new(d);
        nextLo[1] = MaybeUninit::new(m);
        nextHi[1] = MaybeUninit::new(hi);
        nextD[1] = MaybeUninit::new(d);
        nextLo[2] = MaybeUninit::new(n + 1);
        nextHi[2] = MaybeUninit::new(m - 1);
        nextD[2] = MaybeUninit::new(d + 1);
        assert(next_ok(nextLo, nextHi, nextD, 0, lo as int, hi as int, d as int));
        assert(next_ok(nextLo, nextHi, nextD, 1, lo as int, hi as int, d as int));
        assert(next_ok(nextLo, nextHi, nextD, 2, lo as int, hi as int, d as int));
        assert(next_cnt(nextLo, nextHi, 0) + next_cnt(nextLo, nextHi, 1) + next_cnt(nextLo, nextHi, 2)
            == N);
        assert(next_cnt(nextLo, nextHi, 2) >= 1);
        let ghost sum_pot_next = entry_pot(val(nextLo[0]), val(nextHi[0]), val(nextD[0]))
            + entry_pot(val(nextLo[1]), val(nextHi[1]), val(nextD[1]))
            + entry_pot(val(nextLo[2]), val(nextHi[2]), val(nextD[2]));
        assert(sum_pot_next < entry_pot(lo, hi, d)) by (nonlinear_arith)
            requires
                sum_pot_next == entry_pot(val(nextLo[0]), val(nextHi[0]), val(nextD[0]))
                    + entry_pot(val(nextLo[1]), val(nextHi[1]), val(nextD[1]))
                    + entry_pot(val(nextLo[2]), val(nextHi[2]), val(nextD[2])),
                val(nextD[0]) == d,
                val(nextD[1]) == d,
                val(nextD[2]) == d + 1,
                next_cnt(nextLo, nextHi, 0) >= 0,
                next_cnt(nextLo, nextHi, 1) >= 0,
                next_cnt(nextLo, nextHi, 2) >= 1,
                next_cnt(nextLo, nextHi, 0) + next_cnt(nextLo, nextHi, 1) + next_cnt(nextLo, nextHi, 2) == N,
                N == hi - lo + 1,
                N >= 21,
                0 <= d <= 14,
        ;

        /* C, blocksort.c:706-708
      if (mnextsize(0) < mnextsize(1)) mnextswap(0,1);
      if (mnextsize(1) < mnextsize(2)) mnextswap(1,2);
      if (mnextsize(0) < mnextsize(1)) mnextswap(0,1);
        */
        if unsafe { nextHi[0].assume_init() } - unsafe { nextLo[0].assume_init() } < unsafe {
            nextHi[1].assume_init()
        } - unsafe { nextLo[1].assume_init() } {
            let mut tz: i32;
            tz = unsafe { nextLo[0].assume_init() };
            nextLo[0] = nextLo[1];
            nextLo[1] = MaybeUninit::new(tz);
            tz = unsafe { nextHi[0].assume_init() };
            nextHi[0] = nextHi[1];
            nextHi[1] = MaybeUninit::new(tz);
            tz = unsafe { nextD[0].assume_init() };
            nextD[0] = nextD[1];
            nextD[1] = MaybeUninit::new(tz);
        }
        if unsafe { nextHi[1].assume_init() } - unsafe { nextLo[1].assume_init() } < unsafe {
            nextHi[2].assume_init()
        } - unsafe { nextLo[2].assume_init() } {
            let mut tz: i32;
            tz = unsafe { nextLo[1].assume_init() };
            nextLo[1] = nextLo[2];
            nextLo[2] = MaybeUninit::new(tz);
            tz = unsafe { nextHi[1].assume_init() };
            nextHi[1] = nextHi[2];
            nextHi[2] = MaybeUninit::new(tz);
            tz = unsafe { nextD[1].assume_init() };
            nextD[1] = nextD[2];
            nextD[2] = MaybeUninit::new(tz);
        }
        if unsafe { nextHi[0].assume_init() } - unsafe { nextLo[0].assume_init() } < unsafe {
            nextHi[1].assume_init()
        } - unsafe { nextLo[1].assume_init() } {
            let mut tz: i32;
            tz = unsafe { nextLo[0].assume_init() };
            nextLo[0] = nextLo[1];
            nextLo[1] = MaybeUninit::new(tz);
            tz = unsafe { nextHi[0].assume_init() };
            nextHi[0] = nextHi[1];
            nextHi[1] = MaybeUninit::new(tz);
            tz = unsafe { nextD[0].assume_init() };
            nextD[0] = nextD[1];
            nextD[1] = MaybeUninit::new(tz);
        }

        /* C, blocksort.c:710-711
      AssertD (mnextsize(0) >= mnextsize(1), "mainQSort3(8)" );
      AssertD (mnextsize(1) >= mnextsize(2), "mainQSort3(9)" );
        */
        assert(val(nextHi[0]) - val(nextLo[0]) >= val(nextHi[1]) - val(nextLo[1]));
        assert(val(nextHi[1]) - val(nextLo[1]) >= val(nextHi[2]) - val(nextLo[2]));
        assert(next_ok(nextLo, nextHi, nextD, 0, lo as int, hi as int, d as int));
        assert(next_ok(nextLo, nextHi, nextD, 1, lo as int, hi as int, d as int));
        assert(next_ok(nextLo, nextHi, nextD, 2, lo as int, hi as int, d as int));
        proof {
            lemma_push3(
                next_cnt(nextLo, nextHi, 0),
                next_cnt(nextLo, nextHi, 1),
                next_cnt(nextLo, nextHi, 2),
                N,
                sp as nat,
                N0,
            );
        }

        /* C, blocksort.c:713-715
      mpush (nextLo[0], nextHi[0], nextD[0]);
      mpush (nextLo[1], nextHi[1], nextD[1]);
      mpush (nextLo[2], nextHi[2], nextD[2]);
        */
        let ghost old_lo = stackLo;
        let ghost old_hi = stackHi;
        let ghost old_d = stackD;
        let ghost sp_base = sp as int;
        stackLo[sp as usize] = MaybeUninit::new(unsafe { nextLo[0].assume_init() });
        stackHi[sp as usize] = MaybeUninit::new(unsafe { nextHi[0].assume_init() });
        stackD[sp as usize] = MaybeUninit::new(unsafe { nextD[0].assume_init() });
        sp = sp + 1;
        stackLo[sp as usize] = MaybeUninit::new(unsafe { nextLo[1].assume_init() });
        stackHi[sp as usize] = MaybeUninit::new(unsafe { nextHi[1].assume_init() });
        stackD[sp as usize] = MaybeUninit::new(unsafe { nextD[1].assume_init() });
        sp = sp + 1;
        stackLo[sp as usize] = MaybeUninit::new(unsafe { nextLo[2].assume_init() });
        stackHi[sp as usize] = MaybeUninit::new(unsafe { nextHi[2].assume_init() });
        stackD[sp as usize] = MaybeUninit::new(unsafe { nextD[2].assume_init() });
        sp = sp + 1;
        proof {
            lemma_stack_pot_eq(old_lo, old_hi, old_d, stackLo, stackHi, stackD, sp_base);
            assert(stack_pot(stackLo, stackHi, stackD, sp_base + 1)
                == stack_pot(old_lo, old_hi, old_d, sp_base)
                    + entry_pot(val(nextLo[0]), val(nextHi[0]), val(nextD[0])));
            assert(stack_pot(stackLo, stackHi, stackD, sp_base + 2)
                == stack_pot(stackLo, stackHi, stackD, sp_base + 1)
                    + entry_pot(val(nextLo[1]), val(nextHi[1]), val(nextD[1])));
            assert(stack_pot(stackLo, stackHi, stackD, sp_base + 3)
                == stack_pot(stackLo, stackHi, stackD, sp_base + 2)
                    + entry_pot(val(nextLo[2]), val(nextHi[2]), val(nextD[2])));
            assert(entry_pot(val(nextLo[0]), val(nextHi[0]), val(nextD[0]))
                + entry_pot(val(nextLo[1]), val(nextHi[1]), val(nextD[1]))
                + entry_pot(val(nextLo[2]), val(nextHi[2]), val(nextD[2])) == sum_pot_next);
            assert(stack_pot(stackLo, stackHi, stackD, sp as int) < pot_before);
            lemma_stack_pot_nonneg(stackLo, stackHi, stackD, sp as int);
        }
    }
    Ghost(sg)
}

} // verus!
