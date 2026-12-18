// Pure proof lemmas for Knuth's Shellsort in mainSimpleSort:
// 1. h-sorting preserves g-sortedness (Knuth Vol. 3, Theorem K).
// 2. For Knuth increments (g = 3h+1, g2 = 3g+1), the Frobenius coin bound
//    limits each h-insertion to at most step_bound(h) + 1 comparisons,
//    preventing signed 32-bit overflow of *budget for all block sizes <= 899986.
use crate::arr::*;
use crate::gtu::*;
use crate::spec::*;
use vstd::prelude::*;

verus! {

broadcast use {
    vstd::set_lib::range_set_properties,
};

pub open spec fn gt_at(ba: Arr<u8>, qa: Arr<u16>, nblock: int, d: int, u: int, v: int) -> bool {
    gtu_gt(ba, qa, nblock, u + d, v + d)
}

#[verifier::opaque]
pub open spec fn k_sorted(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    d: int,
    pa: Arr<u32>,
    lo: int,
    hi: int,
    k: int,
) -> bool {
    forall|idx: int|
        #![trigger pa.m[idx]]
        lo + k <= idx <= hi ==> !gt_at(ba, qa, nblock, d, pa.val(idx - k) as int, pa.val(idx) as int)
}

#[verifier::opaque]
pub open spec fn h_sorted_upto(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    d: int,
    pa: Arr<u32>,
    lo: int,
    lim: int,
    h: int,
) -> bool {
    forall|idx: int|
        #![trigger pa.m[idx]]
        lo + h <= idx < lim ==> !gt_at(ba, qa, nblock, d, pa.val(idx - h) as int, pa.val(idx) as int)
}

pub proof fn lemma_k_sorted_at(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    d: int,
    pa: Arr<u32>,
    lo: int,
    hi: int,
    k: int,
    idx: int,
)
    requires
        k_sorted(ba, qa, nblock, d, pa, lo, hi, k),
        lo + k <= idx <= hi,
    ensures
        !gt_at(ba, qa, nblock, d, pa.val(idx - k) as int, pa.val(idx) as int),
{
    reveal(k_sorted);
    assert(pa.m[idx] == pa.m[idx]);
}

pub proof fn lemma_h_sorted_at(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    d: int,
    pa: Arr<u32>,
    lo: int,
    lim: int,
    h: int,
    idx: int,
)
    requires
        h_sorted_upto(ba, qa, nblock, d, pa, lo, lim, h),
        lo + h <= idx < lim,
    ensures
        !gt_at(ba, qa, nblock, d, pa.val(idx - h) as int, pa.val(idx) as int),
{
    reveal(h_sorted_upto);
    assert(pa.m[idx] == pa.m[idx]);
}

pub proof fn lemma_k_sorted_vacuous(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    d: int,
    pa: Arr<u32>,
    lo: int,
    hi: int,
    k: int,
)
    requires
        lo + k > hi,
    ensures
        k_sorted(ba, qa, nblock, d, pa, lo, hi, k),
{
    reveal(k_sorted);
}

pub proof fn lemma_h_sorted_to_k_sorted(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    d: int,
    pa: Arr<u32>,
    lo: int,
    hi: int,
    h: int,
)
    requires
        h_sorted_upto(ba, qa, nblock, d, pa, lo, hi + 1, h),
    ensures
        k_sorted(ba, qa, nblock, d, pa, lo, hi, h),
{
    reveal(h_sorted_upto);
    reveal(k_sorted);
}

pub open spec fn h_perm(sg: Map<int, int>, lo: int, hi: int, lim: int, h: int) -> bool {
    &&& forall|t: int| #![trigger sg[t]] lo <= t <= hi ==> (sg[t] - t) % h == 0
    &&& forall|t: int| #![trigger sg[t]] lim <= t <= hi ==> sg[t] == t
}

/// Upper bound on the number of shifts in one insertion of pass h
/// (so at most step_bound(h) + 1 calls to mainGtU per insertion).
pub open spec fn step_bound(h: int) -> int {
    if h == 1 {
        35
    } else if h == 4 {
        117
    } else if h == 13 {
        360
    } else if h == 40 {
        1089
    } else if h == 121 {
        3276
    } else if h == 364 {
        2472
    } else if h == 1093 {
        823
    } else if h == 3280 {
        274
    } else if h == 9841 {
        91
    } else if h == 29524 {
        30
    } else if h == 88573 {
        10
    } else if h == 265720 {
        3
    } else {
        1
    }
}

pub open spec fn is_knuth_inc(h: int) -> bool {
    h == 1 || h == 4 || h == 13 || h == 40 || h == 121 || h == 364 || h == 1093 || h == 3280
        || h == 9841 || h == 29524 || h == 88573 || h == 265720 || h == 797161
}

/// Cardinality comparison via an injection f: a -> b on finite sets.
pub proof fn lemma_inj_card(a: Set<int>, b: Set<int>, f: spec_fn(int) -> int)
    requires
        forall|x: int| a.contains(x) ==> b.contains(f(x)),
        forall|x: int, y: int| a.contains(x) && a.contains(y) && x != y ==> f(x) != f(y),
    ensures
        a.len() <= b.len(),
    decreases a.len(),
{
    if a.len() > 0 {
        let x = a.choose();
        let a1 = a.remove(x);
        let b1 = b.remove(f(x));
        lemma_inj_card(a1, b1, f);
    }
}

/// Cardinality of a finite arithmetic progression {start + k * h : 0 <= k < cnt}.
pub open spec fn ap_set(start: int, h: int, cnt: nat) -> Set<int> {
    Set::range(0, cnt as int).map(|k: int| start + k * h)
}

pub proof fn lemma_ap_set_card(start: int, h: int, cnt: nat)
    requires
        h > 0,
    ensures
        ap_set(start, h, cnt).len() == cnt,
    decreases cnt,
{
    if cnt == 0 {
        assert(ap_set(start, h, 0) =~= Set::empty());
    } else {
        let prev = ap_set(start, h, (cnt - 1) as nat);
        let last = start + (cnt - 1) * h;
        lemma_ap_set_card(start, h, (cnt - 1) as nat);
        assert(!prev.contains(last)) by {
            if prev.contains(last) {
                let k = choose|k: int| #[trigger] Set::range(0, (cnt - 1) as int).contains(k) && last == start + k * h;
                assert(k * h < (cnt - 1) * h) by (nonlinear_arith)
                    requires
                        k < cnt - 1,
                        h > 0,
                ;
            }
        }
        assert(ap_set(start, h, cnt) =~= prev.insert(last)) by {
            assert forall|u: int| ap_set(start, h, cnt).contains(u) <==> prev.insert(last).contains(u) by {
                if ap_set(start, h, cnt).contains(u) {
                    let k = choose|k: int| #[trigger] Set::range(0, cnt as int).contains(k) && u == start + k * h;
                    if k < cnt - 1 {
                        assert(Set::range(0, (cnt - 1) as int).contains(k));
                        assert(prev.contains(u));
                    } else {
                        assert(u == last);
                    }
                }
                if prev.insert(last).contains(u) {
                    if u == last {
                        assert(Set::range(0, cnt as int).contains((cnt - 1) as int) && u == start + (cnt - 1) * h);
                    } else {
                        let k = choose|k: int| #[trigger] Set::range(0, (cnt - 1) as int).contains(k) && u == start + k * h;
                        assert(Set::range(0, cnt as int).contains(k) && u == start + k * h);
                    }
                }
            }
        }
    }
}

pub proof fn lemma_mod_zero_add(a: int, b: int, h: int)
    requires
        h > 0,
        a % h == 0,
        b % h == 0,
    ensures
        (a + b) % h == 0,
{
    let qa = a / h;
    let qb = b / h;
    assert(a == qa * h && b == qb * h) by (nonlinear_arith)
        requires
            h > 0,
            a % h == 0,
            b % h == 0,
            qa == a / h,
            qb == b / h,
    ;
    assert(a + b == (qa + qb) * h) by (nonlinear_arith)
        requires
            a == qa * h,
            b == qb * h,
    ;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(qa + qb, h);
}

pub proof fn lemma_mod_zero_neg(a: int, h: int)
    requires
        h > 0,
        a % h == 0,
    ensures
        (-a) % h == 0,
{
    let qa = a / h;
    assert(a == qa * h) by (nonlinear_arith)
        requires
            h > 0,
            a % h == 0,
            qa == a / h,
    ;
    assert(-a == (-qa) * h) by (nonlinear_arith)
        requires
            a == qa * h,
    ;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(-qa, h);
}

/// Transitivity along an h-column in an h-sorted prefix.
pub proof fn lemma_h_sorted_trans(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    d: int,
    pa: Arr<u32>,
    lo: int,
    lim: int,
    h: int,
    a: int,
    b: int,
)
    requires
        h > 0,
        h_sorted_upto(ba, qa, nblock, d, pa, lo, lim, h),
        lo <= a <= b < lim,
        (b - a) % h == 0,
    ensures
        !gt_at(ba, qa, nblock, d, pa.val(a) as int, pa.val(b) as int),
    decreases b - a,
{
    if a == b {
        lemma_gtu_irrefl(ba, qa, nblock, pa.val(a) as int + d);
    } else {
        assert(a + h <= b) by (nonlinear_arith)
            requires
                a < b,
                (b - a) % h == 0,
                h > 0,
        ;
        vstd::arithmetic::div_mod::lemma_mod_multiples_basic(-1, h);
        assert((-1) * h == -h);
        lemma_mod_zero_add(b - a, -h, h);
        assert(b - h - a == (b - a) + (-h));
        lemma_h_sorted_trans(ba, qa, nblock, d, pa, lo, lim, h, a, b - h);
        lemma_h_sorted_at(ba, qa, nblock, d, pa, lo, lim, h, b);
        lemma_gtu_le_trans(
            ba,
            qa,
            nblock,
            pa.val(a) as int + d,
            pa.val(b - h) as int + d,
            pa.val(b) as int + d,
        );
    }
}

/// Frobenius coin lemma for g2 = 3 * g + 1:
/// Every integer n > g * g2 - g - g2 is a non-negative integer combination of g and g2.
pub proof fn lemma_frobenius(g: int, g2: int, n: int) -> (ab: (int, int))
    requires
        g >= 1,
        g2 == 3 * g + 1,
        n > g * g2 - g - g2,
    ensures
        ab.0 >= 0,
        ab.1 >= 0,
        ab.0 * g + ab.1 * g2 == n,
{
    let b = n % g;
    let rem = n - b * g2;
    assert(0 <= b < g) by (nonlinear_arith)
        requires
            g >= 1,
            b == n % g,
    ;
    assert(b * g2 == 3 * b * g + b) by (nonlinear_arith)
        requires
            g2 == 3 * g + 1,
    ;
    assert(rem == (n - b) - 3 * b * g);
    let q = n / g;
    assert(n == q * g + b) by (nonlinear_arith)
        requires
            g >= 1,
            q == n / g,
            b == n % g,
    ;
    assert(rem == (q - 3 * b) * g) by (nonlinear_arith)
        requires
            n == q * g + b,
            rem == (n - b) - 3 * b * g,
    ;
    let a = q - 3 * b;
    assert(b * g2 <= (g - 1) * g2) by (nonlinear_arith)
        requires
            0 <= b <= g - 1,
            g2 >= 1,
    ;
    assert(rem > -g) by (nonlinear_arith)
        requires
            n > g * g2 - g - g2,
            b * g2 <= (g - 1) * g2,
            rem == n - b * g2,
    ;
    assert(a >= 0) by (nonlinear_arith)
        requires
            rem == a * g,
            rem > -g,
            g >= 1,
    ;
    assert(a * g + b * g2 == n) by (nonlinear_arith)
        requires
            rem == a * g,
            rem == n - b * g2,
    ;
    (a, b)
}

/// Transitivity along a * g + b * g2 in a g- and g2-sorted array.
pub proof fn lemma_g_g2_le(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    d: int,
    pa: Arr<u32>,
    lo: int,
    hi: int,
    g: int,
    g2: int,
    u: int,
    v: int,
    a: int,
    b: int,
)
    requires
        g > 0,
        g2 > 0,
        k_sorted(ba, qa, nblock, d, pa, lo, hi, g),
        k_sorted(ba, qa, nblock, d, pa, lo, hi, g2),
        lo <= u <= v <= hi,
        a >= 0,
        b >= 0,
        v - u == a * g + b * g2,
    ensures
        !gt_at(ba, qa, nblock, d, pa.val(u) as int, pa.val(v) as int),
    decreases a + b,
{
    if a == 0 && b == 0 {
        lemma_gtu_irrefl(ba, qa, nblock, pa.val(u) as int + d);
    } else if a > 0 {
        let mid = v - g;
        assert(lo <= u <= mid <= hi && mid - u == (a - 1) * g + b * g2) by (nonlinear_arith)
            requires
                v - u == a * g + b * g2,
                a >= 1,
                b >= 0,
                g > 0,
                g2 > 0,
                lo <= u <= v <= hi,
                mid == v - g,
        ;
        lemma_g_g2_le(ba, qa, nblock, d, pa, lo, hi, g, g2, u, mid, a - 1, b);
        lemma_k_sorted_at(ba, qa, nblock, d, pa, lo, hi, g, v);
        lemma_gtu_le_trans(
            ba,
            qa,
            nblock,
            pa.val(u) as int + d,
            pa.val(mid) as int + d,
            pa.val(v) as int + d,
        );
    } else {
        let mid = v - g2;
        assert(lo <= u <= mid <= hi && mid - u == a * g + (b - 1) * g2) by (nonlinear_arith)
            requires
                v - u == a * g + b * g2,
                a == 0,
                b >= 1,
                g > 0,
                g2 > 0,
                lo <= u <= v <= hi,
                mid == v - g2,
        ;
        lemma_g_g2_le(ba, qa, nblock, d, pa, lo, hi, g, g2, u, mid, a, b - 1);
        lemma_k_sorted_at(ba, qa, nblock, d, pa, lo, hi, g2, v);
        lemma_gtu_le_trans(
            ba,
            qa,
            nblock,
            pa.val(u) as int + d,
            pa.val(mid) as int + d,
            pa.val(v) as int + d,
        );
    }
}

/// Knuth Vol. 3, Theorem K: h-sorting a g-sorted array preserves g-sortedness.
pub proof fn lemma_h_sort_preserves_g_sort(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    d: int,
    pa0: Arr<u32>,
    pa: Arr<u32>,
    sg: Map<int, int>,
    lo: int,
    hi: int,
    h: int,
    g: int,
)
    requires
        h > 0,
        g > 0,
        perm_of(pa0, pa, lo, hi, sg),
        h_perm(sg, lo, hi, hi + 1, h),
        k_sorted(ba, qa, nblock, d, pa0, lo, hi, g),
        h_sorted_upto(ba, qa, nblock, d, pa, lo, hi + 1, h),
    ensures
        k_sorted(ba, qa, nblock, d, pa, lo, hi, g),
{
    assert forall|x: int|
        #![trigger pa.m[x]]
        lo + g <= x <= hi implies !gt_at(ba, qa, nblock, d, pa.val(x - g) as int, pa.val(x) as int) by {
        if gt_at(ba, qa, nblock, d, pa.val(x - g) as int, pa.val(x) as int) {
            let piv = pa.val(x - g) as int;
            let full = Set::range(lo, hi + 1);
            // S1 = {u in C(x-g) : lo <= u <= x-g}
            // S2 = {v in C(x)   : lo <= v <= x}
            let s1 = full.filter(|u: int| u <= x - g && (u - (x - g)) % h == 0);
            let s2 = full.filter(|v: int| v <= x && (v - x) % h == 0);
            // M = {v in C(x) : lo <= v < lo + g}
            let m_set = full.filter(|v: int| v < lo + g && (v - x) % h == 0);
            // T_b = {v in C(x) : lo <= v <= hi && gt(piv, pa[v])}
            let tb = full.filter(|v: int| (v - x) % h == 0 && gt_at(ba, qa, nblock, d, piv, pa.val(v) as int));
            // T_a = {v in C(x) : lo <= v <= hi && gt(piv, pa0[v])}
            let ta = full.filter(|v: int| (v - x) % h == 0 && gt_at(ba, qa, nblock, d, piv, pa0.val(v) as int));
            // U_a = {u in C(x-g) : lo <= u <= hi && gt(piv, pa0[u])}
            let ua = full.filter(|u: int| (u - (x - g)) % h == 0 && gt_at(ba, qa, nblock, d, piv, pa0.val(u) as int));
            // U_b = {u in C(x-g) : lo <= u <= hi && gt(piv, pa[u])}
            let ub = full.filter(|u: int| (u - (x - g)) % h == 0 && gt_at(ba, qa, nblock, d, piv, pa.val(u) as int));

            // 1. S2 subset of T_b: for every v in S2, pa[v] <= pa[x] < piv.
            assert(s2.subset_of(tb)) by {
                assert forall|v: int| s2.contains(v) implies tb.contains(v) by {
                    lemma_mod_zero_neg(v - x, h);
                    assert(x - v == -(v - x));
                    lemma_h_sorted_trans(ba, qa, nblock, d, pa, lo, hi + 1, h, v, x);
                    if !gt_at(ba, qa, nblock, d, piv, pa.val(v) as int) {
                        lemma_gtu_le_trans(ba, qa, nblock, piv + d, pa.val(v) as int + d, pa.val(x) as int + d);
                    }
                }
            }
            vstd::set_lib::lemma_len_subset(s2, tb);

            // 2. |T_b| <= |T_a| via sg: v -> sg[v].
            assert forall|v: int| tb.contains(v) implies ta.contains(sg[v]) by {
                assert(lo <= sg[v] <= hi);
                assert(pa.m[v] == pa.m[v]);
                assert(pa.val(v) == pa0.val(sg[v]));
                lemma_mod_zero_add(sg[v] - v, v - x, h);
                assert(sg[v] - x == (sg[v] - v) + (v - x));
            }
            lemma_inj_card(tb, ta, |v: int| sg[v]);

            // 3. |S2| == |M| + |S1| because S2 \ M is in bijection with S1 via v -> v - g.
            let s2_hi = s2.difference(m_set);
            assert(m_set.subset_of(s2));
            assert(s2 =~= s2_hi.union(m_set));
            assert(s2_hi.disjoint(m_set));
            vstd::set_lib::lemma_set_disjoint_lens(s2_hi, m_set);
            assert(s2_hi.len() == s2.len() - m_set.len());
            assert forall|u: int| s1.contains(u) implies s2_hi.contains(u + g) by {
                assert(((u + g) - x) % h == 0);
            }
            lemma_inj_card(s1, s2_hi, |u: int| u + g);
            // So |S1| + |M| <= |S2| <= |T_b| <= |T_a|.

            // 4. Split T_a into (T_a ∩ M) and (T_a \ M).
            let ta_lo = ta.intersect(m_set);
            let ta_hi = ta.difference(m_set);
            assert(ta_lo.subset_of(m_set));
            vstd::set_lib::lemma_len_subset(ta_lo, m_set);
            assert(ta =~= ta_lo.union(ta_hi));
            assert(ta_lo.disjoint(ta_hi));
            vstd::set_lib::lemma_set_disjoint_lens(ta_lo, ta_hi);
            // So |T_a \ M| >= |T_a| - |M| >= |S1|.

            // 5. Every v in T_a \ M has v - g in U_a!
            assert forall|v: int| ta_hi.contains(v) implies ua.contains(v - g) by {
                assert(v >= lo + g);
                assert(((v - g) - (x - g)) % h == 0);
                lemma_k_sorted_at(ba, qa, nblock, d, pa0, lo, hi, g, v);
                // !gt(pa0[v-g], pa0[v]) and gt(piv, pa0[v]) => gt(piv, pa0[v-g])
                if !gt_at(ba, qa, nblock, d, piv, pa0.val(v - g) as int) {
                    lemma_gtu_le_trans(ba, qa, nblock, piv + d, pa0.val(v - g) as int + d, pa0.val(v) as int + d);
                }
            }
            lemma_inj_card(ta_hi, ua, |v: int| v - g);
            // So |U_a| >= |S1|.

            // 6. |U_b| <= |S1| - 1: every u in U_b must be < x - g, so U_b subset S1.remove(x - g).
            let s1_lt = s1.remove(x - g);
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(0, h);
            assert(s1.contains(x - g));
            assert(s1_lt.len() == s1.len() - 1);
            assert(ub.subset_of(s1_lt)) by {
                assert forall|u: int| ub.contains(u) implies s1_lt.contains(u) by {
                    if u >= x - g {
                        assert((u - (x - g)) % h == 0);
                        lemma_h_sorted_trans(ba, qa, nblock, d, pa, lo, hi + 1, h, x - g, u);
                        // !gt(pa[x-g], pa[u]) contradicts gt(piv, pa[u])
                    }
                }
            }
            vstd::set_lib::lemma_len_subset(ub, s1_lt);

            // 7. |U_a| <= |U_b| via inverse of sg on C(x - g)!
            // Wait: sg maps C(x - g) injectively into C(x - g), and C(x - g) is finite,
            // so sg is surjective on C(x - g)! Thus |U_a| <= |U_b|!
            let col = full.filter(|u: int| (u - (x - g)) % h == 0);
            // Easier: map C(x-g) \ U_b injectively into C(x-g) \ U_a via sg!
            let nb = col.difference(ub);
            let na = col.difference(ua);
            assert(ub.subset_of(col));
            assert(ua.subset_of(col));
            assert(col =~= nb.union(ub));
            assert(nb.disjoint(ub));
            vstd::set_lib::lemma_set_disjoint_lens(nb, ub);
            assert(col =~= na.union(ua));
            assert(na.disjoint(ua));
            vstd::set_lib::lemma_set_disjoint_lens(na, ua);
            assert forall|u: int| nb.contains(u) implies na.contains(sg[u]) by {
                assert(lo <= sg[u] <= hi);
                assert(pa.m[u] == pa.m[u]);
                assert(pa.val(u) == pa0.val(sg[u]));
                lemma_mod_zero_add(sg[u] - u, u - (x - g), h);
                assert(sg[u] - (x - g) == (sg[u] - u) + (u - (x - g)));
            }
            lemma_inj_card(nb, na, |u: int| sg[u]);
            // |col| - |U_b| <= |col| - |U_a|  ==>  |U_a| <= |U_b| <= |S1| - 1 < |S1| <= |U_a|!
            assert(false);
        }
    }
    reveal(k_sorted);
}

/// Key insertion step bound: at the start of inserting ptr[i] in pass h,
/// if j_stop = i - (step_bound(h) + 1) * h >= lo, then pa[j_stop] <= pa[i],
/// so the inner while(mainGtU(...)) loop stops at or before j_stop!
pub proof fn lemma_insertion_stop(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    d: int,
    pa0: Arr<u32>,
    pa: Arr<u32>,
    sg: Map<int, int>,
    lo: int,
    hi: int,
    h: int,
    i: int,
)
    requires
        is_knuth_inc(h),
        0 <= lo,
        hi < nblock,
        nb_ok(nblock),
        lo + h <= i <= hi,
        perm_of(pa0, pa, lo, hi, sg),
        h_perm(sg, lo, hi, i, h),
        k_sorted(ba, qa, nblock, d, pa0, lo, hi, 3 * h + 1),
        k_sorted(ba, qa, nblock, d, pa0, lo, hi, 9 * h + 4),
        h_sorted_upto(ba, qa, nblock, d, pa, lo, i, h),
        i - (step_bound(h) + 1) * h >= lo,
    ensures
        !gt_at(ba, qa, nblock, d, pa.val(i - (step_bound(h) + 1) * h) as int, pa.val(i) as int),
{
    let bnd = step_bound(h);
    let j_stop = i - (bnd + 1) * h;
    // For h >= 364, (bnd + 1) * h >= 899986 > hi - lo, so j_stop >= lo is impossible!
    if h >= 364 {
        assert((bnd + 1) * h >= 899986) by (nonlinear_arith)
            requires
                is_knuth_inc(h),
                h >= 364,
                bnd == step_bound(h),
        ;
        assert(false);
    }
    // Now h in {1, 4, 13, 40, 121}.
    let g = 3 * h + 1;
    let g2 = 3 * g + 1;
    assert(g2 == 9 * h + 4);
    assert((bnd + 1) * h > g * g2 - g - g2) by (nonlinear_arith)
        requires
            h == 1 || h == 4 || h == 13 || h == 40 || h == 121,
            bnd == step_bound(h),
            g == 3 * h + 1,
            g2 == 3 * g + 1,
    ;

    assert(pa.m[i] == pa.m[i]);
    assert(sg[i] == i);
    let v = pa.val(i) as int;
    assert(pa0.val(i) as int == v);

    if gt_at(ba, qa, nblock, d, pa.val(j_stop) as int, v) {
        // Every u in {j_stop, j_stop + h, ..., i - h} (which has size bnd + 1)
        // has gt(pa[u], v) because pa is h-sorted on [lo, i).
        let pre = Set::range(lo, i);
        let gt_b = pre.filter(|u: int| (u - i) % h == 0 && gt_at(ba, qa, nblock, d, pa.val(u) as int, v));
        let gt_a = pre.filter(|u: int| (u - i) % h == 0 && gt_at(ba, qa, nblock, d, pa0.val(u) as int, v));
        let big_b = ap_set(j_stop, h, (bnd + 1) as nat);
        let small_a = ap_set(j_stop + h, h, bnd as nat);

        lemma_ap_set_card(j_stop, h, (bnd + 1) as nat);
        lemma_ap_set_card(j_stop + h, h, bnd as nat);

        // 1. big_b subset of gt_b, so |gt_b| >= bnd + 1.
        assert(big_b.subset_of(gt_b)) by {
            assert forall|u: int| big_b.contains(u) implies gt_b.contains(u) by {
                let k = choose|k: int| #[trigger] Set::range(0, (bnd + 1) as int).contains(k) && u == j_stop + k * h;
                assert(u - j_stop == k * h);
                vstd::arithmetic::div_mod::lemma_mod_multiples_basic(k, h);
                assert(u - i == (k - (bnd + 1)) * h) by (nonlinear_arith)
                    requires
                        j_stop == i - (bnd + 1) * h,
                        u == j_stop + k * h,
                ;
                vstd::arithmetic::div_mod::lemma_mod_multiples_basic(k - (bnd + 1), h);
                assert(lo <= j_stop <= u < i) by (nonlinear_arith)
                    requires
                        lo <= j_stop,
                        j_stop == i - (bnd + 1) * h,
                        u == j_stop + k * h,
                        0 <= k < bnd + 1,
                        h > 0,
                ;
                lemma_h_sorted_trans(ba, qa, nblock, d, pa, lo, i, h, j_stop, u);
                if !gt_at(ba, qa, nblock, d, pa.val(u) as int, v) {
                    lemma_gtu_le_trans(ba, qa, nblock, pa.val(j_stop) as int + d, pa.val(u) as int + d, v + d);
                }
            }
        }
        vstd::set_lib::lemma_len_subset(big_b, gt_b);

        // 2. |gt_b| <= |gt_a| via sg (since sg[t] == t for t >= i, sg maps col_pre into col_pre!).
        assert forall|u: int| gt_b.contains(u) implies gt_a.contains(sg[u]) by {
            assert(lo <= sg[u] <= hi);
            assert(pa.m[u] == pa.m[u]);
            assert(pa.val(u) == pa0.val(sg[u]));
            if sg[u] >= i {
                assert(sg[sg[u]] == sg[u]);
                assert(u != sg[u]);
                assert(sg[u] != sg[sg[u]]);
            }
            lemma_mod_zero_add(sg[u] - u, u - i, h);
            assert(sg[u] - i == (sg[u] - u) + (u - i));
        }
        lemma_inj_card(gt_b, gt_a, |u: int| sg[u]);

        // 3. Every u in gt_a must have u > j_stop (otherwise i - u >= (bnd + 1) * h > F(g, g2),
        //    so by Frobenius, pa0[u] <= pa0[i] = v, contradiction!).
        assert(gt_a.subset_of(small_a)) by {
            assert forall|u: int| gt_a.contains(u) implies small_a.contains(u) by {
                if u <= j_stop {
                    assert(i - u >= (bnd + 1) * h);
                    let ab = lemma_frobenius(g, g2, i - u);
                    lemma_g_g2_le(ba, qa, nblock, d, pa0, lo, hi, g, g2, u, i, ab.0, ab.1);
                }
                assert(u > j_stop);
                vstd::arithmetic::div_mod::lemma_mod_multiples_basic(bnd, h);
                lemma_mod_zero_add(u - i, bnd * h, h);
                assert(u - (j_stop + h) == (u - i) + bnd * h) by (nonlinear_arith)
                    requires
                        j_stop == i - (bnd + 1) * h,
                ;
                let k = (u - (j_stop + h)) / h;
                assert(0 <= k < bnd && u == (j_stop + h) + k * h) by (nonlinear_arith)
                    requires
                        j_stop < u < i,
                        j_stop == i - (bnd + 1) * h,
                        (u - (j_stop + h)) % h == 0,
                        k == (u - (j_stop + h)) / h,
                        h > 0,
                ;
                assert(Set::range(0, bnd).contains(k));
            }
        }
        vstd::set_lib::lemma_len_subset(gt_a, small_a);
        // bnd + 1 <= |gt_b| <= |gt_a| <= bnd: contradiction!
        assert(false);
    }
}

/// Budget arithmetic lemma: for any adjacent Knuth increments (h_prev, h),
/// 2 * (step_bound(h_prev) + 1) + 3 * (step_bound(h) + 1) <= 14777,
/// and 14777 * 112502 <= 0x8000_0000.
pub proof fn lemma_shell_budget(h: int, cost: int, used: int, prev_used: int)
    requires
        is_knuth_inc(h),
        0 <= cost <= 112502,
        0 <= prev_used <= 2 * (step_bound(3 * h + 1) + 1),
        0 <= used <= 3 * (step_bound(h) + 1),
    ensures
        (prev_used + used) * cost + cost <= 0x8000_0000,
{
    assert(prev_used + used <= 14777) by (nonlinear_arith)
        requires
            is_knuth_inc(h),
            0 <= prev_used <= 2 * (step_bound(3 * h + 1) + 1),
            0 <= used <= 3 * (step_bound(h) + 1),
    ;
    assert((prev_used + used) * cost + cost <= 14778 * 112502) by (nonlinear_arith)
        requires
            0 <= prev_used + used <= 14777,
            0 <= cost <= 112502,
    ;
}

#[verifier::opaque]
pub open spec fn holey_sorted(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    d: int,
    pa: Arr<u32>,
    lo: int,
    i: int,
    h: int,
    j: int,
    v: u32,
) -> bool {
    &&& forall|idx: int|
        #![trigger pa.m[idx]]
        lo + h <= idx <= i && idx != j && idx != j + h ==> !gt_at(ba, qa, nblock, d, pa.val(idx - h) as int, pa.val(idx) as int)
    &&& (lo <= j - h && j + h <= i ==> !gt_at(ba, qa, nblock, d, pa.val(j - h) as int, pa.val(j + h) as int))
    &&& (j + h <= i ==> gt_at(ba, qa, nblock, d, pa.val(j + h) as int, v as int))
}

pub proof fn lemma_holey_sorted_init(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    d: int,
    pa: Arr<u32>,
    lo: int,
    i: int,
    h: int,
    v: u32,
)
    requires
        h > 0,
        lo + h <= i,
        h_sorted_upto(ba, qa, nblock, d, pa, lo, i, h),
    ensures
        holey_sorted(ba, qa, nblock, d, pa, lo, i, h, i, v),
{
    reveal(h_sorted_upto);
    reveal(holey_sorted);
}

pub proof fn lemma_holey_sorted_shift(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    d: int,
    p: Arr<u32>,
    q: Arr<u32>,
    lo: int,
    i: int,
    h: int,
    j: int,
    v: u32,
)
    requires
        h > 0,
        lo + h <= j <= i,
        holey_sorted(ba, qa, nblock, d, p, lo, i, h, j, v),
        q.val(j) == p.val(j - h),
        forall|t: int| #![trigger q.m[t]] t != j ==> q.m[t] == p.m[t],
        gt_at(ba, qa, nblock, d, p.val(j - h) as int, v as int),
    ensures
        holey_sorted(ba, qa, nblock, d, q, lo, i, h, j - h, v),
{
    reveal(holey_sorted);
    assert forall|idx: int|
        #![trigger q.m[idx]]
        lo + h <= idx <= i && idx != j - h && idx != j implies !gt_at(ba, qa, nblock, d, q.val(idx - h) as int, q.val(idx) as int) by {
        if idx == j + h {
            assert(q.m[idx] == p.m[idx]);
        } else {
            assert(q.m[idx] == p.m[idx]);
            assert(q.m[idx - h] == p.m[idx - h]);
            assert(p.m[idx] == p.m[idx]);
        }
    }
    if lo <= j - 2 * h && j <= i {
        assert(q.m[j - 2 * h] == p.m[j - 2 * h]);
        assert(p.m[j - h] == p.m[j - h]);
    }
}

pub proof fn lemma_holey_sorted_fill(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    d: int,
    p: Arr<u32>,
    q: Arr<u32>,
    lo: int,
    i: int,
    h: int,
    j: int,
    v: u32,
)
    requires
        h > 0,
        lo <= j <= i,
        holey_sorted(ba, qa, nblock, d, p, lo, i, h, j, v),
        q.val(j) == v,
        forall|t: int| #![trigger q.m[t]] t != j ==> q.m[t] == p.m[t],
        lo + h <= j ==> !gt_at(ba, qa, nblock, d, p.val(j - h) as int, v as int),
    ensures
        h_sorted_upto(ba, qa, nblock, d, q, lo, i + 1, h),
{
    reveal(holey_sorted);
    reveal(h_sorted_upto);
    assert forall|idx: int|
        #![trigger q.m[idx]]
        lo + h <= idx < i + 1 implies !gt_at(ba, qa, nblock, d, q.val(idx - h) as int, q.val(idx) as int) by {
        if idx == j {
            assert(q.m[j - h] == p.m[j - h]);
        } else if idx == j + h {
            assert(q.m[j + h] == p.m[j + h]);
            lemma_gtu_asym(ba, qa, nblock, p.val(j + h) as int + d, v as int + d);
        } else {
            assert(q.m[idx] == p.m[idx]);
            assert(q.m[idx - h] == p.m[idx - h]);
            assert(p.m[idx] == p.m[idx]);
        }
    }
}

pub proof fn lemma_h_perm_swap(sg: Map<int, int>, lo: int, hi: int, i: int, h: int, j: int)
    requires
        h > 0,
        lo + h <= j <= i <= hi,
        h_perm(sg, lo, hi, i + 1, h),
    ensures
        h_perm(sg.insert(j, sg[j - h]).insert(j - h, sg[j]), lo, hi, i + 1, h),
{
    let s = sg.insert(j, sg[j - h]).insert(j - h, sg[j]);
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(1, h);
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(-1, h);
    assert forall|t: int| #![trigger s[t]] lo <= t <= hi implies (s[t] - t) % h == 0 by {
        if t == j {
            lemma_mod_zero_add(sg[j - h] - (j - h), -h, h);
            assert(sg[j - h] - j == (sg[j - h] - (j - h)) + (-h));
        } else if t == j - h {
            lemma_mod_zero_add(sg[j] - j, h, h);
            assert(sg[j] - (j - h) == (sg[j] - j) + h);
        }
    }
}

} // verus!
