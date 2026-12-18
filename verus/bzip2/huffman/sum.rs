// Finite sums f(1) + ... + f(k) over node numbers, with the few lemmas the
// proof of BZ2_hbMakeCodeLengths needs (the weight and count invariants of
// the tree-building loop). Ghost only.
use vstd::prelude::*;

verus! {

/// f(1) + f(2) + ... + f(k); 0 for k <= 0.
pub open spec fn sumf(f: spec_fn(int) -> int, k: int) -> int
    decreases k,
{
    if k <= 0 {
        0
    } else {
        sumf(f, k - 1) + f(k)
    }
}

/// Equal terms on [1, k] give equal sums.
pub proof fn lemma_sum_ext(f: spec_fn(int) -> int, g: spec_fn(int) -> int, k: int)
    requires
        forall|x: int| 1 <= x <= k ==> #[trigger] f(x) == g(x),
    ensures
        sumf(f, k) == sumf(g, k),
    decreases k,
{
    if k > 0 {
        lemma_sum_ext(f, g, k - 1);
    }
}

/// Terms no larger on [1, k] give a sum no larger.
pub proof fn lemma_sum_le(f: spec_fn(int) -> int, g: spec_fn(int) -> int, k: int)
    requires
        forall|x: int| 1 <= x <= k ==> #[trigger] f(x) <= g(x),
    ensures
        sumf(f, k) <= sumf(g, k),
    decreases k,
{
    if k > 0 {
        lemma_sum_le(f, g, k - 1);
    }
}

/// k terms equal to 1 sum to k.
pub proof fn lemma_sum_ones(f: spec_fn(int) -> int, k: int)
    requires
        k >= 0,
        forall|x: int| 1 <= x <= k ==> #[trigger] f(x) == 1,
    ensures
        sumf(f, k) == k,
    decreases k,
{
    if k > 0 {
        lemma_sum_ones(f, k - 1);
    }
}

/// f and g differ on [1, k] at a only.
pub proof fn lemma_sum_upd(f: spec_fn(int) -> int, g: spec_fn(int) -> int, k: int, a: int)
    requires
        1 <= a <= k,
        forall|x: int| 1 <= x <= k && x != a ==> #[trigger] f(x) == g(x),
    ensures
        sumf(g, k) == sumf(f, k) - f(a) + g(a),
    decreases k,
{
    if k == a {
        lemma_sum_ext(f, g, k - 1);
    } else {
        lemma_sum_upd(f, g, k - 1, a);
    }
}

pub proof fn lemma_sum_nonneg(f: spec_fn(int) -> int, k: int)
    requires
        forall|x: int| 1 <= x <= k ==> #[trigger] f(x) >= 0,
    ensures
        sumf(f, k) >= 0,
    decreases k,
{
    if k > 0 {
        lemma_sum_nonneg(f, k - 1);
    }
}

/// With terms >= 0, one term is at most the sum.
pub proof fn lemma_sum_ge1(f: spec_fn(int) -> int, k: int, a: int)
    requires
        1 <= a <= k,
        forall|x: int| 1 <= x <= k ==> #[trigger] f(x) >= 0,
    ensures
        f(a) <= sumf(f, k),
    decreases k,
{
    lemma_sum_nonneg(f, k - 1);
    if k != a {
        lemma_sum_ge1(f, k - 1, a);
    }
}

/// With terms >= 0, two distinct terms are together at most the sum.
pub proof fn lemma_sum_ge2(f: spec_fn(int) -> int, k: int, a: int, b: int)
    requires
        1 <= a <= k,
        1 <= b <= k,
        a != b,
        forall|x: int| 1 <= x <= k ==> #[trigger] f(x) >= 0,
    ensures
        f(a) + f(b) <= sumf(f, k),
    decreases k,
{
    if k == a {
        lemma_sum_ge1(f, k - 1, b);
    } else if k == b {
        lemma_sum_ge1(f, k - 1, a);
    } else {
        lemma_sum_ge2(f, k - 1, a, b);
    }
}

/// #{k < n : f(k) == v}
pub open spec fn cnt_eq(f: spec_fn(int) -> int, n: int, v: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        cnt_eq(f, n - 1, v) + if f(n - 1) == v { 1int } else { 0int }
    }
}

/// #{k < n : f(k) <= v}
pub open spec fn cnt_le(f: spec_fn(int) -> int, n: int, v: int) -> int
    decreases n,
{
    if n <= 0 {
        0
    } else {
        cnt_le(f, n - 1, v) + if f(n - 1) <= v { 1int } else { 0int }
    }
}

pub proof fn lemma_cnt_eq_bound(f: spec_fn(int) -> int, n: int, v: int)
    requires
        n >= 0,
    ensures
        0 <= cnt_eq(f, n, v) <= n,
    decreases n,
{
    if n > 0 {
        lemma_cnt_eq_bound(f, n - 1, v);
    }
}

pub proof fn lemma_cnt_le_bound(f: spec_fn(int) -> int, n: int, v: int)
    requires
        n >= 0,
    ensures
        0 <= cnt_le(f, n, v) <= n,
    decreases n,
{
    if n > 0 {
        lemma_cnt_le_bound(f, n - 1, v);
    }
}

pub proof fn lemma_cnt_eq_mono(f: spec_fn(int) -> int, m: int, n: int, v: int)
    requires
        0 <= m <= n,
    ensures
        cnt_eq(f, m, v) <= cnt_eq(f, n, v),
    decreases n - m,
{
    if m < n {
        lemma_cnt_eq_mono(f, m, n - 1, v);
    }
}

pub proof fn lemma_cnt_le_mono(f: spec_fn(int) -> int, n: int, v: int, w: int)
    requires
        v <= w,
    ensures
        cnt_le(f, n, v) <= cnt_le(f, n, w),
    decreases n,
{
    if n > 0 {
        lemma_cnt_le_mono(f, n - 1, v, w);
    }
}

pub proof fn lemma_cnt_le_step(f: spec_fn(int) -> int, n: int, v: int)
    ensures
        cnt_le(f, n, v) == cnt_le(f, n, v - 1) + cnt_eq(f, n, v),
    decreases n,
{
    if n > 0 {
        lemma_cnt_le_step(f, n - 1, v);
    }
}

pub proof fn lemma_cnt_le_all(f: spec_fn(int) -> int, n: int, lo: int, hi: int)
    requires
        n >= 0,
        forall|k: int| #![trigger f(k)] 0 <= k < n ==> lo <= f(k) && f(k) <= hi,
    ensures
        cnt_le(f, n, hi) == n,
        cnt_le(f, n, lo - 1) == 0,
    decreases n,
{
    if n > 0 {
        lemma_cnt_le_all(f, n - 1, lo, hi);
    }
}

/// 2^n
pub open spec fn p2(n: int) -> int
    decreases n,
{
    if n <= 0 {
        1
    } else {
        2 * p2(n - 1)
    }
}

pub proof fn lemma_p2_step(n: int)
    requires
        n >= 0,
    ensures
        p2(n + 1) == 2 * p2(n),
{
}

pub proof fn lemma_p2_pos(n: int)
    ensures
        p2(n) >= 1,
    decreases n,
{
    if n > 0 {
        lemma_p2_pos(n - 1);
    }
}

pub proof fn lemma_p2_bound(n: int, m: int)
    requires
        0 <= n <= m,
    ensures
        1 <= p2(n) <= p2(m),
        p2(19) == 0x8_0000,
        p2(20) == 0x10_0000,
    decreases m - n,
{
    reveal_with_fuel(p2, 21);
    if n < m {
        lemma_p2_bound(n, m - 1);
    } else {
        lemma_p2_pos(n);
    }
}

pub proof fn lemma_shl1(x: i32)
    requires
        0 <= x <= 0x3fff_ffff,
    ensures
        x << 1u32 == 2 * x,
{
    assert(x << 1u32 == 2 * x) by (bit_vector)
        requires
            0 <= x <= 0x3fff_ffff,
    ;
}

} // verus!
