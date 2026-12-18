// Spec functions and lemmas of the proof (no executable code).
use vstd::prelude::*;

verus! {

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

pub proof fn lemma_cnt_eq_ext(f: spec_fn(int) -> int, g: spec_fn(int) -> int, n: int)
    requires
        forall|k: int| #![trigger f(k)] 0 <= k < n ==> f(k) == g(k),
    ensures
        forall|v: int| #[trigger] cnt_eq(f, n, v) == cnt_eq(g, n, v),
    decreases n,
{
    if n > 0 {
        lemma_cnt_eq_ext(f, g, n - 1);
        assert forall|v: int| #[trigger] cnt_eq(f, n, v) == cnt_eq(g, n, v) by {
            assert(f(n - 1) == g(n - 1));
            assert(cnt_eq(f, n - 1, v) == cnt_eq(g, n - 1, v));
        }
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

pub proof fn lemma_p2_pos(n: int)
    ensures
        p2(n) >= 1,
    decreases n,
{
    if n > 0 {
        lemma_p2_pos(n - 1);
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
