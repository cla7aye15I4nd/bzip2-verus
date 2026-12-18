// Spec definitions and pure proof lemmas for mainSort (blocksort.c:731-1017):
// - 2-byte bigram counts and prefix sums (BStart)
// - Bucket membership invariant (buckets_ok)
// - Step 2 pointer-scanning bijection, distinctness, non-crossing of
//   copyStart/copyEnd, AssertH(1007), and range_ok/buckets_ok preservation.
use crate::arr::*;
use crate::estate::{ini, val};
use crate::spec::*;
use core::mem::MaybeUninit;
use vstd::prelude::*;

verus! {

broadcast use {
    vstd::set_lib::range_set_properties,
};

pub const SETMASK: u32 = 1u32 << 21;

pub const CLEARMASK: u32 = !(1u32 << 21);

pub open spec fn next_pos(p: int, nblock: int) -> int {
    if p + 1 < nblock {
        p + 1
    } else {
        0
    }
}

pub open spec fn prev_pos(p: int, nblock: int) -> int {
    if p > 0 {
        p - 1
    } else {
        nblock - 1
    }
}

pub open spec fn bigram(ba: Arr<u8>, nblock: int, p: int) -> int {
    (ba.val(p) as int) * 256 + (ba.val(next_pos(p, nblock)) as int)
}

/// Number of positions p in [lo, nblock) with bigram(p) == b.
pub open spec fn cnt_from(ba: Arr<u8>, nblock: int, lo: int, b: int) -> int
    decreases (if lo < nblock { nblock - lo } else { 0 }),
{
    if lo >= nblock {
        0
    } else {
        cnt_from(ba, nblock, lo + 1, b) + if bigram(ba, nblock, lo) == b {
            1int
        } else {
            0int
        }
    }
}

/// Prefix sum of bigram counts: sum_{k=0}^{hi_b - 1} cnt_from(ba, nblock, 0, k).
pub open spec fn bstart(ba: Arr<u8>, nblock: int, hi_b: int) -> int
    decreases (if hi_b > 0 { hi_b } else { 0 }),
{
    if hi_b <= 0 {
        0
    } else {
        bstart(ba, nblock, hi_b - 1) + cnt_from(ba, nblock, 0, hi_b - 1)
    }
}

/// Sum of cnt_from(lo, k) for 0 <= k < hi_b.
pub open spec fn sum_cnt_from(ba: Arr<u8>, nblock: int, lo: int, hi_b: int) -> int
    decreases (if hi_b > 0 { hi_b } else { 0 }),
{
    if hi_b <= 0 {
        0
    } else {
        sum_cnt_from(ba, nblock, lo, hi_b - 1) + cnt_from(ba, nblock, lo, hi_b - 1)
    }
}

pub proof fn lemma_cnt_from_bounds(ba: Arr<u8>, nblock: int, lo: int, b: int)
    requires
        0 <= lo <= nblock,
    ensures
        0 <= cnt_from(ba, nblock, lo, b) <= nblock - lo,
    decreases nblock - lo,
{
    if lo < nblock {
        lemma_cnt_from_bounds(ba, nblock, lo + 1, b);
    }
}

pub proof fn lemma_cnt_from_mono(ba: Arr<u8>, nblock: int, lo1: int, lo2: int, b: int)
    requires
        0 <= lo1 <= lo2 <= nblock,
    ensures
        0 <= cnt_from(ba, nblock, lo2, b) <= cnt_from(ba, nblock, lo1, b),
    decreases lo2 - lo1,
{
    if lo1 < lo2 {
        lemma_cnt_from_mono(ba, nblock, lo1 + 1, lo2, b);
    } else {
        lemma_cnt_from_bounds(ba, nblock, lo2, b);
    }
}

pub proof fn lemma_sum_cnt_step(ba: Arr<u8>, nblock: int, lo: int, hi_b: int)
    requires
        0 <= lo < nblock,
        0 <= hi_b <= 65536,
    ensures
        sum_cnt_from(ba, nblock, lo, hi_b) == sum_cnt_from(ba, nblock, lo + 1, hi_b)
            + if 0 <= bigram(ba, nblock, lo) < hi_b {
            1int
        } else {
            0int
        },
    decreases hi_b,
{
    if hi_b > 0 {
        lemma_sum_cnt_step(ba, nblock, lo, hi_b - 1);
    }
}

pub proof fn lemma_sum_cnt_zero(ba: Arr<u8>, nblock: int, hi_b: int)
    requires
        0 <= hi_b <= 65536,
    ensures
        sum_cnt_from(ba, nblock, nblock, hi_b) == 0,
    decreases hi_b,
{
    if hi_b > 0 {
        lemma_sum_cnt_zero(ba, nblock, hi_b - 1);
    }
}

pub proof fn lemma_sum_cnt_all(ba: Arr<u8>, nblock: int, lo: int)
    requires
        0 <= lo <= nblock,
    ensures
        sum_cnt_from(ba, nblock, lo, 65536) == nblock - lo,
    decreases nblock - lo,
{
    if lo == nblock {
        lemma_sum_cnt_zero(ba, nblock, 65536);
    } else {
        lemma_sum_cnt_all(ba, nblock, lo + 1);
        lemma_sum_cnt_step(ba, nblock, lo, 65536);
        assert(0 <= bigram(ba, nblock, lo) < 65536);
    }
}

pub proof fn lemma_bstart_eq_sum(ba: Arr<u8>, nblock: int, hi_b: int)
    requires
        0 <= hi_b <= 65536,
    ensures
        bstart(ba, nblock, hi_b) == sum_cnt_from(ba, nblock, 0, hi_b),
    decreases hi_b,
{
    if hi_b > 0 {
        lemma_bstart_eq_sum(ba, nblock, hi_b - 1);
    }
}

proof fn lemma_bstart_le(ba: Arr<u8>, nblock: int, b1: int, b2: int)
    requires
        0 <= b1 <= b2 <= 65536,
        0 <= nblock,
    ensures
        bstart(ba, nblock, b1) <= bstart(ba, nblock, b2),
    decreases b2 - b1,
{
    if b1 < b2 {
        lemma_bstart_le(ba, nblock, b1, b2 - 1);
        lemma_cnt_from_bounds(ba, nblock, 0, b2 - 1);
    }
}

pub proof fn lemma_bstart_mono(ba: Arr<u8>, nblock: int, b1: int, b2: int)
    requires
        0 <= b1 <= b2 <= 65536,
        0 <= nblock,
    ensures
        0 <= bstart(ba, nblock, b1) <= bstart(ba, nblock, b2) <= nblock,
{
    lemma_bstart_le(ba, nblock, 0, b1);
    lemma_bstart_le(ba, nblock, b1, b2);
    lemma_bstart_le(ba, nblock, b2, 65536);
    lemma_bstart_eq_sum(ba, nblock, 65536);
    lemma_sum_cnt_all(ba, nblock, 0);
}

/// cnt_from(ba, nblock, lo, b) equals the cardinality of the set of positions
/// p in [lo, nblock) with bigram(p) == b.
pub proof fn lemma_cnt_from_eq_set_len(ba: Arr<u8>, nblock: int, lo: int, b: int)
    requires
        0 <= lo <= nblock,
    ensures
        cnt_from(ba, nblock, lo, b) == Set::range(lo, nblock).filter(|p: int| bigram(ba, nblock, p) == b).len() as int,
    decreases nblock - lo,
{
    let s = Set::range(lo, nblock).filter(|p: int| bigram(ba, nblock, p) == b);
    if lo == nblock {
        assert(s =~= Set::empty());
    } else {
        let s1 = Set::range(lo + 1, nblock).filter(|p: int| bigram(ba, nblock, p) == b);
        lemma_cnt_from_eq_set_len(ba, nblock, lo + 1, b);
        assert(!s1.contains(lo));
        if bigram(ba, nblock, lo) == b {
            assert(s =~= s1.insert(lo));
        } else {
            assert(s =~= s1);
        }
    }
}

/// Bigram membership invariant: for every bucket b in 0..65536,
/// every index t in [bstart(b), bstart(b+1)) has bigram(ptr[t]) == b.
pub open spec fn buckets_ok(ba: Arr<u8>, pa: Arr<u32>, nblock: int) -> bool {
    forall|b: int, t: int|
        #![trigger bstart(ba, nblock, b), pa.m[t]]
        0 <= b < 65536 && bstart(ba, nblock, b) <= t < bstart(ba, nblock, b + 1)
            ==> bigram(ba, nblock, pa.val(t) as int) == b
}

/// Alternate point-wise bucket membership: for every t in [0, nblock),
/// bstart(bigram(ptr[t])) <= t < bstart(bigram(ptr[t]) + 1).
pub open spec fn buckets_ok_pt(ba: Arr<u8>, pa: Arr<u32>, nblock: int) -> bool {
    forall|t: int|
        #![trigger pa.m[t]]
        0 <= t < nblock ==> {
            let b = bigram(ba, nblock, pa.val(t) as int);
            bstart(ba, nblock, b) <= t < bstart(ba, nblock, b + 1)
        }
}

pub proof fn lemma_buckets_pt_to_range(ba: Arr<u8>, pa: Arr<u32>, nblock: int, b: int, t: int)
    requires
        0 <= nblock,
        buckets_ok_pt(ba, pa, nblock),
        0 <= b < 65536,
        bstart(ba, nblock, b) <= t < bstart(ba, nblock, b + 1),
    ensures
        bigram(ba, nblock, pa.val(t) as int) == b,
{
    lemma_bstart_mono(ba, nblock, 0, b);
    lemma_bstart_mono(ba, nblock, b + 1, 65536);
    assert(0 <= t < nblock);
    assert(pa.m[t] == pa.m[t]);
    let b2 = bigram(ba, nblock, pa.val(t) as int);
    if b2 < b {
        lemma_bstart_mono(ba, nblock, b2 + 1, b);
    }
    if b2 > b {
        lemma_bstart_mono(ba, nblock, b + 1, b2);
    }
}

/// Permuting a single small bucket [bstart(sb), bstart(sb+1)) preserves buckets_ok_pt.
pub proof fn lemma_perm_bucket_preserves_buckets_ok_pt(
    ba: Arr<u8>,
    pa0: Arr<u32>,
    pa1: Arr<u32>,
    sg: Map<int, int>,
    nblock: int,
    sb: int,
)
    requires
        0 <= nblock,
        pa0.n >= nblock,
        0 <= sb < 65536,
        buckets_ok_pt(ba, pa0, nblock),
        range_ok(pa0, 0, nblock - 1, nblock),
        perm_of(pa0, pa1, bstart(ba, nblock, sb), bstart(ba, nblock, sb + 1) - 1, sg),
    ensures
        buckets_ok_pt(ba, pa1, nblock),
        range_ok(pa1, 0, nblock - 1, nblock),
{
    let lo = bstart(ba, nblock, sb);
    let hi = bstart(ba, nblock, sb + 1) - 1;
    lemma_bstart_mono(ba, nblock, 0, sb);
    lemma_bstart_mono(ba, nblock, sb + 1, 65536);
    assert forall|t: int| #![trigger pa1.m[t]] 0 <= t < nblock implies {
        let b = bigram(ba, nblock, pa1.val(t) as int);
        bstart(ba, nblock, b) <= t < bstart(ba, nblock, b + 1)
    } by {
        if lo <= t <= hi {
            let u = sg[t];
            assert(lo <= u <= hi);
            lemma_buckets_pt_to_range(ba, pa0, nblock, sb, u);
            assert(pa1.val(t) == pa0.val(u));
        } else {
            assert(pa1.m[t] == pa0.m[t]);
            assert(pa0.m[t] == pa0.m[t]);
        }
    }
    assert forall|t: int| #![trigger pa1.m[t]] 0 <= t < nblock implies pa1.init(t) && (pa1.val(t) as int) < nblock by {
        if lo <= t <= hi {
            let u = sg[t];
            assert(lo <= u <= hi);
            assert(pa0.m[u] == pa0.m[u]);
        } else {
            assert(pa1.m[t] == pa0.m[t]);
            assert(pa0.m[t] == pa0.m[t]);
        }
    }
    assert forall|t1: int, t2: int|
        #![trigger pa1.m[t1], pa1.m[t2]]
        0 <= t1 < nblock && 0 <= t2 < nblock && t1 != t2 implies pa1.val(t1) != pa1.val(t2) by {
        let u1 = if lo <= t1 <= hi { sg[t1] } else { t1 };
        let u2 = if lo <= t2 <= hi { sg[t2] } else { t2 };
        if lo <= t1 <= hi { assert(lo <= u1 <= hi); } else { assert(pa1.m[t1] == pa0.m[t1]); }
        if lo <= t2 <= hi { assert(lo <= u2 <= hi); } else { assert(pa1.m[t2] == pa0.m[t2]); }
        if lo <= t1 <= hi && lo <= t2 <= hi {
            assert(sg[t1] != sg[t2]);
        }
        assert(u1 != u2);
        assert(pa0.m[u1] == pa0.m[u1]);
        assert(pa0.m[u2] == pa0.m[u2]);
    }
}

/// Cardinality comparison via an injection on finite sets.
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

/// Surjectivity of an injection between two sets of equal cardinality.
pub proof fn lemma_inj_surj(a: Set<int>, b: Set<int>, f: spec_fn(int) -> int, y: int) -> (x: int)
    requires
        a.len() == b.len(),
        forall|x: int| a.contains(x) ==> b.contains(f(x)),
        forall|x1: int, x2: int| a.contains(x1) && a.contains(x2) && x1 != x2 ==> f(x1) != f(x2),
        b.contains(y),
    ensures
        a.contains(x),
        f(x) == y,
{
    let b1 = b.remove(y);
    assert(b1.len() == b.len() - 1);
    if !exists|x: int| a.contains(x) && f(x) == y {
        assert forall|x: int| a.contains(x) implies b1.contains(f(x)) by {}
        lemma_inj_card(a, b1, f);
        assert(false);
    }
    choose|x: int| a.contains(x) && f(x) == y
}

/// A set of size <= nblock containing distinct values in [0, nblock) with bigram == b
/// has size <= cnt_from(ba, nblock, 0, b).
pub proof fn lemma_bucket_count_bound(
    ba: Arr<u8>,
    pa: Arr<u32>,
    nblock: int,
    b: int,
    idx_set: Set<int>,
)
    requires
        0 <= nblock,
        0 <= b < 65536,
        forall|t: int| idx_set.contains(t) ==> 0 <= t < nblock && pa.init(t) && (pa.val(t) as int) < nblock && bigram(ba, nblock, pa.val(t) as int) == b,
        forall|t1: int, t2: int| idx_set.contains(t1) && idx_set.contains(t2) && t1 != t2 ==> pa.val(t1) != pa.val(t2),
    ensures
        idx_set.len() <= cnt_from(ba, nblock, 0, b),
{
    let target = Set::range(0, nblock).filter(|p: int| bigram(ba, nblock, p) == b);
    lemma_cnt_from_eq_set_len(ba, nblock, 0, b);
    lemma_inj_card(idx_set, target, |t: int| pa.val(t) as int);
}

/// Every position p in [0, nblock) with bigram(p) == b appears in ptr[bstart(b) .. bstart(b+1))
/// when range_ok and buckets_ok_pt hold.
pub proof fn lemma_bucket_surj(
    ba: Arr<u8>,
    pa: Arr<u32>,
    nblock: int,
    p: int,
) -> (idx: int)
    requires
        0 <= nblock,
        0 <= p < nblock,
        range_ok(pa, 0, nblock - 1, nblock),
        buckets_ok_pt(ba, pa, nblock),
    ensures
        bstart(ba, nblock, bigram(ba, nblock, p)) <= idx < bstart(ba, nblock, bigram(ba, nblock, p) + 1),
        pa.val(idx) as int == p,
{
    let b = bigram(ba, nblock, p);
    let lo = bstart(ba, nblock, b);
    let hi = bstart(ba, nblock, b + 1);
    lemma_bstart_mono(ba, nblock, 0, b);
    lemma_bstart_mono(ba, nblock, b + 1, 65536);
    let idx_set = Set::range(lo, hi);
    let target = Set::range(0, nblock).filter(|q: int| bigram(ba, nblock, q) == b);
    lemma_cnt_from_eq_set_len(ba, nblock, 0, b);
    assert(idx_set.len() == hi - lo);
    assert(hi - lo == cnt_from(ba, nblock, 0, b));
    assert forall|t: int| idx_set.contains(t) implies target.contains(pa.val(t) as int) by {
        assert(pa.m[t] == pa.m[t]);
        lemma_buckets_pt_to_range(ba, pa, nblock, b, t);
    }
    assert forall|t1: int, t2: int| idx_set.contains(t1) && idx_set.contains(t2) && t1 != t2 implies pa.val(t1) as int != pa.val(t2) as int by {
        assert(pa.m[t1] == pa.m[t1]);
        assert(pa.m[t2] == pa.m[t2]);
    }
    lemma_inj_surj(idx_set, target, |t: int| pa.val(t) as int, p)
}

/// Cycle lemma for AssertH(1007):
/// If S is a subset of [0, nblock) such that p0 in S and S is closed under next_pos,
/// then every q in [0, nblock) is in S!
pub proof fn lemma_cycle_all(nblock: int, s: Set<int>, p0: int, q: int)
    requires
        nblock > 0,
        0 <= p0 < nblock,
        0 <= q < nblock,
        s.contains(p0),
        forall|p: int| 0 <= p < nblock && s.contains(p) ==> s.contains(next_pos(p, nblock)),
    ensures
        s.contains(q),
{
    let steps = if q >= p0 { q - p0 } else { nblock - p0 + q };
    lemma_cycle_steps(nblock, s, p0, steps as nat);
    assert((p0 + steps) % nblock == q) by (nonlinear_arith)
        requires
            0 <= p0 < nblock,
            0 <= q < nblock,
            steps == if q >= p0 { q - p0 } else { nblock - p0 + q },
    ;
}

proof fn lemma_cycle_steps(nblock: int, s: Set<int>, p0: int, k: nat)
    requires
        nblock > 0,
        0 <= p0 < nblock,
        s.contains(p0),
        forall|p: int| 0 <= p < nblock && s.contains(p) ==> s.contains(next_pos(p, nblock)),
    ensures
        s.contains((p0 + k) % nblock),
    decreases k,
{
    if k == 0 {
        assert((p0 + 0) % nblock == p0) by (nonlinear_arith)
            requires
                0 <= p0 < nblock,
        ;
    } else {
        lemma_cycle_steps(nblock, s, p0, (k - 1) as nat);
        let prev = (p0 + (k - 1)) % nblock;
        let q = (p0 + (k - 1)) / nblock;
        assert(0 <= prev < nblock && p0 + (k - 1) == q * nblock + prev) by (nonlinear_arith)
            requires
                nblock > 0,
                prev == (p0 + (k - 1)) % nblock,
                q == (p0 + (k - 1)) / nblock,
        ;
        assert(s.contains(next_pos(prev, nblock)));
        if prev + 1 < nblock {
            assert(p0 + k == q * nblock + (prev + 1));
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(p0 + k, nblock, q, prev + 1);
        } else {
            assert(p0 + k == (q + 1) * nblock + 0) by (nonlinear_arith)
                requires
                    p0 + (k - 1) == q * nblock + prev,
                    prev + 1 == nblock,
            ;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse(p0 + k, nblock, q + 1, 0);
        }
    }
}

/// If block[p] == ss for all 0 <= p < nblock, then bstart(ss*256 + ss) == 0
/// and bstart(ss*256 + ss + 1) == nblock.
pub proof fn lemma_all_same_bstart(ba: Arr<u8>, nblock: int, ss: int)
    requires
        0 <= nblock,
        0 <= ss < 256,
        forall|p: int| 0 <= p < nblock ==> ba.val(p) as int == ss,
    ensures
        bstart(ba, nblock, ss * 256 + ss) == 0,
        bstart(ba, nblock, ss * 256 + ss + 1) == nblock,
{
    let sb = ss * 256 + ss;
    assert forall|b: int| 0 <= b < 65536 && b != sb implies cnt_from(ba, nblock, 0, b) == 0 by {
        lemma_cnt_from_eq_set_len(ba, nblock, 0, b);
        let s = Set::range(0, nblock).filter(|p: int| bigram(ba, nblock, p) == b);
        assert(s =~= Set::empty()) by {
            assert forall|p: int| !s.contains(p) by {
                if 0 <= p < nblock {
                    assert(0 <= next_pos(p, nblock) < nblock);
                    assert(bigram(ba, nblock, p) == sb);
                }
            }
        }
    }
    lemma_cnt_from_eq_set_len(ba, nblock, 0, sb);
    let s_all = Set::range(0, nblock).filter(|p: int| bigram(ba, nblock, p) == sb);
    assert(s_all =~= Set::range(0, nblock)) by {
        assert forall|p: int| s_all.contains(p) <==> Set::range(0, nblock).contains(p) by {
            if 0 <= p < nblock {
                assert(0 <= next_pos(p, nblock) < nblock);
                assert(bigram(ba, nblock, p) == sb);
            }
        }
    }
    assert(cnt_from(ba, nblock, 0, sb) == nblock);
    lemma_bstart_zero_before(ba, nblock, sb);
    assert(bstart(ba, nblock, sb + 1) == bstart(ba, nblock, sb) + cnt_from(ba, nblock, 0, sb));
}

proof fn lemma_bstart_zero_before(ba: Arr<u8>, nblock: int, hi_b: int)
    requires
        0 <= hi_b <= 65536,
        forall|b: int| 0 <= b < hi_b ==> cnt_from(ba, nblock, 0, b) == 0,
    ensures
        bstart(ba, nblock, hi_b) == 0,
    decreases hi_b,
{
    if hi_b > 0 {
        lemma_bstart_zero_before(ba, nblock, hi_b - 1);
    }
}

/// Bitmask helper: if 0 <= x < (1 << 21), then (x | SETMASK) & CLEARMASK == x
/// and x & CLEARMASK == x.
pub proof fn lemma_mask_roundtrip(x: u32)
    requires
        x < 0x0020_0000u32,
    ensures
        (x & CLEARMASK) == x,
        ((x | SETMASK) & CLEARMASK) == x,
{
    assert((x & !(1u32 << 21)) == x) by (bit_vector)
        requires
            x < 0x0020_0000u32,
    ;
    assert(((x | (1u32 << 21)) & !(1u32 << 21)) == x) by (bit_vector)
        requires
            x < 0x0020_0000u32,
    ;
}

/// Shift helper for Step 3: if 0 <= bbSize <= 899986, then bbSize >> 4 <= 65534,
/// and for 0 <= j < bbSize and 0 <= shifts <= 4 with (bbSize >> shifts) <= 65534,
/// 0 <= (j >> shifts) <= 65534, and ((bbSize - 1) >> shifts) <= 65535.
pub proof fn lemma_step3_shifts(bbSize: i32, shifts: u32, j: i32)
    requires
        0 <= bbSize <= 899986,
        shifts <= 4,
    ensures
        (bbSize >> 4u32) <= 65534,
        (bbSize >> shifts) <= 65534 && 0 <= j < bbSize ==> 0 <= (j >> shifts) <= 65534,
        (bbSize >> shifts) <= 65534 ==> (((bbSize - 1) as i32) >> shifts) <= 65535,
{
    assert((bbSize >> 4u32) <= 65534) by (bit_vector)
        requires
            0 <= bbSize <= 899986,
    ;
    assert((bbSize >> shifts) <= 65534 && 0 <= j < bbSize ==> 0 <= (j >> shifts) <= 65534) by (bit_vector)
        requires
            0 <= bbSize <= 899986,
            shifts <= 4,
    ;
    let m1: i32 = (bbSize - 1) as i32;
    assert((bbSize >> shifts) <= 65534 ==> (m1 >> shifts) <= 65535) by (bit_vector)
        requires
            0 <= bbSize <= 899986,
            shifts <= 4,
            m1 == sub(bbSize, 1i32),
    ;
}

/// Bitwise bigram helper for Phase 1 and Phase 2.
pub proof fn lemma_bigram_bits_i32(j_prev: i32, b_prev: u8, b_cur: u8)
    requires
        0 <= j_prev < 65536,
        (j_prev >> 8u32) == b_prev as i32,
    ensures
        ((j_prev >> 8u32) | (((b_cur as u16) << 8u32) as i32)) == (b_cur as i32) * 256 + (b_prev as i32),
        ((((j_prev >> 8u32) | (((b_cur as u16) << 8u32) as i32)) >> 8u32) == b_cur as i32),
{
    let j_new: i32 = (j_prev >> 8u32) | (((b_cur as u16) << 8u32) as i32);
    assert(j_new == add(mul(b_cur as i32, 256i32), b_prev as i32)) by (bit_vector)
        requires
            0 <= j_prev < 65536,
            (j_prev >> 8u32) == b_prev as i32,
            j_new == (j_prev >> 8u32) | (((b_cur as u16) << 8u32) as i32),
    ;
    assert((j_new >> 8u32) == b_cur as i32) by (bit_vector)
        requires
            0 <= j_prev < 65536,
            (j_prev >> 8u32) == b_prev as i32,
            j_new == (j_prev >> 8u32) | (((b_cur as u16) << 8u32) as i32),
    ;
}

pub proof fn lemma_bigram_bits_u16(s_prev: u16, b_prev: u8, b_cur: u8)
    requires
        (s_prev >> 8u16) == b_prev as u16,
    ensures
        ((s_prev >> 8u16) | ((b_cur as u16) << 8u16)) as int == (b_cur as int) * 256 + (b_prev as int),
        ((((s_prev >> 8u16) | ((b_cur as u16) << 8u16)) >> 8u16) == b_cur as u16),
{
    let s_new: u16 = (s_prev >> 8u16) | ((b_cur as u16) << 8u16);
    assert(s_new as u32 == add(mul(b_cur as u32, 256u32), b_prev as u32)) by (bit_vector)
        requires
            (s_prev >> 8u16) == b_prev as u16,
            s_new == (s_prev >> 8u16) | ((b_cur as u16) << 8u16),
    ;
    assert((s_new >> 8u16) == b_cur as u16) by (bit_vector)
        requires
            (s_prev >> 8u16) == b_prev as u16,
            s_new == (s_prev >> 8u16) | ((b_cur as u16) << 8u16),
    ;
}

/// Step 2 invariant: holds throughout Loop 2a and Loop 2b for big bucket ss.
pub open spec fn in_scanned(
    ba: Arr<u8>,
    nblock: int,
    ss: int,
    j_lo: int,
    j_hi: int,
    m: int,
) -> bool {
    let bb_lo = bstart(ba, nblock, ss * 256);
    let bb_hi = bstart(ba, nblock, (ss + 1) * 256);
    (bb_lo <= m < j_lo) || (j_hi < m < bb_hi)
}

pub open spec fn in_written(
    ba: Arr<u8>,
    nblock: int,
    ss: int,
    cs: [MaybeUninit<i32>; 256],
    ce: [MaybeUninit<i32>; 256],
    c: int,
    t: int,
) -> bool {
    let lo = bstart(ba, nblock, c * 256 + ss);
    let hi = bstart(ba, nblock, c * 256 + ss + 1);
    (lo <= t < val(cs[c])) || (val(ce[c]) < t < hi)
}

#[verifier::opaque]
pub open spec fn step2_inv(
    ba: Arr<u8>,
    pa0: Arr<u32>,
    pa: Arr<u32>,
    nblock: int,
    ss: int,
    bigDone: [MaybeUninit<bool>; 256],
    cs: [MaybeUninit<i32>; 256],
    ce: [MaybeUninit<i32>; 256],
    j_lo: int,
    j_hi: int,
) -> bool {
    let bb_lo = bstart(ba, nblock, ss * 256);
    let bb_mid_lo = bstart(ba, nblock, ss * 256 + ss);
    let bb_mid_hi = bstart(ba, nblock, ss * 256 + ss + 1);
    let bb_hi = bstart(ba, nblock, (ss + 1) * 256);
    &&& 0 <= ss < 256
    &&& nb_ok(nblock)
    &&& pa.wf()
    &&& pa.base == pa0.base
    &&& pa.n == pa0.n
    &&& pa0.n >= nblock
    &&& range_ok(pa0, 0, nblock - 1, nblock)
    &&& buckets_ok_pt(ba, pa0, nblock)
    &&& forall|c: int| #![trigger bigDone[c]] 0 <= c < 256 ==> ini(bigDone[c])
    &&& !val(bigDone[ss])
    &&& forall|c: int|
        #![trigger cs[c]]
        #![trigger ce[c]]
        0 <= c < 256 ==> {
            &&& ini(cs[c])
            &&& ini(ce[c])
            &&& bstart(ba, nblock, c * 256 + ss) <= val(cs[c])
            &&& val(cs[c]) <= val(ce[c]) + 1
            &&& val(ce[c]) <= bstart(ba, nblock, c * 256 + ss + 1) - 1
            &&& (val(bigDone[c]) ==> val(cs[c]) == bstart(ba, nblock, c * 256 + ss)
                && val(ce[c]) == bstart(ba, nblock, c * 256 + ss + 1) - 1)
        }
    &&& bb_lo <= j_lo <= val(cs[ss])
    &&& val(ce[ss]) <= j_hi <= bb_hi - 1
    // Untouched outside written buckets
    &&& forall|t: int|
        #![trigger pa.m[t]]
        0 <= t < nblock && !(exists|c: int| 0 <= c < 256 && !val(bigDone[c]) && in_written(ba, nblock, ss, cs, ce, c, t))
            ==> pa.m[t] == pa0.m[t]
    // Written cells are valid, in their bucket, and have a scanned witness
    &&& forall|c: int, t: int|
        #![trigger pa.m[t], cs[c]]
        0 <= c < 256 && !val(bigDone[c]) && in_written(ba, nblock, ss, cs, ce, c, t) ==> {
            &&& pa.init(t)
            &&& (pa.val(t) as int) < nblock
            &&& bigram(ba, nblock, pa.val(t) as int) == c * 256 + ss
            &&& exists|m: int| in_scanned(ba, nblock, ss, j_lo, j_hi, m)
                && pa.val(m) as int == next_pos(pa.val(t) as int, nblock)
        }
    // Written cells in each bucket [c, ss] are pairwise distinct
    &&& forall|c: int, t1: int, t2: int|
        #![trigger pa.m[t1], pa.m[t2], cs[c]]
        0 <= c < 256 && !val(bigDone[c])
            && in_written(ba, nblock, ss, cs, ce, c, t1)
            && in_written(ba, nblock, ss, cs, ce, c, t2)
            && t1 != t2 ==> pa.val(t1) != pa.val(t2)
    // Converse: every scanned m's predecessor (if !bigDone) is in written
    &&& forall|m: int|
        #![trigger pa.m[m]]
        in_scanned(ba, nblock, ss, j_lo, j_hi, m) ==> {
            let k = prev_pos(pa.val(m) as int, nblock);
            let c1 = ba.val(k) as int;
            !val(bigDone[c1]) ==> exists|t: int| in_written(ba, nblock, ss, cs, ce, c1, t)
                && pa.val(t) as int == k
        }
}

/// Helper: any index t in [bb_lo, cs[ss]) ∪ (ce[ss], bb_hi) is valid in pa,
/// has block[pa[t]] == ss, and is distinct from every other such index.
pub proof fn lemma_step2_bb_elem(
    ba: Arr<u8>,
    pa0: Arr<u32>,
    pa: Arr<u32>,
    nblock: int,
    ss: int,
    bigDone: [MaybeUninit<bool>; 256],
    cs: [MaybeUninit<i32>; 256],
    ce: [MaybeUninit<i32>; 256],
    j_lo: int,
    j_hi: int,
    t: int,
)
    requires
        step2_inv(ba, pa0, pa, nblock, ss, bigDone, cs, ce, j_lo, j_hi),
        (bstart(ba, nblock, ss * 256) <= t < val(cs[ss]))
            || (val(ce[ss]) < t < bstart(ba, nblock, (ss + 1) * 256)),
    ensures
        0 <= t < nblock,
        pa.init(t),
        (pa.val(t) as int) < nblock,
        ba.val(pa.val(t) as int) as int == ss,
        t < bstart(ba, nblock, ss * 256 + ss) ==> (ba.val(next_pos(pa.val(t) as int, nblock)) as int) < ss,
        bstart(ba, nblock, ss * 256 + ss) <= t < bstart(ba, nblock, ss * 256 + ss + 1)
            ==> (ba.val(next_pos(pa.val(t) as int, nblock)) as int) == ss,
        bstart(ba, nblock, ss * 256 + ss + 1) <= t ==> (ba.val(next_pos(pa.val(t) as int, nblock)) as int) > ss,
{
    reveal(step2_inv);
    let bb_lo = bstart(ba, nblock, ss * 256);
    let bb_mid_lo = bstart(ba, nblock, ss * 256 + ss);
    let bb_mid_hi = bstart(ba, nblock, ss * 256 + ss + 1);
    let bb_hi = bstart(ba, nblock, (ss + 1) * 256);
    lemma_bstart_mono(ba, nblock, 0, ss * 256);
    lemma_bstart_mono(ba, nblock, ss * 256, ss * 256 + ss);
    lemma_bstart_mono(ba, nblock, ss * 256 + ss, ss * 256 + ss + 1);
    lemma_bstart_mono(ba, nblock, ss * 256 + ss + 1, (ss + 1) * 256);
    lemma_bstart_mono(ba, nblock, (ss + 1) * 256, 65536);

    if in_written(ba, nblock, ss, cs, ce, ss, t) {
        assert(pa.m[t] == pa.m[t]);
        assert(cs[ss] == cs[ss]);
    } else {
        // t is in [bb_lo, bb_mid_lo) or [bb_mid_hi, bb_hi): disjoint from every [c*256+ss, c*256+ss+1)!
        assert forall|c: int| 0 <= c < 256 implies !in_written(ba, nblock, ss, cs, ce, c, t) by {
            if c < ss {
                lemma_bstart_mono(ba, nblock, c * 256 + ss + 1, ss * 256);
            } else if c > ss {
                lemma_bstart_mono(ba, nblock, (ss + 1) * 256, c * 256 + ss);
            }
        }
        assert(pa.m[t] == pa0.m[t]);
        assert(pa0.m[t] == pa0.m[t]);
        let b = bigram(ba, nblock, pa0.val(t) as int);
        if b < ss * 256 {
            lemma_bstart_mono(ba, nblock, b + 1, ss * 256);
        }
        if b >= (ss + 1) * 256 {
            lemma_bstart_mono(ba, nblock, (ss + 1) * 256, b);
        }
        assert(ss * 256 <= b < (ss + 1) * 256);
        if t < bb_mid_lo {
            if b >= ss * 256 + ss {
                lemma_bstart_mono(ba, nblock, ss * 256 + ss, b);
            }
        } else {
            if b < ss * 256 + ss + 1 {
                lemma_bstart_mono(ba, nblock, b + 1, ss * 256 + ss + 1);
            }
        }
    }
}

pub proof fn lemma_step2_bb_distinct(
    ba: Arr<u8>,
    pa0: Arr<u32>,
    pa: Arr<u32>,
    nblock: int,
    ss: int,
    bigDone: [MaybeUninit<bool>; 256],
    cs: [MaybeUninit<i32>; 256],
    ce: [MaybeUninit<i32>; 256],
    j_lo: int,
    j_hi: int,
    t1: int,
    t2: int,
)
    requires
        step2_inv(ba, pa0, pa, nblock, ss, bigDone, cs, ce, j_lo, j_hi),
        (bstart(ba, nblock, ss * 256) <= t1 < val(cs[ss]))
            || (val(ce[ss]) < t1 < bstart(ba, nblock, (ss + 1) * 256)),
        (bstart(ba, nblock, ss * 256) <= t2 < val(cs[ss]))
            || (val(ce[ss]) < t2 < bstart(ba, nblock, (ss + 1) * 256)),
        t1 != t2,
    ensures
        pa.val(t1) != pa.val(t2),
{
    lemma_step2_bb_elem(ba, pa0, pa, nblock, ss, bigDone, cs, ce, j_lo, j_hi, t1);
    lemma_step2_bb_elem(ba, pa0, pa, nblock, ss, bigDone, cs, ce, j_lo, j_hi, t2);
    reveal(step2_inv);
    let bb_mid_lo = bstart(ba, nblock, ss * 256 + ss);
    let bb_mid_hi = bstart(ba, nblock, ss * 256 + ss + 1);
    let w1 = in_written(ba, nblock, ss, cs, ce, ss, t1);
    let w2 = in_written(ba, nblock, ss, cs, ce, ss, t2);
    if w1 && w2 {
        assert(pa.m[t1] == pa.m[t1] && pa.m[t2] == pa.m[t2] && cs[ss] == cs[ss]);
    } else if !w1 && !w2 {
        assert forall|c: int| 0 <= c < 256 implies !in_written(ba, nblock, ss, cs, ce, c, t1) && !in_written(ba, nblock, ss, cs, ce, c, t2) by {
            if c < ss {
                lemma_bstart_mono(ba, nblock, c * 256 + ss + 1, ss * 256);
            } else if c > ss {
                lemma_bstart_mono(ba, nblock, (ss + 1) * 256, c * 256 + ss);
            }
        }
        assert(pa.m[t1] == pa0.m[t1] && pa.m[t2] == pa0.m[t2]);
        assert(pa0.m[t1] == pa0.m[t1] && pa0.m[t2] == pa0.m[t2]);
    }
}

/// Initial state of Step 2 right after initializing copyStart and copyEnd.
pub proof fn lemma_step2_init(
    ba: Arr<u8>,
    pa0: Arr<u32>,
    nblock: int,
    ss: int,
    bigDone: [MaybeUninit<bool>; 256],
    cs: [MaybeUninit<i32>; 256],
    ce: [MaybeUninit<i32>; 256],
)
    requires
        0 <= ss < 256,
        nb_ok(nblock),
        pa0.wf(),
        pa0.n >= nblock,
        range_ok(pa0, 0, nblock - 1, nblock),
        buckets_ok_pt(ba, pa0, nblock),
        forall|c: int| #![trigger bigDone[c]] 0 <= c < 256 ==> ini(bigDone[c]),
        !val(bigDone[ss]),
        forall|c: int|
            #![trigger cs[c]]
            #![trigger ce[c]]
            0 <= c < 256 ==> {
                &&& ini(cs[c])
                &&& ini(ce[c])
                &&& val(cs[c]) == bstart(ba, nblock, c * 256 + ss)
                &&& val(ce[c]) == bstart(ba, nblock, c * 256 + ss + 1) - 1
            },
    ensures
        step2_inv(
            ba, pa0, pa0, nblock, ss, bigDone, cs, ce,
            bstart(ba, nblock, ss * 256),
            bstart(ba, nblock, (ss + 1) * 256) - 1,
        ),
{
    reveal(step2_inv);
    lemma_bstart_mono(ba, nblock, ss * 256, ss * 256 + ss);
    lemma_bstart_mono(ba, nblock, ss * 256 + ss, ss * 256 + ss + 1);
    lemma_bstart_mono(ba, nblock, ss * 256 + ss + 1, (ss + 1) * 256);
    assert forall|c: int| #![trigger cs[c]] 0 <= c < 256 implies bstart(ba, nblock, c * 256 + ss) <= bstart(ba, nblock, c * 256 + ss + 1) by {
        lemma_bstart_mono(ba, nblock, c * 256 + ss, c * 256 + ss + 1);
    }
}

/// Proves that when scanning j (either j == j_lo in Loop 2a or j == j_hi in Loop 2b),
/// k = prev_pos(pa[j]) is NOT already in written(c1), so cs[c1] <= ce[c1] (in bounds!).
#[verifier::rlimit(80)]
pub proof fn lemma_step2_can_write(
    ba: Arr<u8>,
    pa0: Arr<u32>,
    pa: Arr<u32>,
    nblock: int,
    ss: int,
    bigDone: [MaybeUninit<bool>; 256],
    cs: [MaybeUninit<i32>; 256],
    ce: [MaybeUninit<i32>; 256],
    j_lo: int,
    j_hi: int,
    j: int,
    c1: int,
)
    requires
        step2_inv(ba, pa0, pa, nblock, ss, bigDone, cs, ce, j_lo, j_hi),
        (j == j_lo && j_lo < val(cs[ss])) || (j == j_hi && j_hi > val(ce[ss])),
        c1 == ba.val(prev_pos(pa.val(j) as int, nblock)) as int,
        !val(bigDone[c1]),
    ensures
        0 <= val(cs[c1]) <= val(ce[c1]) < nblock,
        forall|t: int| in_written(ba, nblock, ss, cs, ce, c1, t) ==> pa.val(t) as int != prev_pos(pa.val(j) as int, nblock),
{
    reveal(step2_inv);
    lemma_step2_bb_elem(ba, pa0, pa, nblock, ss, bigDone, cs, ce, j_lo, j_hi, j);
    let p = pa.val(j) as int;
    let k = prev_pos(p, nblock);
    assert(next_pos(k, nblock) == p);
    assert(bigram(ba, nblock, k) == c1 * 256 + ss);

    // 1. k is NOT already in written(c1): if it were at some t, then next_pos(k) = p = pa[m]
    //    for some m in scanned, contradicting distinctness of j != m!
    assert forall|t: int| in_written(ba, nblock, ss, cs, ce, c1, t) implies pa.val(t) as int != k by {
        if pa.val(t) as int == k {
            reveal(step2_inv);
            assert(pa.m[t] == pa.m[t] && cs[c1] == cs[c1]);
            let m = choose|m: int| in_scanned(ba, nblock, ss, j_lo, j_hi, m)
                && pa.val(m) as int == next_pos(pa.val(t) as int, nblock);
            assert(m != j);
            lemma_step2_bb_distinct(ba, pa0, pa, nblock, ss, bigDone, cs, ce, j_lo, j_hi, m, j);
        }
    }

    // 2. Count: written(c1) is a set of distinct elements of target \ {k}, so |written(c1)| <= |target| - 1!
    reveal(step2_inv);
    let lo = bstart(ba, nblock, c1 * 256 + ss);
    let hi = bstart(ba, nblock, c1 * 256 + ss + 1);
    lemma_bstart_mono(ba, nblock, 0, c1 * 256 + ss);
    lemma_bstart_mono(ba, nblock, c1 * 256 + ss + 1, 65536);
    let w_lo = Set::range(lo, val(cs[c1]) as int);
    let w_hi = Set::range(val(ce[c1]) as int + 1, hi);
    let w_all = w_lo.union(w_hi);
    assert(w_lo.disjoint(w_hi));
    vstd::set_lib::lemma_set_disjoint_lens(w_lo, w_hi);
    let target = Set::range(0, nblock).filter(|q: int| bigram(ba, nblock, q) == c1 * 256 + ss);
    let target_minus = target.remove(k);
    lemma_cnt_from_eq_set_len(ba, nblock, 0, c1 * 256 + ss);
    assert(target.contains(k));
    assert(target_minus.len() == target.len() - 1);
    assert forall|t: int| w_all.contains(t) implies target_minus.contains(pa.val(t) as int) by {
        assert(in_written(ba, nblock, ss, cs, ce, c1, t));
        assert(pa.m[t] == pa.m[t] && cs[c1] == cs[c1]);
    }
    assert forall|t1: int, t2: int| w_all.contains(t1) && w_all.contains(t2) && t1 != t2 implies pa.val(t1) as int != pa.val(t2) as int by {
        assert(in_written(ba, nblock, ss, cs, ce, c1, t1));
        assert(in_written(ba, nblock, ss, cs, ce, c1, t2));
        assert(pa.m[t1] == pa.m[t1] && pa.m[t2] == pa.m[t2] && cs[c1] == cs[c1]);
    }
    lemma_inj_card(w_all, target_minus, |t: int| pa.val(t) as int);
    assert(w_all.len() <= hi - lo - 1);
}

/// Preserves step2_inv after one step of Loop 2a (advance j_lo by 1, optionally write k at cs[c1]++).
#[verifier::rlimit(80)]
pub proof fn lemma_step2_step_lo(
    ba: Arr<u8>,
    pa0: Arr<u32>,
    p_old: Arr<u32>,
    p_new: Arr<u32>,
    nblock: int,
    ss: int,
    bigDone: [MaybeUninit<bool>; 256],
    cs_old: [MaybeUninit<i32>; 256],
    cs_new: [MaybeUninit<i32>; 256],
    ce: [MaybeUninit<i32>; 256],
    j_lo: int,
    j_hi: int,
    k: int,
    c1: int,
)
    requires
        step2_inv(ba, pa0, p_old, nblock, ss, bigDone, cs_old, ce, j_lo, j_hi),
        j_lo < val(cs_old[ss]),
        k == prev_pos(p_old.val(j_lo) as int, nblock),
        c1 == ba.val(k) as int,
        val(bigDone[c1]) ==> (p_new == p_old && cs_new == cs_old),
        !val(bigDone[c1]) ==> {
            let wpos = val(cs_old[c1]) as int;
            &&& p_new.wf()
            &&& p_new.base == p_old.base
            &&& p_new.n == p_old.n
            &&& p_new.init(wpos)
            &&& p_new.val(wpos) as int == k
            &&& forall|t: int| #![trigger p_new.m[t]] t != wpos ==> p_new.m[t] == p_old.m[t]
            &&& ini(cs_new[c1]) && val(cs_new[c1]) == wpos + 1
            &&& forall|c: int| 0 <= c < 256 && c != c1 ==> cs_new[c] == cs_old[c]
        },
    ensures
        step2_inv(ba, pa0, p_new, nblock, ss, bigDone, cs_new, ce, j_lo + 1, j_hi),
{
    reveal(step2_inv);
    lemma_step2_bb_elem(ba, pa0, p_old, nblock, ss, bigDone, cs_old, ce, j_lo, j_hi, j_lo);
    if !val(bigDone[c1]) {
        lemma_step2_can_write(ba, pa0, p_old, nblock, ss, bigDone, cs_old, ce, j_lo, j_hi, j_lo, c1);
    }
    let wpos = val(cs_old[c1]) as int;
    if !val(bigDone[c1]) {
        if c1 < ss {
            lemma_bstart_mono(ba, nblock, c1 * 256 + ss + 1, ss * 256);
        } else if c1 > ss {
            lemma_bstart_mono(ba, nblock, (ss + 1) * 256, c1 * 256 + ss);
        }
        assert(!in_scanned(ba, nblock, ss, j_lo + 1, j_hi, wpos));
        assert forall|c: int| 0 <= c < 256 implies !in_written(ba, nblock, ss, cs_old, ce, c, wpos) by {
            if c < c1 {
                lemma_bstart_mono(ba, nblock, c * 256 + ss + 1, c1 * 256 + ss);
            } else if c > c1 {
                lemma_bstart_mono(ba, nblock, c1 * 256 + ss + 1, c * 256 + ss);
            }
        }
    }
    assert forall|t: int|
        #![trigger p_new.m[t]]
        0 <= t < nblock && !(exists|c: int| 0 <= c < 256 && !val(bigDone[c]) && in_written(ba, nblock, ss, cs_new, ce, c, t))
            implies p_new.m[t] == pa0.m[t] by {
        if !val(bigDone[c1]) {
            assert(in_written(ba, nblock, ss, cs_new, ce, c1, wpos));
            assert(t != wpos);
        }
        assert(p_new.m[t] == p_old.m[t]);
        assert forall|c: int| 0 <= c < 256 && !val(bigDone[c]) implies !in_written(ba, nblock, ss, cs_old, ce, c, t) by {
            if in_written(ba, nblock, ss, cs_old, ce, c, t) {
                assert(in_written(ba, nblock, ss, cs_new, ce, c, t));
            }
        }
    }
    assert forall|c: int, t: int|
        #![trigger p_new.m[t], cs_new[c]]
        0 <= c < 256 && !val(bigDone[c]) && in_written(ba, nblock, ss, cs_new, ce, c, t) implies {
            &&& p_new.init(t)
            &&& (p_new.val(t) as int) < nblock
            &&& bigram(ba, nblock, p_new.val(t) as int) == c * 256 + ss
            &&& exists|m: int| in_scanned(ba, nblock, ss, j_lo + 1, j_hi, m)
                && p_new.val(m) as int == next_pos(p_new.val(t) as int, nblock)
        } by {
        if !val(bigDone[c1]) && c == c1 && t == wpos {
            assert(in_scanned(ba, nblock, ss, j_lo + 1, j_hi, j_lo));
            assert(p_new.m[j_lo] == p_old.m[j_lo]);
            assert(p_new.val(j_lo) as int == next_pos(k, nblock));
        } else {
            assert(in_written(ba, nblock, ss, cs_old, ce, c, t));
            assert(p_new.m[t] == p_old.m[t]);
            assert(p_old.m[t] == p_old.m[t] && cs_old[c] == cs_old[c]);
            let m = choose|m: int| in_scanned(ba, nblock, ss, j_lo, j_hi, m)
                && p_old.val(m) as int == next_pos(p_old.val(t) as int, nblock);
            assert(in_scanned(ba, nblock, ss, j_lo + 1, j_hi, m));
            assert(p_new.m[m] == p_old.m[m]);
        }
    }
    assert forall|c: int, t1: int, t2: int|
        #![trigger p_new.m[t1], p_new.m[t2], cs_new[c]]
        0 <= c < 256 && !val(bigDone[c])
            && in_written(ba, nblock, ss, cs_new, ce, c, t1)
            && in_written(ba, nblock, ss, cs_new, ce, c, t2)
            && t1 != t2 implies p_new.val(t1) != p_new.val(t2) by {
        if !val(bigDone[c1]) && c == c1 && t1 == wpos {
            assert(in_written(ba, nblock, ss, cs_old, ce, c1, t2));
            assert(p_new.m[t2] == p_old.m[t2]);
        } else if !val(bigDone[c1]) && c == c1 && t2 == wpos {
            assert(in_written(ba, nblock, ss, cs_old, ce, c1, t1));
            assert(p_new.m[t1] == p_old.m[t1]);
        } else {
            assert(in_written(ba, nblock, ss, cs_old, ce, c, t1));
            assert(in_written(ba, nblock, ss, cs_old, ce, c, t2));
            assert(p_new.m[t1] == p_old.m[t1] && p_new.m[t2] == p_old.m[t2]);
            assert(p_old.m[t1] == p_old.m[t1] && p_old.m[t2] == p_old.m[t2] && cs_old[c] == cs_old[c]);
        }
    }
    assert forall|m: int|
        #![trigger p_new.m[m]]
        in_scanned(ba, nblock, ss, j_lo + 1, j_hi, m) implies {
            let k2 = prev_pos(p_new.val(m) as int, nblock);
            let c2 = ba.val(k2) as int;
            !val(bigDone[c2]) ==> exists|t: int| in_written(ba, nblock, ss, cs_new, ce, c2, t)
                && p_new.val(t) as int == k2
        } by {
        assert(p_new.m[m] == p_old.m[m]);
        if m == j_lo {
            if !val(bigDone[c1]) {
                assert(in_written(ba, nblock, ss, cs_new, ce, c1, wpos) && p_new.val(wpos) as int == k);
            }
        } else {
            assert(in_scanned(ba, nblock, ss, j_lo, j_hi, m));
            assert(p_old.m[m] == p_old.m[m]);
            let k2 = prev_pos(p_old.val(m) as int, nblock);
            let c2 = ba.val(k2) as int;
            if !val(bigDone[c2]) {
                let t = choose|t: int| in_written(ba, nblock, ss, cs_old, ce, c2, t)
                    && p_old.val(t) as int == k2;
                assert(in_written(ba, nblock, ss, cs_new, ce, c2, t));
                assert(p_new.m[t] == p_old.m[t]);
            }
        }
    }
}

/// Preserves step2_inv after one step of Loop 2b (decrement j_hi by 1, optionally write k at ce[c1]--).
#[verifier::rlimit(80)]
pub proof fn lemma_step2_step_hi(
    ba: Arr<u8>,
    pa0: Arr<u32>,
    p_old: Arr<u32>,
    p_new: Arr<u32>,
    nblock: int,
    ss: int,
    bigDone: [MaybeUninit<bool>; 256],
    cs: [MaybeUninit<i32>; 256],
    ce_old: [MaybeUninit<i32>; 256],
    ce_new: [MaybeUninit<i32>; 256],
    j_lo: int,
    j_hi: int,
    k: int,
    c1: int,
)
    requires
        step2_inv(ba, pa0, p_old, nblock, ss, bigDone, cs, ce_old, j_lo, j_hi),
        j_hi > val(ce_old[ss]),
        k == prev_pos(p_old.val(j_hi) as int, nblock),
        c1 == ba.val(k) as int,
        val(bigDone[c1]) ==> (p_new == p_old && ce_new == ce_old),
        !val(bigDone[c1]) ==> {
            let wpos = val(ce_old[c1]) as int;
            &&& p_new.wf()
            &&& p_new.base == p_old.base
            &&& p_new.n == p_old.n
            &&& p_new.init(wpos)
            &&& p_new.val(wpos) as int == k
            &&& forall|t: int| #![trigger p_new.m[t]] t != wpos ==> p_new.m[t] == p_old.m[t]
            &&& ini(ce_new[c1]) && val(ce_new[c1]) == wpos - 1
            &&& forall|c: int| 0 <= c < 256 && c != c1 ==> ce_new[c] == ce_old[c]
        },
    ensures
        step2_inv(ba, pa0, p_new, nblock, ss, bigDone, cs, ce_new, j_lo, j_hi - 1),
{
    reveal(step2_inv);
    lemma_step2_bb_elem(ba, pa0, p_old, nblock, ss, bigDone, cs, ce_old, j_lo, j_hi, j_hi);
    if !val(bigDone[c1]) {
        lemma_step2_can_write(ba, pa0, p_old, nblock, ss, bigDone, cs, ce_old, j_lo, j_hi, j_hi, c1);
    }
    let wpos = val(ce_old[c1]) as int;
    if !val(bigDone[c1]) {
        if c1 < ss {
            lemma_bstart_mono(ba, nblock, c1 * 256 + ss + 1, ss * 256);
        } else if c1 > ss {
            lemma_bstart_mono(ba, nblock, (ss + 1) * 256, c1 * 256 + ss);
        }
        assert(!in_scanned(ba, nblock, ss, j_lo, j_hi - 1, wpos));
        assert forall|c: int| 0 <= c < 256 implies !in_written(ba, nblock, ss, cs, ce_old, c, wpos) by {
            if c < c1 {
                lemma_bstart_mono(ba, nblock, c * 256 + ss + 1, c1 * 256 + ss);
            } else if c > c1 {
                lemma_bstart_mono(ba, nblock, c1 * 256 + ss + 1, c * 256 + ss);
            }
        }
    }
    assert forall|t: int|
        #![trigger p_new.m[t]]
        0 <= t < nblock && !(exists|c: int| 0 <= c < 256 && !val(bigDone[c]) && in_written(ba, nblock, ss, cs, ce_new, c, t))
            implies p_new.m[t] == pa0.m[t] by {
        if !val(bigDone[c1]) {
            assert(in_written(ba, nblock, ss, cs, ce_new, c1, wpos));
            assert(t != wpos);
        }
        assert(p_new.m[t] == p_old.m[t]);
        assert forall|c: int| 0 <= c < 256 && !val(bigDone[c]) implies !in_written(ba, nblock, ss, cs, ce_old, c, t) by {
            if in_written(ba, nblock, ss, cs, ce_old, c, t) {
                assert(in_written(ba, nblock, ss, cs, ce_new, c, t));
            }
        }
    }
    assert forall|c: int, t: int|
        #![trigger p_new.m[t], cs[c]]
        0 <= c < 256 && !val(bigDone[c]) && in_written(ba, nblock, ss, cs, ce_new, c, t) implies {
            &&& p_new.init(t)
            &&& (p_new.val(t) as int) < nblock
            &&& bigram(ba, nblock, p_new.val(t) as int) == c * 256 + ss
            &&& exists|m: int| in_scanned(ba, nblock, ss, j_lo, j_hi - 1, m)
                && p_new.val(m) as int == next_pos(p_new.val(t) as int, nblock)
        } by {
        if !val(bigDone[c1]) && c == c1 && t == wpos {
            assert(in_scanned(ba, nblock, ss, j_lo, j_hi - 1, j_hi));
            assert(p_new.m[j_hi] == p_old.m[j_hi]);
            assert(p_new.val(j_hi) as int == next_pos(k, nblock));
        } else {
            assert(in_written(ba, nblock, ss, cs, ce_old, c, t));
            assert(p_new.m[t] == p_old.m[t]);
            assert(p_old.m[t] == p_old.m[t] && cs[c] == cs[c]);
            let m = choose|m: int| in_scanned(ba, nblock, ss, j_lo, j_hi, m)
                && p_old.val(m) as int == next_pos(p_old.val(t) as int, nblock);
            assert(in_scanned(ba, nblock, ss, j_lo, j_hi - 1, m));
            assert(p_new.m[m] == p_old.m[m]);
        }
    }
    assert forall|c: int, t1: int, t2: int|
        #![trigger p_new.m[t1], p_new.m[t2], cs[c]]
        0 <= c < 256 && !val(bigDone[c])
            && in_written(ba, nblock, ss, cs, ce_new, c, t1)
            && in_written(ba, nblock, ss, cs, ce_new, c, t2)
            && t1 != t2 implies p_new.val(t1) != p_new.val(t2) by {
        if !val(bigDone[c1]) && c == c1 && t1 == wpos {
            assert(in_written(ba, nblock, ss, cs, ce_old, c1, t2));
            assert(p_new.m[t2] == p_old.m[t2]);
        } else if !val(bigDone[c1]) && c == c1 && t2 == wpos {
            assert(in_written(ba, nblock, ss, cs, ce_old, c1, t1));
            assert(p_new.m[t1] == p_old.m[t1]);
        } else {
            assert(in_written(ba, nblock, ss, cs, ce_old, c, t1));
            assert(in_written(ba, nblock, ss, cs, ce_old, c, t2));
            assert(p_new.m[t1] == p_old.m[t1] && p_new.m[t2] == p_old.m[t2]);
            assert(p_old.m[t1] == p_old.m[t1] && p_old.m[t2] == p_old.m[t2] && cs[c] == cs[c]);
        }
    }
    assert forall|m: int|
        #![trigger p_new.m[m]]
        in_scanned(ba, nblock, ss, j_lo, j_hi - 1, m) implies {
            let k2 = prev_pos(p_new.val(m) as int, nblock);
            let c2 = ba.val(k2) as int;
            !val(bigDone[c2]) ==> exists|t: int| in_written(ba, nblock, ss, cs, ce_new, c2, t)
                && p_new.val(t) as int == k2
        } by {
        assert(p_new.m[m] == p_old.m[m]);
        if m == j_hi {
            if !val(bigDone[c1]) {
                assert(in_written(ba, nblock, ss, cs, ce_new, c1, wpos) && p_new.val(wpos) as int == k);
            }
        } else {
            assert(in_scanned(ba, nblock, ss, j_lo, j_hi, m));
            assert(p_old.m[m] == p_old.m[m]);
            let k2 = prev_pos(p_old.val(m) as int, nblock);
            let c2 = ba.val(k2) as int;
            if !val(bigDone[c2]) {
                let t = choose|t: int| in_written(ba, nblock, ss, cs, ce_old, c2, t)
                    && p_old.val(t) as int == k2;
                assert(in_written(ba, nblock, ss, cs, ce_new, c2, t));
                assert(p_new.m[t] == p_old.m[t]);
            }
        }
    }
}

proof fn lemma_step2_s_all_len(
    ba: Arr<u8>,
    pa0: Arr<u32>,
    nblock: int,
    ss: int,
)
    requires
        0 <= ss < 256,
        nb_ok(nblock),
        range_ok(pa0, 0, nblock - 1, nblock),
        buckets_ok_pt(ba, pa0, nblock),
    ensures
        Set::range(0, nblock).filter(|p: int| ba.val(p) as int == ss).len()
            == (bstart(ba, nblock, (ss + 1) * 256) - bstart(ba, nblock, ss * 256)) as nat,
{
    let bb_lo = bstart(ba, nblock, ss * 256);
    let bb_hi = bstart(ba, nblock, (ss + 1) * 256);
    lemma_bstart_mono(ba, nblock, 0, ss * 256);
    lemma_bstart_mono(ba, nblock, ss * 256, (ss + 1) * 256);
    lemma_bstart_mono(ba, nblock, (ss + 1) * 256, 65536);
    let bb_idx = Set::range(bb_lo, bb_hi);
    let s_all = Set::range(0, nblock).filter(|p: int| ba.val(p) as int == ss);
    assert forall|t: int| bb_idx.contains(t) implies s_all.contains(pa0.val(t) as int) by {
        assert(pa0.m[t] == pa0.m[t]);
        let b = bigram(ba, nblock, pa0.val(t) as int);
        if b < ss * 256 { lemma_bstart_mono(ba, nblock, b + 1, ss * 256); }
        if b >= (ss + 1) * 256 { lemma_bstart_mono(ba, nblock, (ss + 1) * 256, b); }
    }
    assert forall|t1: int, t2: int| bb_idx.contains(t1) && bb_idx.contains(t2) && t1 != t2 implies pa0.val(t1) as int != pa0.val(t2) as int by {
        assert(pa0.m[t1] == pa0.m[t1] && pa0.m[t2] == pa0.m[t2]);
    }
    lemma_inj_card(bb_idx, s_all, |t: int| pa0.val(t) as int);
    assert forall|p: int| s_all.contains(p) implies exists|t: int| bb_idx.contains(t) && pa0.val(t) as int == p by {
        let t = lemma_bucket_surj(ba, pa0, nblock, p);
        let b = bigram(ba, nblock, p);
        assert(ss * 256 <= b < (ss + 1) * 256);
        lemma_bstart_mono(ba, nblock, ss * 256, b);
        lemma_bstart_mono(ba, nblock, b + 1, (ss + 1) * 256);
        assert(bb_idx.contains(t));
    }
    let s_all_to_bb = |p: int| choose|t: int| bb_idx.contains(t) && pa0.val(t) as int == p;
    lemma_inj_card(s_all, bb_idx, s_all_to_bb);
}

#[verifier::rlimit(80)]
proof fn lemma_step2_all_same_cycle(
    ba: Arr<u8>,
    pa0: Arr<u32>,
    pa: Arr<u32>,
    nblock: int,
    ss: int,
    bigDone: [MaybeUninit<bool>; 256],
    cs: [MaybeUninit<i32>; 256],
    ce: [MaybeUninit<i32>; 256],
)
    requires
        step2_inv(ba, pa0, pa, nblock, ss, bigDone, cs, ce, val(cs[ss]) as int, val(ce[ss]) as int),
        val(cs[ss]) - 1 != val(ce[ss]),
    ensures
        forall|q: int| 0 <= q < nblock ==> ba.val(q) as int == ss,
        val(cs[ss]) == 0 && val(ce[ss]) == nblock - 1,
{
    let j_lo = val(cs[ss]) as int;
    let j_hi = val(ce[ss]) as int;
    let bb_lo = bstart(ba, nblock, ss * 256);
    let bb_mid_lo = bstart(ba, nblock, ss * 256 + ss);
    let bb_mid_hi = bstart(ba, nblock, ss * 256 + ss + 1);
    let bb_hi = bstart(ba, nblock, (ss + 1) * 256);
    assert(0 <= ss < 256 && nb_ok(nblock) && bb_lo <= j_lo <= j_hi < bb_hi
        && bb_mid_lo <= j_lo && j_hi <= bb_mid_hi - 1) by {
        reveal(step2_inv);
    }
    lemma_bstart_mono(ba, nblock, 0, ss * 256);
    lemma_bstart_mono(ba, nblock, ss * 256, ss * 256 + ss);
    lemma_bstart_mono(ba, nblock, ss * 256 + ss, ss * 256 + ss + 1);
    lemma_bstart_mono(ba, nblock, ss * 256 + ss + 1, (ss + 1) * 256);
    lemma_bstart_mono(ba, nblock, (ss + 1) * 256, 65536);

    assert(range_ok(pa0, 0, nblock - 1, nblock) && buckets_ok_pt(ba, pa0, nblock)) by {
        reveal(step2_inv);
    }
    lemma_step2_s_all_len(ba, pa0, nblock, ss);
    let sc_idx = Set::range(bb_lo, j_lo).union(Set::range(j_hi + 1, bb_hi));
    let sc_vals = sc_idx.map(|m: int| pa.val(m) as int);
    let s_all = Set::range(0, nblock).filter(|p: int| ba.val(p) as int == ss);
    assert(Set::range(bb_lo, j_lo).disjoint(Set::range(j_hi + 1, bb_hi)));
    vstd::set_lib::lemma_set_disjoint_lens(Set::range(bb_lo, j_lo), Set::range(j_hi + 1, bb_hi));
    assert forall|m: int| sc_idx.contains(m) implies s_all.contains(pa.val(m) as int) by {
        lemma_step2_bb_elem(ba, pa0, pa, nblock, ss, bigDone, cs, ce, j_lo, j_hi, m);
    }
    assert forall|m1: int, m2: int| sc_idx.contains(m1) && sc_idx.contains(m2) && m1 != m2 implies pa.val(m1) as int != pa.val(m2) as int by {
        lemma_step2_bb_distinct(ba, pa0, pa, nblock, ss, bigDone, cs, ce, j_lo, j_hi, m1, m2);
    }
    assert(sc_vals.subset_of(s_all));
    lemma_inj_card(sc_idx, sc_vals, |m: int| pa.val(m) as int);
    let sc_vals_to_idx = |p: int| choose|m: int| sc_idx.contains(m) && pa.val(m) as int == p;
    lemma_inj_card(sc_vals, sc_idx, sc_vals_to_idx);

    let u_set = s_all.difference(sc_vals);
    assert(s_all =~= sc_vals.union(u_set));
    assert(sc_vals.disjoint(u_set));
    vstd::set_lib::lemma_set_disjoint_lens(sc_vals, u_set);
    assert(u_set.len() > 0);
    let p0 = u_set.choose();
    assert(u_set.contains(p0));
    assert(0 <= p0 < nblock);

    assert forall|p: int| 0 <= p < nblock && u_set.contains(p) implies u_set.contains(next_pos(p, nblock)) by {
        let np = next_pos(p, nblock);
        let b = bigram(ba, nblock, p);
        if ba.val(np) as int != ss {
            let t = lemma_bucket_surj(ba, pa0, nblock, p);
            if (ba.val(np) as int) < ss {
                lemma_bstart_mono(ba, nblock, ss * 256, b);
                lemma_bstart_mono(ba, nblock, b + 1, ss * 256 + ss);
            } else {
                lemma_bstart_mono(ba, nblock, ss * 256 + ss + 1, b);
                lemma_bstart_mono(ba, nblock, b + 1, (ss + 1) * 256);
            }
            assert forall|c: int| 0 <= c < 256 implies !in_written(ba, nblock, ss, cs, ce, c, t) by {
                reveal(step2_inv);
                if c < ss { lemma_bstart_mono(ba, nblock, c * 256 + ss + 1, ss * 256); }
                else if c > ss { lemma_bstart_mono(ba, nblock, (ss + 1) * 256, c * 256 + ss); }
            }
            assert(pa.m[t] == pa0.m[t]) by {
                reveal(step2_inv);
            }
            assert(sc_idx.contains(t));
            assert(sc_vals.contains(p));
            assert(false);
        }
        assert(s_all.contains(np));
        if sc_vals.contains(np) {
            let m = choose|m: int| sc_idx.contains(m) && pa.val(m) as int == np;
            assert(in_scanned(ba, nblock, ss, j_lo, j_hi, m));
            assert(prev_pos(np, nblock) == p);
            assert(exists|t: int| in_written(ba, nblock, ss, cs, ce, ss, t) && pa.val(t) as int == p) by {
                reveal(step2_inv);
                assert(pa.m[m] == pa.m[m]);
            }
            let t = choose|t: int| in_written(ba, nblock, ss, cs, ce, ss, t) && pa.val(t) as int == p;
            assert(sc_idx.contains(t));
            assert(sc_vals.contains(p));
            assert(false);
        }
    }
    assert forall|q: int| 0 <= q < nblock implies ba.val(q) as int == ss by {
        lemma_cycle_all(nblock, u_set, p0, q);
        assert(u_set.contains(q));
    }
    lemma_all_same_bstart(ba, nblock, ss);
    assert(sc_vals =~= Set::empty()) by {
        assert forall|p: int| !sc_vals.contains(p) by {
            if sc_vals.contains(p) {
                lemma_cycle_all(nblock, u_set, p0, p);
            }
        }
    }
    assert(sc_idx.len() == 0);
}

proof fn lemma_step2_finish_all_same(
    ba: Arr<u8>,
    pa0: Arr<u32>,
    pa: Arr<u32>,
    nblock: int,
    ss: int,
    bigDone: [MaybeUninit<bool>; 256],
    cs: [MaybeUninit<i32>; 256],
    ce: [MaybeUninit<i32>; 256],
)
    requires
        step2_inv(ba, pa0, pa, nblock, ss, bigDone, cs, ce, val(cs[ss]) as int, val(ce[ss]) as int),
        val(cs[ss]) - 1 != val(ce[ss]),
    ensures
        val(cs[ss]) == 0 && val(ce[ss]) == nblock - 1,
        range_ok(pa, 0, nblock - 1, nblock),
        buckets_ok_pt(ba, pa, nblock),
{
    lemma_step2_all_same_cycle(ba, pa0, pa, nblock, ss, bigDone, cs, ce);
    reveal(step2_inv);
    lemma_all_same_bstart(ba, nblock, ss);
    assert forall|t: int| #![trigger pa.m[t]] 0 <= t < nblock implies pa.m[t] == pa0.m[t] by {
        assert forall|c: int| 0 <= c < 256 implies !in_written(ba, nblock, ss, cs, ce, c, t) by {
            if c < ss {
                lemma_bstart_mono(ba, nblock, 0, c * 256 + ss);
                lemma_bstart_mono(ba, nblock, c * 256 + ss + 1, ss * 256 + ss);
            } else if c > ss {
                lemma_bstart_mono(ba, nblock, ss * 256 + ss + 1, c * 256 + ss);
                lemma_bstart_mono(ba, nblock, c * 256 + ss + 1, 65536);
            }
        }
    }
    assert forall|t: int| #![trigger pa.m[t]] 0 <= t < nblock implies pa.init(t) && (pa.val(t) as int) < nblock by {
        assert(pa0.m[t] == pa0.m[t]);
    }
    assert forall|t1: int, t2: int|
        #![trigger pa.m[t1], pa.m[t2]]
        0 <= t1 < nblock && 0 <= t2 < nblock && t1 != t2 implies pa.val(t1) != pa.val(t2) by {
        assert(pa0.m[t1] == pa0.m[t1] && pa0.m[t2] == pa0.m[t2]);
    }
}

#[verifier::rlimit(80)]
proof fn lemma_step2_full_closed(
    ba: Arr<u8>,
    pa0: Arr<u32>,
    pa: Arr<u32>,
    nblock: int,
    ss: int,
    bigDone: [MaybeUninit<bool>; 256],
    cs: [MaybeUninit<i32>; 256],
    ce: [MaybeUninit<i32>; 256],
)
    requires
        step2_inv(ba, pa0, pa, nblock, ss, bigDone, cs, ce, val(cs[ss]) as int, val(ce[ss]) as int),
        val(cs[ss]) - 1 == val(ce[ss]),
    ensures
        forall|c: int| #![trigger cs[c]] 0 <= c < 256 && !val(bigDone[c]) ==> val(cs[c]) - 1 == val(ce[c]),
{
    let j_lo = val(cs[ss]) as int;
    let j_hi = val(ce[ss]) as int;
    let bb_lo = bstart(ba, nblock, ss * 256);
    let bb_hi = bstart(ba, nblock, (ss + 1) * 256);
    assert(0 <= ss < 256 && nb_ok(nblock) && range_ok(pa0, 0, nblock - 1, nblock) && buckets_ok_pt(ba, pa0, nblock)
        && bb_lo <= j_lo && j_hi <= bb_hi - 1) by {
        reveal(step2_inv);
    }
    lemma_bstart_mono(ba, nblock, 0, ss * 256);
    lemma_bstart_mono(ba, nblock, ss * 256, (ss + 1) * 256);
    lemma_bstart_mono(ba, nblock, (ss + 1) * 256, 65536);
    lemma_step2_s_all_len(ba, pa0, nblock, ss);

    let sc_idx = Set::range(bb_lo, j_lo).union(Set::range(j_hi + 1, bb_hi));
    let s_all = Set::range(0, nblock).filter(|p: int| ba.val(p) as int == ss);
    assert(Set::range(bb_lo, j_lo).disjoint(Set::range(j_hi + 1, bb_hi)));
    vstd::set_lib::lemma_set_disjoint_lens(Set::range(bb_lo, j_lo), Set::range(j_hi + 1, bb_hi));
    assert forall|m: int| sc_idx.contains(m) implies s_all.contains(pa.val(m) as int) by {
        lemma_step2_bb_elem(ba, pa0, pa, nblock, ss, bigDone, cs, ce, j_lo, j_hi, m);
    }
    assert forall|m1: int, m2: int| sc_idx.contains(m1) && sc_idx.contains(m2) && m1 != m2 implies pa.val(m1) as int != pa.val(m2) as int by {
        lemma_step2_bb_distinct(ba, pa0, pa, nblock, ss, bigDone, cs, ce, j_lo, j_hi, m1, m2);
    }

    assert forall|c: int| #![trigger cs[c]] 0 <= c < 256 && !val(bigDone[c]) implies val(cs[c]) - 1 == val(ce[c]) by {
        let lo = bstart(ba, nblock, c * 256 + ss);
        let hi = bstart(ba, nblock, c * 256 + ss + 1);
        let target = Set::range(0, nblock).filter(|k: int| bigram(ba, nblock, k) == c * 256 + ss);
        lemma_cnt_from_eq_set_len(ba, nblock, 0, c * 256 + ss);
        let w_lo = Set::range(lo, val(cs[c]) as int);
        let w_hi = Set::range(val(ce[c]) as int + 1, hi);
        let w_all = w_lo.union(w_hi);
        assert(lo <= val(cs[c]) <= val(ce[c]) + 1 <= hi) by {
            reveal(step2_inv);
        }
        assert(w_lo.disjoint(w_hi));
        vstd::set_lib::lemma_set_disjoint_lens(w_lo, w_hi);
        assert forall|k: int| target.contains(k) implies exists|t: int| w_all.contains(t) && pa.val(t) as int == k by {
            let np = next_pos(k, nblock);
            assert(s_all.contains(np));
            let m = lemma_inj_surj(sc_idx, s_all, |m: int| pa.val(m) as int, np);
            assert(in_scanned(ba, nblock, ss, j_lo, j_hi, m));
            assert(prev_pos(np, nblock) == k);
            assert(exists|t: int| in_written(ba, nblock, ss, cs, ce, c, t) && pa.val(t) as int == k) by {
                reveal(step2_inv);
                assert(pa.m[m] == pa.m[m]);
            }
            let t = choose|t: int| in_written(ba, nblock, ss, cs, ce, c, t) && pa.val(t) as int == k;
            assert(w_all.contains(t));
        }
        let f = |k: int| choose|t: int| w_all.contains(t) && pa.val(t) as int == k;
        lemma_inj_card(target, w_all, f);
    }
}

#[verifier::rlimit(80)]
proof fn lemma_step2_finish_full(
    ba: Arr<u8>,
    pa0: Arr<u32>,
    pa: Arr<u32>,
    nblock: int,
    ss: int,
    bigDone: [MaybeUninit<bool>; 256],
    cs: [MaybeUninit<i32>; 256],
    ce: [MaybeUninit<i32>; 256],
)
    requires
        step2_inv(ba, pa0, pa, nblock, ss, bigDone, cs, ce, val(cs[ss]) as int, val(ce[ss]) as int),
        val(cs[ss]) - 1 == val(ce[ss]),
    ensures
        range_ok(pa, 0, nblock - 1, nblock),
        buckets_ok_pt(ba, pa, nblock),
{
    lemma_step2_full_closed(ba, pa0, pa, nblock, ss, bigDone, cs, ce);
    assert forall|t: int| #![trigger pa.m[t]] 0 <= t < nblock implies {
        &&& pa.init(t)
        &&& (pa.val(t) as int) < nblock
        &&& bstart(ba, nblock, bigram(ba, nblock, pa.val(t) as int)) <= t
            < bstart(ba, nblock, bigram(ba, nblock, pa.val(t) as int) + 1)
    } by {
        reveal(step2_inv);
        if exists|c: int| 0 <= c < 256 && !val(bigDone[c]) && in_written(ba, nblock, ss, cs, ce, c, t) {
            let c = choose|c: int| 0 <= c < 256 && !val(bigDone[c]) && in_written(ba, nblock, ss, cs, ce, c, t);
            assert(pa.m[t] == pa.m[t] && cs[c] == cs[c]);
        } else {
            assert(pa.m[t] == pa0.m[t]);
            assert(pa0.m[t] == pa0.m[t]);
        }
    }
    assert forall|t1: int, t2: int|
        #![trigger pa.m[t1], pa.m[t2]]
        0 <= t1 < nblock && 0 <= t2 < nblock && t1 != t2 implies pa.val(t1) != pa.val(t2) by {
        assert(pa.m[t1] == pa.m[t1] && pa.m[t2] == pa.m[t2]);
        let b1 = bigram(ba, nblock, pa.val(t1) as int);
        let b2 = bigram(ba, nblock, pa.val(t2) as int);
        if b1 == b2 {
            let c = ba.val(pa.val(t1) as int) as int;
            let r = ba.val(next_pos(pa.val(t1) as int, nblock)) as int;
            assert(0 <= c < 256 && 0 <= r < 256 && b1 == c * 256 + r);
            if r == ss && !val(bigDone[c]) {
                reveal(step2_inv);
                assert(cs[c] == cs[c]);
                assert(val(cs[c]) - 1 == val(ce[c]));
                assert(in_written(ba, nblock, ss, cs, ce, c, t1));
                assert(in_written(ba, nblock, ss, cs, ce, c, t2));
            } else {
                assert forall|c2: int| 0 <= c2 < 256 && !val(bigDone[c2]) implies !in_written(ba, nblock, ss, cs, ce, c2, t1) && !in_written(ba, nblock, ss, cs, ce, c2, t2) by {
                    assert(0 <= ss < 256) by { reveal(step2_inv); }
                    assert(c2 * 256 + ss != b1) by {
                        if c2 * 256 + ss == b1 {
                            assert(c2 == c && ss == r);
                        }
                    }
                    reveal(step2_inv);
                    assert(cs[c2] == cs[c2]);
                    if c2 * 256 + ss < b1 {
                        lemma_bstart_mono(ba, nblock, c2 * 256 + ss + 1, b1);
                    } else {
                        lemma_bstart_mono(ba, nblock, b1 + 1, c2 * 256 + ss);
                    }
                }
                reveal(step2_inv);
                assert(pa.m[t1] == pa0.m[t1] && pa.m[t2] == pa0.m[t2]);
                assert(pa0.m[t1] == pa0.m[t1] && pa0.m[t2] == pa0.m[t2]);
            }
        }
    }
}

/// After Loop 2a and Loop 2b finish (j_lo == cs[ss] and j_hi == ce[ss]):
/// proves AssertH(1007) AND that range_ok and buckets_ok_pt are preserved!
pub proof fn lemma_step2_finish(
    ba: Arr<u8>,
    pa0: Arr<u32>,
    pa: Arr<u32>,
    nblock: int,
    ss: int,
    bigDone: [MaybeUninit<bool>; 256],
    cs: [MaybeUninit<i32>; 256],
    ce: [MaybeUninit<i32>; 256],
)
    requires
        step2_inv(ba, pa0, pa, nblock, ss, bigDone, cs, ce, val(cs[ss]) as int, val(ce[ss]) as int),
    ensures
        (val(cs[ss]) - 1 == val(ce[ss])) || (val(cs[ss]) == 0 && val(ce[ss]) == nblock - 1),
        range_ok(pa, 0, nblock - 1, nblock),
        buckets_ok_pt(ba, pa, nblock),
{
    if val(cs[ss]) - 1 != val(ce[ss]) {
        lemma_step2_finish_all_same(ba, pa0, pa, nblock, ss, bigDone, cs, ce);
    } else {
        lemma_step2_finish_full(ba, pa0, pa, nblock, ss, bigDone, cs, ce);
    }
}

pub proof fn lemma_cnt_from_frame(ba1: Arr<u8>, ba2: Arr<u8>, nblock: int, lo: int, b: int)
    requires
        0 <= lo <= nblock,
        forall|k: int| 0 <= k < nblock ==> ba1.m[k] == ba2.m[k],
    ensures
        cnt_from(ba1, nblock, lo, b) == cnt_from(ba2, nblock, lo, b),
    decreases nblock - lo,
{
    if lo < nblock {
        lemma_cnt_from_frame(ba1, ba2, nblock, lo + 1, b);
    }
}

pub proof fn lemma_bstart_frame(ba1: Arr<u8>, ba2: Arr<u8>, nblock: int, hi_b: int)
    requires
        0 <= hi_b <= 65536,
        0 <= nblock,
        forall|k: int| 0 <= k < nblock ==> ba1.m[k] == ba2.m[k],
    ensures
        bstart(ba1, nblock, hi_b) == bstart(ba2, nblock, hi_b),
    decreases hi_b,
{
    if hi_b > 0 {
        lemma_bstart_frame(ba1, ba2, nblock, hi_b - 1);
        lemma_cnt_from_frame(ba1, ba2, nblock, 0, hi_b - 1);
    }
}

/// Sum of bucket sizes for all buckets b in [0, hi_b) whose SETMASK bit is set in fa.
pub open spec fn marked_sum(fa: Arr<u32>, ba: Arr<u8>, nblock: int, hi_b: int) -> int
    decreases (if hi_b > 0 { hi_b } else { 0 }),
{
    if hi_b <= 0 {
        0
    } else {
        marked_sum(fa, ba, nblock, hi_b - 1)
            + if (fa.val(hi_b - 1) & SETMASK) != 0 {
            cnt_from(ba, nblock, 0, hi_b - 1)
        } else {
            0int
        }
    }
}

pub proof fn lemma_marked_sum_zero(fa: Arr<u32>, ba: Arr<u8>, nblock: int, hi_b: int)
    requires
        0 <= hi_b <= 65536,
        forall|b: int| 0 <= b < hi_b ==> (fa.val(b) & SETMASK) == 0,
    ensures
        marked_sum(fa, ba, nblock, hi_b) == 0,
    decreases hi_b,
{
    if hi_b > 0 {
        lemma_marked_sum_zero(fa, ba, nblock, hi_b - 1);
    }
}

pub proof fn lemma_marked_sum_bound(fa: Arr<u32>, ba: Arr<u8>, nblock: int, hi_b: int)
    requires
        0 <= hi_b <= 65536,
        0 <= nblock,
    ensures
        0 <= marked_sum(fa, ba, nblock, hi_b) <= bstart(ba, nblock, hi_b),
    decreases hi_b,
{
    if hi_b > 0 {
        lemma_marked_sum_bound(fa, ba, nblock, hi_b - 1);
        lemma_cnt_from_bounds(ba, nblock, 0, hi_b - 1);
    }
}

pub proof fn lemma_marked_sum_set(
    fa1: Arr<u32>,
    fa2: Arr<u32>,
    ba: Arr<u8>,
    nblock: int,
    sb: int,
    hi_b: int,
)
    requires
        0 <= sb < 65536,
        0 <= hi_b <= 65536,
        forall|b: int| 0 <= b < 65536 && b != sb ==> fa2.m[b] == fa1.m[b],
        (fa2.val(sb) & SETMASK) != 0,
    ensures
        hi_b <= sb ==> marked_sum(fa2, ba, nblock, hi_b) == marked_sum(fa1, ba, nblock, hi_b),
        hi_b > sb && (fa1.val(sb) & SETMASK) != 0 ==> marked_sum(fa2, ba, nblock, hi_b) == marked_sum(fa1, ba, nblock, hi_b),
        hi_b > sb && (fa1.val(sb) & SETMASK) == 0 ==> marked_sum(fa2, ba, nblock, hi_b) == marked_sum(fa1, ba, nblock, hi_b) + cnt_from(ba, nblock, 0, sb),
    decreases hi_b,
{
    if hi_b > 0 {
        lemma_marked_sum_set(fa1, fa2, ba, nblock, sb, hi_b - 1);
        if hi_b - 1 != sb {
            assert(fa2.m[hi_b - 1] == fa1.m[hi_b - 1]);
        }
    }
}

} // verus!
