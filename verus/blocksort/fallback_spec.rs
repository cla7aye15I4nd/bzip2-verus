// Ghost vocabulary for fallbackSort / fallbackQSort3 / fallbackSimpleSort and
// BZ2_blockSort: permutations with inverse, counting sort of the first byte,
// bhtab bit lemmas, and quicksort stack depth & termination measures.
// Spec functions and proof lemmas only; nothing here runs.
use crate::arr::*;
use crate::spec::*;
use vstd::prelude::*;
use vstd::raw_ptr::*;
use vstd::set_lib::*;

verus! {

broadcast use {
    vstd::raw_ptr::group_raw_ptr_axioms,
    vstd::set_lib::range_set_properties,
};

// ---------------------------------------------------------------------------
// Permutations
// ---------------------------------------------------------------------------

/// fmap[0 .. nb) is a permutation of 0 .. nb-1, and inv is its inverse.
pub open spec fn perm(a: Arr<u32>, inv: Seq<int>, nb: int) -> bool {
    &&& inv.len() == nb
    &&& nb <= a.n
    &&& forall|i: int|
        #![trigger a.m[i]]
        0 <= i < nb ==> a.init(i) && (a.val(i) as int) < nb && inv[a.val(i) as int] == i
    &&& forall|x: int| #![trigger inv[x]] 0 <= x < nb ==> 0 <= inv[x] < nb && a.val(inv[x]) as int == x
}

/// The value at position i when position h is read as t: the insertion sort
/// holds the value of one cell in a local (`tmp`) while it shifts the others.
pub open spec fn hv(a: Arr<u32>, h: int, t: int, i: int) -> int {
    if i == h {
        t
    } else {
        a.val(i) as int
    }
}

/// `perm` of fmap with position h read as t.
pub open spec fn permh(a: Arr<u32>, inv: Seq<int>, nb: int, h: int, t: int) -> bool {
    &&& inv.len() == nb
    &&& nb <= a.n
    &&& forall|i: int|
        #![trigger hv(a, h, t, i)]
        0 <= i < nb ==> a.init(i) && 0 <= hv(a, h, t, i) < nb && inv[hv(a, h, t, i)] == i
    &&& forall|x: int| #![trigger inv[x]] 0 <= x < nb ==> 0 <= inv[x] < nb && hv(a, h, t, inv[x]) == x
}

/// The cells [0, n) other than [lo, hi] are the same in a and b.
pub open spec fn fb_same_outside(a: Arr<u32>, b: Arr<u32>, lo: int, hi: int) -> bool {
    forall|k: int| #![trigger b.m[k]] 0 <= k < a.n && !(lo <= k <= hi) ==> b.m[k] == a.m[k]
}

pub proof fn lemma_perm_to_h(a: Arr<u32>, inv: Seq<int>, nb: int, h: int)
    requires
        perm(a, inv, nb),
        0 <= h < nb,
    ensures
        permh(a, inv, nb, h, a.val(h) as int),
{
    let t = a.val(h) as int;
    assert forall|i: int| 0 <= i < nb implies #[trigger] hv(a, h, t, i) == a.val(i) as int by {}
    assert forall|x: int| 0 <= x < nb implies 0 <= inv[x] < nb && #[trigger] hv(a, h, t, inv[x])
        == x by {
        assert(hv(a, h, t, inv[x]) == a.val(inv[x]) as int);
    }
}

/// The hole h is filled with t: the permutation is whole again.
pub proof fn lemma_h_to_perm(a: Arr<u32>, b: Arr<u32>, inv: Seq<int>, nb: int, h: int, t: int)
    requires
        permh(a, inv, nb, h, t),
        0 <= h < nb,
        b.n == a.n,
        b.init(h),
        b.val(h) as int == t,
        forall|k: int| 0 <= k < a.n && k != h ==> #[trigger] b.m[k] == a.m[k],
    ensures
        perm(b, inv, nb),
{
    assert forall|i: int| 0 <= i < nb implies #[trigger] b.m[i] == b.m[i] && b.init(i) && (b.val(
        i,
    ) as int) < nb && inv[b.val(i) as int] == i by {
        assert(hv(a, h, t, i) == b.val(i) as int);
    }
    assert forall|x: int| 0 <= x < nb implies 0 <= #[trigger] inv[x] < nb && b.val(inv[x]) as int
        == x by {
        assert(hv(a, h, t, inv[x]) == x);
        assert(hv(a, h, t, inv[x]) == b.val(inv[x]) as int);
    }
}

/// `fmap[h] = fmap[q]` while position h is the hole holding t: the hole moves to q.
pub proof fn lemma_shift(a: Arr<u32>, b: Arr<u32>, inv: Seq<int>, nb: int, h: int, q: int, t: int)
    requires
        permh(a, inv, nb, h, t),
        0 <= h < nb,
        0 <= q < nb,
        q != h,
        b.n == a.n,
        b.init(h),
        b.val(h) == a.val(q),
        forall|k: int| 0 <= k < a.n && k != h ==> #[trigger] b.m[k] == a.m[k],
    ensures
        permh(b, inv.update(a.val(q) as int, h).update(t, q), nb, q, t),
{
    let vq = a.val(q) as int;
    assert(hv(a, h, t, q) == vq);
    assert(hv(a, h, t, h) == t);
    assert(inv[vq] == q && inv[t] == h && vq != t);
    let inv2 = inv.update(vq, h).update(t, q);
    assert forall|i: int| 0 <= i < nb implies b.init(i) && 0 <= #[trigger] hv(b, q, t, i) < nb
        && inv2[hv(b, q, t, i)] == i by {
        if i == q {
            assert(hv(b, q, t, q) == t);
            assert(inv2[t] == q);
        } else if i == h {
            assert(hv(b, q, t, h) == vq);
            assert(inv2[vq] == h);
        } else {
            assert(b.m[i] == a.m[i]);
            let vi = hv(a, h, t, i);
            assert(hv(b, q, t, i) == vi);
            assert(inv[vi] == i);
            assert(vi != t && vi != vq);
            assert(inv2[vi] == i);
        }
    }
    assert forall|x: int| 0 <= x < nb implies 0 <= #[trigger] inv2[x] < nb && hv(b, q, t, inv2[x])
        == x by {
        if x == t {
            assert(inv2[t] == q);
            assert(hv(b, q, t, q) == t);
        } else if x == vq {
            assert(inv2[vq] == h);
            assert(hv(b, q, t, h) == vq);
        } else {
            let p = inv[x];
            assert(hv(a, h, t, p) == x);
            assert(p != q && p != h);
            assert(b.m[p] == a.m[p]);
            assert(inv2[x] == p);
            assert(hv(b, q, t, p) == x);
        }
    }
}

/// fmap[p] and fmap[q] were swapped.
pub open spec fn swapped(a: Arr<u32>, b: Arr<u32>, p: int, q: int) -> bool {
    &&& b.n == a.n
    &&& b.init(p)
    &&& b.init(q)
    &&& b.val(p) == a.val(q)
    &&& b.val(q) == a.val(p)
    &&& forall|k: int| 0 <= k < a.n && k != p && k != q ==> #[trigger] b.m[k] == a.m[k]
}

pub open spec fn swap_inv(a: Arr<u32>, inv: Seq<int>, p: int, q: int) -> Seq<int> {
    inv.update(a.val(p) as int, q).update(a.val(q) as int, p)
}

pub proof fn lemma_swap(a: Arr<u32>, b: Arr<u32>, inv: Seq<int>, nb: int, p: int, q: int)
    requires
        perm(a, inv, nb),
        0 <= p < nb,
        0 <= q < nb,
        swapped(a, b, p, q),
    ensures
        perm(b, swap_inv(a, inv, p, q), nb),
        forall|x: int|
            0 <= x < nb && x != a.val(p) && x != a.val(q) ==> #[trigger] swap_inv(a, inv, p, q)[x]
                == inv[x],
{
    let inv2 = swap_inv(a, inv, p, q);
    let vp = a.val(p) as int;
    let vq = a.val(q) as int;
    assert(inv[vp] == p && inv[vq] == q);
    assert forall|i: int| 0 <= i < nb implies #[trigger] b.m[i] == b.m[i] && b.init(i) && (b.val(
        i,
    ) as int) < nb && inv2[b.val(i) as int] == i by {
        if i == p {
        } else if i == q {
        } else {
            assert(b.m[i] == a.m[i]);
        }
    }
    assert forall|x: int| 0 <= x < nb implies 0 <= #[trigger] inv2[x] < nb && b.val(inv2[x]) as int
        == x by {
        if x == vq {
        } else if x == vp {
        } else {
            let k = inv[x];
            assert(a.val(k) as int == x);
            assert(k != p && k != q);
            assert(b.m[k] == a.m[k]);
        }
    }
}

/// A sort of the range [lo, hi] keeps the set of values of the range.
pub proof fn lemma_stay(a: Arr<u32>, inv: Seq<int>, b: Arr<u32>, inv2: Seq<int>, nb: int, lo: int, hi: int)
    requires
        perm(a, inv, nb),
        perm(b, inv2, nb),
        b.n == a.n,
        fb_same_outside(a, b, lo, hi),
    ensures
        forall|x: int|
            0 <= x < nb ==> ((lo <= #[trigger] inv2[x] <= hi) <==> (lo <= inv[x] <= hi)),
{
    assert forall|x: int| 0 <= x < nb implies ((lo <= #[trigger] inv2[x] <= hi) <==> (lo <= inv[x]
        <= hi)) by {
        let p2 = inv2[x];
        let p1 = inv[x];
        if !(lo <= p2 <= hi) {
            assert(b.m[p2] == a.m[p2]);
            assert(inv[a.val(p2) as int] == p2);
        }
        if !(lo <= p1 <= hi) {
            assert(b.m[p1] == a.m[p1]);
            assert(inv2[b.val(p1) as int] == p1);
        }
    }
}

/// perm implies range_ok on [0, nb-1].
pub proof fn lemma_perm_to_range_ok(a: Arr<u32>, inv: Seq<int>, nb: int)
    requires
        perm(a, inv, nb),
        nb >= 1,
    ensures
        range_ok(a, 0, nb - 1, nb),
        exists|k: int| 0 <= k < nb && #[trigger] a.val(k) == 0u32,
{
    assert forall|k1: int, k2: int|
        0 <= k1 <= nb - 1 && 0 <= k2 <= nb - 1 && k1 != k2 implies #[trigger] a.m[k1].value()
        != #[trigger] a.m[k2].value() by {
        assert(inv[a.val(k1) as int] == k1);
        assert(inv[a.val(k2) as int] == k2);
    }
    assert(0 <= inv[0] < nb && a.val(inv[0]) == 0u32);
}

/// Any injective map from [0, nb) into [0, nb) is surjective (pigeonhole).
pub proof fn lemma_range_ok_surj(a: Arr<u32>, nb: int, v: int)
    requires
        nb >= 1,
        0 <= v < nb,
        range_ok(a, 0, nb - 1, nb),
    ensures
        exists|k: int| 0 <= k < nb && #[trigger] a.val(k) as int == v,
{
    let dom = Set::range(0, nb);
    let f = |k: int| a.val(k) as int;
    let img = dom.map(f);
    assert(dom.len() == nb);
    assert(img.subset_of(dom)) by {
        assert forall|y: int| #[trigger] img.contains(y) implies dom.contains(y) by {
            let k = choose|k: int| dom.contains(k) && f(k) == y;
            assert(0 <= k < nb);
            assert(a.init(k) && (a.val(k) as int) < nb);
        }
    }
    vstd::set_lib::lemma_map_size(dom, img, f);
    assert(img.len() == dom.len());
    vstd::set_lib::lemma_len_subset(img, dom);
    if !img.contains(v) {
        assert(img.subset_of(dom.remove(v)));
        vstd::set_lib::lemma_len_subset(img, dom.remove(v));
        assert(false);
    }
    assert(img.contains(v));
    let k = choose|k: int| dom.contains(k) && f(k) == v;
    assert(0 <= k < nb && a.val(k) as int == v);
}

// ---------------------------------------------------------------------------
// The counting sort of the first byte (fallbackSort, blocksort.c:241-254)
// ---------------------------------------------------------------------------

/// The number of k < i with s[k] == c.
pub open spec fn cnt(s: Seq<u8>, c: int, i: int) -> int
    decreases i,
{
    if i <= 0 {
        0
    } else {
        cnt(s, c, i - 1) + if s[i - 1] as int == c {
            1int
        } else {
            0
        }
    }
}

/// The number of k < i with s[k] < c.
pub open spec fn cum(s: Seq<u8>, i: int, c: int) -> int
    decreases c,
{
    if c <= 0 {
        0
    } else {
        cum(s, i, c - 1) + cnt(s, c - 1, i)
    }
}

/// The byte whose bucket [cum(c), cum(c+1)) holds position k, searched from c.
pub open spec fn bkt(s: Seq<u8>, k: int, c: int) -> int
    decreases 256 - c,
{
    if c >= 255 || k < cum(s, s.len() as int, c + 1) {
        c
    } else {
        bkt(s, k, c + 1)
    }
}

/// The bucket of position k after the counting sort: the first byte of the suffix there.
pub open spec fn bk(s: Seq<u8>, k: int) -> int {
    bkt(s, k, 0)
}

/// Where the counting sort puts i (blocksort.c:249-254 fill each bucket from its end).
pub open spec fn pos(s: Seq<u8>, i: int) -> int {
    cum(s, s.len() as int, s[i] as int + 1) - 1 - cnt(s, s[i] as int, i)
}

pub proof fn lemma_cnt_step(s: Seq<u8>, c: int, i: int)
    requires
        0 <= i,
    ensures
        cnt(s, c, i + 1) == cnt(s, c, i) + if s[i] as int == c {
            1int
        } else {
            0
        },
{
}

pub proof fn lemma_cnt_bounds(s: Seq<u8>, c: int, i: int)
    requires
        0 <= i,
    ensures
        0 <= cnt(s, c, i) <= i,
    decreases i,
{
    if i > 0 {
        lemma_cnt_bounds(s, c, i - 1);
    }
}

pub proof fn lemma_cnt_mono(s: Seq<u8>, c: int, i: int, j: int)
    requires
        0 <= i <= j,
    ensures
        cnt(s, c, i) <= cnt(s, c, j),
    decreases j - i,
{
    if i < j {
        lemma_cnt_mono(s, c, i, j - 1);
    }
}

/// An occurrence of c at a, before b, counts.
pub proof fn lemma_cnt_strict(s: Seq<u8>, c: int, a: int, b: int)
    requires
        0 <= a < b,
        s[a] as int == c,
    ensures
        cnt(s, c, a) + 1 <= cnt(s, c, b),
{
    lemma_cnt_mono(s, c, a + 1, b);
}

/// Find the r-th occurrence of c in s[0..n).
pub proof fn lemma_find_occ(s: Seq<u8>, c: int, n: int, r: int) -> (t: int)
    requires
        0 <= n <= s.len(),
        0 <= r < cnt(s, c, n),
    ensures
        0 <= t < n,
        s[t] as int == c,
        cnt(s, c, t) == r,
    decreases n,
{
    if s[n - 1] as int == c {
        if cnt(s, c, n - 1) == r {
            n - 1
        } else {
            lemma_find_occ(s, c, n - 1, r)
        }
    } else {
        lemma_find_occ(s, c, n - 1, r)
    }
}

pub proof fn lemma_cnt_256(s: Seq<u8>, i: int)
    requires
        0 <= i,
    ensures
        cnt(s, 256, i) == 0,
    decreases i,
{
    if i > 0 {
        lemma_cnt_256(s, i - 1);
    }
}

pub proof fn lemma_cum_zero(s: Seq<u8>, c: int)
    requires
        0 <= c,
    ensures
        cum(s, 0, c) == 0,
    decreases c,
{
    if c > 0 {
        lemma_cum_zero(s, c - 1);
    }
}

pub proof fn lemma_cum_step(s: Seq<u8>, i: int, c: int)
    requires
        0 <= i,
        0 <= c,
    ensures
        cum(s, i + 1, c) == cum(s, i, c) + if (s[i] as int) < c {
            1int
        } else {
            0
        },
    decreases c,
{
    if c > 0 {
        lemma_cum_step(s, i, c - 1);
    }
}

/// Every byte is below 256: the buckets of the 256 bytes cover [0, i).
pub proof fn lemma_cum_total(s: Seq<u8>, i: int)
    requires
        0 <= i,
    ensures
        cum(s, i, 256) == i,
    decreases i,
{
    if i == 0 {
        lemma_cum_zero(s, 256);
    } else {
        lemma_cum_total(s, i - 1);
        lemma_cum_step(s, i - 1, 256);
    }
}

pub proof fn lemma_cum_mono(s: Seq<u8>, i: int, c1: int, c2: int)
    requires
        0 <= i,
        0 <= c1 <= c2,
    ensures
        cum(s, i, c1) <= cum(s, i, c2),
    decreases c2 - c1,
{
    if c1 < c2 {
        lemma_cum_mono(s, i, c1, c2 - 1);
        lemma_cnt_bounds(s, c2 - 1, i);
    }
}

/// The bucket bounds: 0 <= cum(c) <= n for c <= 257.
pub proof fn lemma_cum_bounds(s: Seq<u8>, c: int)
    requires
        0 <= c <= 257,
    ensures
        0 <= cum(s, s.len() as int, c) <= s.len(),
        cum(s, s.len() as int, 256) == s.len(),
        cum(s, s.len() as int, 257) == s.len(),
{
    let n = s.len() as int;
    lemma_cum_total(s, n);
    lemma_cnt_256(s, n);
    lemma_cum_mono(s, n, 0, c);
    lemma_cum_mono(s, n, c, 257);
}

proof fn lemma_bkt(s: Seq<u8>, k: int, c: int)
    requires
        0 <= c <= 255,
        cum(s, s.len() as int, c) <= k < s.len(),
    ensures
        c <= bkt(s, k, c) <= 255,
        cum(s, s.len() as int, bkt(s, k, c)) <= k < cum(s, s.len() as int, bkt(s, k, c) + 1),
    decreases 256 - c,
{
    lemma_cum_total(s, s.len() as int);
    if c >= 255 || k < cum(s, s.len() as int, c + 1) {
    } else {
        lemma_bkt(s, k, c + 1);
    }
}

/// Position k < n is in the bucket of bk(k).
pub proof fn lemma_bk(s: Seq<u8>, k: int)
    requires
        0 <= k < s.len(),
    ensures
        0 <= bk(s, k) <= 255,
        cum(s, s.len() as int, bk(s, k)) <= k < cum(s, s.len() as int, bk(s, k) + 1),
{
    lemma_bkt(s, k, 0);
}

/// Buckets do not overlap.
pub proof fn lemma_bk_unique(s: Seq<u8>, k: int, c: int)
    requires
        0 <= c <= 255,
        cum(s, s.len() as int, c) <= k < cum(s, s.len() as int, c + 1),
    ensures
        bk(s, k) == c,
{
    let n = s.len() as int;
    lemma_cum_bounds(s, c);
    lemma_cum_bounds(s, c + 1);
    lemma_bk(s, k);
    let d = bk(s, k);
    if d < c {
        lemma_cum_mono(s, n, d + 1, c);
    } else if d > c {
        lemma_cum_mono(s, n, c + 1, d);
    }
}

/// i goes into the bucket of s[i].
pub proof fn lemma_pos(s: Seq<u8>, i: int)
    requires
        0 <= i < s.len(),
    ensures
        cum(s, s.len() as int, s[i] as int) <= pos(s, i) < cum(s, s.len() as int, s[i] as int + 1),
        0 <= pos(s, i) < s.len(),
        bk(s, pos(s, i)) == s[i] as int,
{
    let n = s.len() as int;
    let c = s[i] as int;
    lemma_cnt_strict(s, c, i, n);
    lemma_cnt_bounds(s, c, i);
    lemma_cum_bounds(s, c);
    lemma_cum_bounds(s, c + 1);
    lemma_bk_unique(s, pos(s, i), c);
}

pub proof fn lemma_pos_inj(s: Seq<u8>, a: int, b: int)
    requires
        0 <= a < s.len(),
        0 <= b < s.len(),
        pos(s, a) == pos(s, b),
    ensures
        a == b,
{
    lemma_pos(s, a);
    lemma_pos(s, b);
    if a < b {
        lemma_cnt_strict(s, s[a] as int, a, b);
    } else if b < a {
        lemma_cnt_strict(s, s[b] as int, b, a);
    }
}

/// pos(s, .) is surjective onto [0, s.len()).
pub proof fn lemma_pos_surj(s: Seq<u8>, k: int) -> (t: int)
    requires
        0 <= k < s.len(),
    ensures
        0 <= t < s.len(),
        pos(s, t) == k,
{
    let n = s.len() as int;
    lemma_bk(s, k);
    let c = bk(s, k);
    let r = cum(s, n, c + 1) - 1 - k;
    assert(cum(s, n, c + 1) == cum(s, n, c) + cnt(s, c, n));
    assert(0 <= r < cnt(s, c, n));
    let t = lemma_find_occ(s, c, n, r);
    assert(pos(s, t) == k);
    t
}

/// Where the bucket changes, a bucket starts.
pub proof fn lemma_bk_change(s: Seq<u8>, z: int)
    requires
        1 <= z < s.len(),
        bk(s, z) != bk(s, z - 1),
    ensures
        z == cum(s, s.len() as int, bk(s, z)),
{
    lemma_bk(s, z);
    let c = bk(s, z);
    if cum(s, s.len() as int, c) < z {
        lemma_bk_unique(s, z - 1, c);
    }
}

// ---------------------------------------------------------------------------
// The bits of bhtab (blocksort.c:205-209)
// ---------------------------------------------------------------------------

pub open spec fn bit(w: u32, b: int) -> bool {
    (w & (1u32 << (b as u32))) != 0
}

/// ISSET_BH(z), the bit z of bhtab.
pub open spec fn isset(a: Arr<u32>, z: int) -> bool {
    bit(a.val(z / 32), z % 32)
}

/// The number of words of bhtab that fallbackSort touches: the sentinel
/// bits reach nblock + 63.
pub open spec fn wtop(nb: int) -> int {
    (nb + 63) / 32 + 1
}

pub proof fn lemma_or_bit(w: u32, b: u32, c: u32)
    by (bit_vector)
    requires
        b < 32,
        c < 32,
    ensures
        ((w | (1u32 << b)) & (1u32 << c) != 0) == (c == b || (w & (1u32 << c)) != 0),
{
}

pub proof fn lemma_andnot_bit(w: u32, b: u32, c: u32)
    by (bit_vector)
    requires
        b < 32,
        c < 32,
    ensures
        ((w & !(1u32 << b)) & (1u32 << c) != 0) == (c != b && (w & (1u32 << c)) != 0),
{
}

pub proof fn lemma_const_bit(c: u32)
    by (bit_vector)
    requires
        c < 32,
    ensures
        (0xffff_ffffu32 & (1u32 << c)) != 0,
        (0u32 & (1u32 << c)) == 0,
{
}

/// The index arithmetic of the macros, for zz >= 0.
pub proof fn lemma_idx(zz: i32)
    by (bit_vector)
    requires
        zz >= 0,
    ensures
        (zz >> 5i32) == zz / 32,
        (zz & 31i32) == zz % 32,
        0 <= (zz & 31i32) < 32,
        (zz & 0x1fi32) == zz % 32,
{
}

/// Midpoint arithmetic: (lo + hi) >> 1 == (lo + hi) / 2 for lo + hi >= 0.
pub proof fn lemma_mid_shr1(x: i32)
    by (bit_vector)
    requires
        x >= 0,
    ensures
        (x >> 1i32) == x / 2,
{
}

/// A word equal to 0xffffffff at an aligned k: the bits k .. k+31 are set.
pub proof fn lemma_word_ones(a: Arr<u32>, k: int)
    requires
        k >= 0,
        k % 32 == 0,
        a.val(k / 32) == 0xffff_ffffu32,
    ensures
        forall|z: int| k <= z < k + 32 ==> #[trigger] isset(a, z),
{
    assert forall|z: int| k <= z < k + 32 implies #[trigger] isset(a, z) by {
        assert(z / 32 == k / 32);
        lemma_const_bit((z % 32) as u32);
    }
}

/// A word equal to 0 at an aligned k: the bits k .. k+31 are clear.
pub proof fn lemma_word_zero(a: Arr<u32>, k: int)
    requires
        k >= 0,
        k % 32 == 0,
        a.val(k / 32) == 0u32,
    ensures
        forall|z: int| k <= z < k + 32 ==> !#[trigger] isset(a, z),
{
    assert forall|z: int| k <= z < k + 32 implies !#[trigger] isset(a, z) by {
        assert(z / 32 == k / 32);
        lemma_const_bit((z % 32) as u32);
    }
}

/// A bucket boundary has its bit set: a clear bit z continues the bucket of z-1.
pub open spec fn heads(a: Arr<u32>, s: Seq<u8>) -> bool {
    forall|z: int| #![trigger isset(a, z)] 1 <= z < s.len() && !isset(a, z) ==> bk(s, z) == bk(s, z - 1)
}

/// With the bits (l, r] clear, [l, r] is inside one bucket.
pub proof fn lemma_chain(a: Arr<u32>, s: Seq<u8>, l: int, r: int)
    requires
        heads(a, s),
        0 <= l <= r < s.len(),
        forall|z: int| l < z <= r ==> !#[trigger] isset(a, z),
    ensures
        forall|z: int| l <= z <= r ==> #[trigger] bk(s, z) == bk(s, l),
    decreases r - l,
{
    if l < r {
        lemma_chain(a, s, l, r - 1);
        assert(!isset(a, r));
    }
}

// ---------------------------------------------------------------------------
// The stack of fallbackQSort3
// ---------------------------------------------------------------------------

pub open spec fn p2(k: int) -> int
    decreases k,
{
    if k <= 0 {
        1
    } else {
        2 * p2(k - 1)
    }
}

pub proof fn lemma_p2_pos(k: int)
    ensures
        p2(k) >= 1,
    decreases k,
{
    if k > 0 {
        lemma_p2_pos(k - 1);
    }
}

pub proof fn lemma_p2_mono(a: int, b: int)
    requires
        a <= b,
    ensures
        p2(a) <= p2(b),
    decreases b - a,
{
    if a < b {
        lemma_p2_mono(a, b - 1);
        lemma_p2_pos(b - 1);
    }
}

pub proof fn lemma_p2_big(k: int)
    requires
        k >= 31,
    ensures
        p2(k) >= 0x8000_0000,
    decreases k,
{
    if k == 31 {
        assert(p2(31) == 0x8000_0000) by (compute_only);
    } else {
        lemma_p2_big(k - 1);
    }
}

/// The size of the stack entry e = (lo, hi).
pub open spec fn esz(e: (int, int)) -> int {
    e.1 - e.0 + 1
}

/// The termination measure of fallbackQSort3: sum of size^2 + 1 over the stack.
pub open spec fn msr(s: Seq<(int, int)>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        msr(s.drop_last()) + esz(s.last()) * esz(s.last()) + 1
    }
}

pub proof fn lemma_msr_nonneg(s: Seq<(int, int)>)
    ensures
        msr(s) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_msr_nonneg(s.drop_last());
        let e = esz(s.last());
        assert(e * e >= 0) by (nonlinear_arith);
    }
}

pub proof fn lemma_msr_push(s: Seq<(int, int)>, e: (int, int))
    ensures
        msr(s.push(e)) == msr(s) + esz(e) * esz(e) + 1,
{
    assert(s.push(e).drop_last() =~= s);
}

/// Two parts of total size below S cost less than one of size S.
pub proof fn lemma_split_cost(a: int, b: int, s: int)
    requires
        0 <= a,
        0 <= b,
        a + b <= s - 1,
        s >= 2,
    ensures
        a * a + 1 + b * b + 1 < s * s + 1,
{
    assert(a * a + b * b <= (a + b) * (a + b)) by (nonlinear_arith)
        requires
            0 <= a,
            0 <= b,
    ;
    assert((a + b) * (a + b) <= (s - 1) * (s - 1)) by (nonlinear_arith)
        requires
            0 <= a + b <= s - 1,
    ;
    assert((s - 1) * (s - 1) + 2 < s * s + 1) by (nonlinear_arith)
        requires
            s >= 2,
    ;
}

} // verus!
