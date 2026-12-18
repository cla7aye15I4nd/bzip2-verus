// Definitions shared by the translated functions of blocksort.c: constants of
// bzlib_private.h, what the sorting functions need of block, quadrant and ptr,
// and the permutation relation they guarantee.
use crate::arr::*;
use vstd::prelude::*;
use vstd::raw_ptr::*;

verus! {

broadcast use {
    vstd::raw_ptr::group_raw_ptr_axioms,
    vstd::layout::layout_of_primitives,
    vstd::set_lib::range_set_properties,
};

// bzlib_private.h:191-194
//   #define BZ_N_RADIX 2
//   #define BZ_N_QSORT 12
//   #define BZ_N_SHELL 18
//   #define BZ_N_OVERSHOOT (BZ_N_RADIX + BZ_N_QSORT + BZ_N_SHELL + 2)
pub const BZ_N_RADIX: i32 = 2;

pub const BZ_N_QSORT: i32 = 12;

pub const BZ_N_SHELL: i32 = 18;

pub const BZ_N_OVERSHOOT: i32 = 34;

/// AssertH (bzlib_private.h:72-74): `BZ2_bz__AssertH__fail` prints and exits.
/// Its precondition `false` makes every call a proof obligation: the call
/// must be unreachable.
pub fn BZ2_bz__AssertH__fail(errcode: i32)
    requires
        false,
{
}

/// The block sizes for which the main sort runs: BZ2_blockSort calls
/// mainSort only for nblock >= 10000, and nblock <= 9 * 100000 - 14.
pub open spec fn nb_ok(nblock: int) -> bool {
    10000 <= nblock <= 899986
}

/// What mainGtU reads: block[0 .. nblock+34) and quadrant[0 .. nblock+34)
/// are written.
pub open spec fn bq_ok(ba: Arr<u8>, block: *mut u8, qa: Arr<u16>, quadrant: *mut u16, nblock: int) -> bool {
    &&& ba.wf()
    &&& ba.base == block
    &&& ba.n >= nblock + 34
    &&& qa.wf()
    &&& qa.base == quadrant
    &&& qa.n >= nblock + 34
    &&& forall|k: int| #![trigger ba.m[k]] 0 <= k < nblock + 34 ==> ba.init(k)
    &&& forall|k: int| #![trigger qa.m[k]] 0 <= k < nblock + 34 ==> qa.init(k)
}

/// ptr is the permission of arr1, with at least nblock cells.
pub open spec fn pa_ok(pa: Arr<u32>, ptr: *mut u32, nblock: int) -> bool {
    &&& pa.wf()
    &&& pa.base == ptr
    &&& pa.n >= nblock
}

/// ptr[lo ..= hi] is written, each value below nblock, all distinct.
pub open spec fn range_ok(pa: Arr<u32>, lo: int, hi: int, nblock: int) -> bool {
    &&& forall|t: int| #![trigger pa.m[t]] lo <= t <= hi ==> pa.init(t) && (pa.val(t) as int) < nblock
    &&& forall|t1: int, t2: int|
        #![trigger pa.m[t1], pa.m[t2]]
        lo <= t1 <= hi && lo <= t2 <= hi && t1 != t2 ==> pa.val(t1) != pa.val(t2)
}

/// sigma maps [lo, hi] into itself, injectively.
pub open spec fn sigma_ok(sigma: Map<int, int>, lo: int, hi: int) -> bool {
    &&& forall|t: int|
        #![trigger sigma[t]]
        lo <= t <= hi ==> lo <= sigma[t] <= hi
    &&& forall|t1: int, t2: int|
        #![trigger sigma[t1], sigma[t2]]
        lo <= t1 <= hi && lo <= t2 <= hi && t1 != t2 ==> sigma[t1] != sigma[t2]
}

/// The cells of ptr outside [lo, hi] are as in o.
pub open spec fn same_outside(o: Arr<u32>, n: Arr<u32>, lo: int, hi: int) -> bool {
    &&& n.wf()
    &&& n.base == o.base
    &&& n.n == o.n
    &&& forall|t: int| #![trigger n.m[t]] 0 <= t < o.n && !(lo <= t <= hi) ==> n.m[t] == o.m[t]
}

/// n is o with ptr[lo ..= hi] permuted: n[t] = o[sigma[t]] on [lo, hi].
pub open spec fn perm_of(o: Arr<u32>, n: Arr<u32>, lo: int, hi: int, sigma: Map<int, int>) -> bool {
    &&& same_outside(o, n, lo, hi)
    &&& sigma_ok(sigma, lo, hi)
    &&& forall|t: int| #![trigger n.m[t]] lo <= t <= hi ==> n.init(t) && n.val(t) == o.val(sigma[t])
}

/// A permutation keeps range_ok.
pub proof fn lemma_perm_range_ok(o: Arr<u32>, n: Arr<u32>, lo: int, hi: int, sigma: Map<int, int>, nblock: int)
    requires
        perm_of(o, n, lo, hi, sigma),
        range_ok(o, lo, hi, nblock),
    ensures
        range_ok(n, lo, hi, nblock),
{
    assert forall|t: int| #![trigger n.m[t]] lo <= t <= hi implies n.init(t) && (n.val(t) as int) < nblock by {
        assert(lo <= sigma[t] <= hi);
        assert(o.init(sigma[t]));
    }
    assert forall|t1: int, t2: int|
        #![trigger n.m[t1], n.m[t2]]
        lo <= t1 <= hi && lo <= t2 <= hi && t1 != t2 implies n.val(t1) != n.val(t2) by {
        assert(sigma[t1] != sigma[t2]);
        assert(o.m[sigma[t1]] == o.m[sigma[t1]]);
        assert(o.m[sigma[t2]] == o.m[sigma[t2]]);
    }
}

/// The identity permutation.
pub open spec fn id_map(lo: int, hi: int) -> Map<int, int> {
    Map::new(Set::range(lo, hi + 1), |t: int| t)
}

/// Composition: first the outer permutation `s1` of [lo1, hi1], then `s2`
/// of the inner range [lo2, hi2].
pub open spec fn compose(s1: Map<int, int>, s2: Map<int, int>, lo1: int, hi1: int, lo2: int, hi2: int) -> Map<int, int> {
    Map::new(
        Set::range(lo1, hi1 + 1),
        |t: int|
            if lo2 <= t <= hi2 {
                s1[s2[t]]
            } else {
                s1[t]
            },
    )
}

pub proof fn lemma_compose(
    a: Arr<u32>,
    b: Arr<u32>,
    c: Arr<u32>,
    s1: Map<int, int>,
    s2: Map<int, int>,
    lo1: int,
    hi1: int,
    lo2: int,
    hi2: int,
)
    requires
        perm_of(a, b, lo1, hi1, s1),
        perm_of(b, c, lo2, hi2, s2),
        lo1 <= lo2,
        hi2 <= hi1,
        0 <= lo1,
        hi1 < a.n,
    ensures
        perm_of(a, c, lo1, hi1, compose(s1, s2, lo1, hi1, lo2, hi2)),
{
    let s = compose(s1, s2, lo1, hi1, lo2, hi2);
    assert forall|t: int| #![trigger s[t]] lo1 <= t <= hi1 implies lo1 <= s[t]
        <= hi1 by {
        if lo2 <= t <= hi2 {
            assert(lo2 <= s2[t] <= hi2);
            assert(lo1 <= s1[s2[t]] <= hi1);
        } else {
            assert(lo1 <= s1[t] <= hi1);
        }
    }
    assert forall|t1: int, t2: int|
        #![trigger s[t1], s[t2]]
        lo1 <= t1 <= hi1 && lo1 <= t2 <= hi1 && t1 != t2 implies s[t1] != s[t2] by {
        let u1 = if lo2 <= t1 <= hi2 {
            s2[t1]
        } else {
            t1
        };
        let u2 = if lo2 <= t2 <= hi2 {
            s2[t2]
        } else {
            t2
        };
        if lo2 <= t1 <= hi2 {
            assert(lo2 <= s2[t1] <= hi2);
        }
        if lo2 <= t2 <= hi2 {
            assert(lo2 <= s2[t2] <= hi2);
        }
        if lo2 <= t1 <= hi2 && lo2 <= t2 <= hi2 {
            assert(s2[t1] != s2[t2]);
        }
        assert(u1 != u2);
        assert(s1[u1] != s1[u2]);
    }
    assert forall|t: int| #![trigger c.m[t]] lo1 <= t <= hi1 implies c.init(t) && c.val(t) == a.val(
        s[t],
    ) by {
        if lo2 <= t <= hi2 {
            assert(lo2 <= s2[t] <= hi2);
            assert(b.m[s2[t]] == b.m[s2[t]]);
        } else {
            assert(c.m[t] == b.m[t]);
        }
    }
}

} // verus!
