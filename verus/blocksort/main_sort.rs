// mainSort (blocksort.c:731-1017 of the patched tree build/blocksort/src),
// translated statement by statement. The C is in the comments, with
// file:line, above the Rust that translates it.
use crate::arr::*;
use crate::estate::{ini, val};
use crate::main_sort_proof::*;
use crate::qsort::*;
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

/// ftab[0..=65536] is initialized and (ftab[b] & CLEARMASK) == bstart(ba, nblock, b).
pub open spec fn ftab_ok(fa: Arr<u32>, ftab: *mut u32, ba: Arr<u8>, nblock: int) -> bool {
    &&& fa.wf()
    &&& fa.base == ftab
    &&& fa.n >= 65537
    &&& forall|b: int|
        #![trigger fa.m[b]]
        0 <= b <= 65536 ==> fa.init(b) && (fa.val(b) & CLEARMASK) as int == bstart(ba, nblock, b)
}

/// runningOrder[0..256] is initialized, values in [0, 256), all distinct.
pub open spec fn ro_ok(ro: [MaybeUninit<i32>; 256]) -> bool {
    &&& forall|k: int| #![trigger ro[k]] 0 <= k < 256 ==> ini(ro[k]) && 0 <= val(ro[k]) < 256
    &&& forall|k1: int, k2: int|
        #![trigger ro[k1], ro[k2]]
        0 <= k1 < 256 && 0 <= k2 < 256 && k1 != k2 ==> val(ro[k1]) != val(ro[k2])
}

/// runningOrder[0..256] with a hole at j where vv belongs.
pub open spec fn ro_holey(ro: [MaybeUninit<i32>; 256], j: int, vv: i32) -> bool {
    &&& 0 <= j < 256
    &&& 0 <= vv < 256
    &&& forall|k: int| #![trigger ro[k]] 0 <= k < 256 && k != j ==> ini(ro[k]) && 0 <= val(ro[k]) < 256 && val(ro[k]) != vv
    &&& forall|k1: int, k2: int|
        #![trigger ro[k1], ro[k2]]
        0 <= k1 < 256 && 0 <= k2 < 256 && k1 != j && k2 != j && k1 != k2 ==> val(ro[k1]) != val(ro[k2])
}

proof fn lemma_shl8(x: i32)
    requires
        0 <= x <= 256,
    ensures
        (x << 8u32) == x * 256,
{
    assert((x << 8u32) == mul(x, 256i32)) by (bit_vector)
        requires
            0 <= x <= 256,
    ;
}

/// Helper: scatter invariant during Phase 2.
pub open spec fn scatter_ok(
    ba: Arr<u8>,
    fa: Arr<u32>,
    pa: Arr<u32>,
    nblock: int,
    placed_lo: int,
) -> bool {
    &&& forall|b: int|
        #![trigger fa.m[b]]
        0 <= b < 65536 ==> fa.init(b)
            && fa.val(b) as int == bstart(ba, nblock, b + 1) - cnt_from(ba, nblock, placed_lo, b)
    &&& fa.init(65536) && fa.val(65536) as int == nblock
    &&& forall|b: int, t: int|
        #![trigger fa.m[b], pa.m[t]]
        0 <= b < 65536 && (fa.val(b) as int) <= t < bstart(ba, nblock, b + 1) ==> {
            &&& pa.init(t)
            &&& placed_lo <= (pa.val(t) as int) < nblock
            &&& bigram(ba, nblock, pa.val(t) as int) == b
        }
    &&& forall|b: int, t1: int, t2: int|
        #![trigger fa.m[b], pa.m[t1], pa.m[t2]]
        0 <= b < 65536
            && (fa.val(b) as int) <= t1 < bstart(ba, nblock, b + 1)
            && (fa.val(b) as int) <= t2 < bstart(ba, nblock, b + 1)
            && t1 != t2 ==> pa.val(t1) != pa.val(t2)
}

/// One scatter step at position p (where placed_lo == p + 1 before, p after).
#[inline(always)]
fn scatter_step(
    ptr: *mut u32,
    block: *mut u8,
    ftab: *mut u32,
    nblock: i32,
    p: i32,
    s: &mut u16,
    Tracked(pa): Tracked<&mut Arr<u32>>,
    Tracked(ba): Tracked<&Arr<u8>>,
    Tracked(fa): Tracked<&mut Arr<u32>>,
)
    requires
        nb_ok(nblock as int),
        0 <= p < nblock,
        pa_ok(*old(pa), ptr, nblock as int),
        ba.wf(),
        ba.base == block,
        ba.n >= nblock + 34,
        forall|k: int| #![trigger ba.m[k]] 0 <= k < nblock + 34 ==> ba.init(k),
        old(fa).wf(),
        old(fa).base == ftab,
        old(fa).n >= 65537,
        (*old(s) >> 8u16) == ba.val(next_pos(p as int, nblock as int)) as u16,
        scatter_ok(*ba, *old(fa), *old(pa), nblock as int, p as int + 1),
    ensures
        pa_ok(*final(pa), ptr, nblock as int),
        final(pa).n == old(pa).n,
        final(fa).wf(),
        final(fa).base == ftab,
        final(fa).n == old(fa).n,
        (*final(s) >> 8u16) == ba.val(p as int) as u16,
        scatter_ok(*ba, *final(fa), *final(pa), nblock as int, p as int),
{
    let bp: u8 = rd(block, p as usize, Tracked(ba));
    proof {
        lemma_bigram_bits_u16(*s, ba.val(next_pos(p as int, nblock as int)), bp);
    }
    *s = (*s >> 8u16) | ((bp as u16) << 8u16);
    let ghost sb: int = *s as int;
    proof {
        assert(sb == bigram(*ba, nblock as int, p as int));
        lemma_cnt_from_bounds(*ba, nblock as int, p as int + 1, sb);
        lemma_cnt_from_mono(*ba, nblock as int, 0, p as int, sb);
        lemma_bstart_mono(*ba, nblock as int, 0, sb);
        lemma_bstart_mono(*ba, nblock as int, sb + 1, 65536);
        assert(fa.m[sb] == fa.m[sb]);
        assert(cnt_from(*ba, nblock as int, p as int, sb) == cnt_from(*ba, nblock as int, p as int + 1, sb) + 1);
        assert(bstart(*ba, nblock as int, sb) < fa.val(sb) as int <= bstart(*ba, nblock as int, sb + 1));
    }
    let j: i32 = (rd(ftab, *s as usize, Tracked(&*fa)) - 1u32) as i32;
    let ghost fa_prev = *fa;
    let ghost pa_prev = *pa;
    wr(ftab, *s as usize, j as u32, Tracked(&mut *fa));
    wr(ptr, j as usize, p as u32, Tracked(&mut *pa));
    proof {
        assert forall|b: int|
            #![trigger fa.m[b]]
            0 <= b < 65536 implies fa.init(b)
                && fa.val(b) as int == bstart(*ba, nblock as int, b + 1) - cnt_from(*ba, nblock as int, p as int, b) by {
            if b != sb {
                assert(fa.m[b] == fa_prev.m[b]);
                assert(fa_prev.m[b] == fa_prev.m[b]);
            }
        }
        assert forall|b: int, t: int|
            #![trigger fa.m[b], pa.m[t]]
            0 <= b < 65536 && (fa.val(b) as int) <= t < bstart(*ba, nblock as int, b + 1) implies {
                &&& pa.init(t)
                &&& (p as int) <= (pa.val(t) as int) < nblock
                &&& bigram(*ba, nblock as int, pa.val(t) as int) == b
            } by {
            if b == sb && t == j {
                assert(pa.val(t) as int == p as int);
            } else {
                if b != sb {
                    lemma_cnt_from_mono(*ba, nblock as int, 0, p as int, b);
                    assert(bstart(*ba, nblock as int, b + 1) == bstart(*ba, nblock as int, b) + cnt_from(*ba, nblock as int, 0, b));
                    if b < sb {
                        lemma_bstart_mono(*ba, nblock as int, b + 1, sb);
                    } else {
                        lemma_bstart_mono(*ba, nblock as int, sb + 1, b);
                    }
                    assert(t != j);
                }
                assert(pa.m[t] == pa_prev.m[t]);
                assert(fa_prev.m[b] == fa_prev.m[b]);
                assert(pa_prev.m[t] == pa_prev.m[t]);
            }
        }
        assert forall|b: int, t1: int, t2: int|
            #![trigger fa.m[b], pa.m[t1], pa.m[t2]]
            0 <= b < 65536
                && (fa.val(b) as int) <= t1 < bstart(*ba, nblock as int, b + 1)
                && (fa.val(b) as int) <= t2 < bstart(*ba, nblock as int, b + 1)
                && t1 != t2 implies pa.val(t1) != pa.val(t2) by {
            if b == sb && t1 == j {
                assert(pa.m[t2] == pa_prev.m[t2]);
                assert(fa_prev.m[sb] == fa_prev.m[sb] && pa_prev.m[t2] == pa_prev.m[t2]);
                assert(pa.val(t2) as int >= p as int + 1);
            } else if b == sb && t2 == j {
                assert(pa.m[t1] == pa_prev.m[t1]);
                assert(fa_prev.m[sb] == fa_prev.m[sb] && pa_prev.m[t1] == pa_prev.m[t1]);
                assert(pa.val(t1) as int >= p as int + 1);
            } else {
                if b != sb {
                    if b < sb {
                        lemma_bstart_mono(*ba, nblock as int, b + 1, sb);
                    } else {
                        lemma_bstart_mono(*ba, nblock as int, sb + 1, b);
                    }
                }
                assert(pa.m[t1] == pa_prev.m[t1] && pa.m[t2] == pa_prev.m[t2]);
                assert(fa_prev.m[b] == fa_prev.m[b] && pa_prev.m[t1] == pa_prev.m[t1] && pa_prev.m[t2] == pa_prev.m[t2]);
            }
        }
    }
}

/// Convert scatter_ok at placed_lo == 0 into range_ok + buckets_ok_pt + ftab_ok.
proof fn lemma_scatter_done(ba: Arr<u8>, fa: Arr<u32>, pa: Arr<u32>, ftab: *mut u32, nblock: int)
    requires
        nb_ok(nblock),
        fa.wf(),
        fa.base == ftab,
        fa.n >= 65537,
        scatter_ok(ba, fa, pa, nblock, 0),
    ensures
        ftab_ok(fa, ftab, ba, nblock),
        forall|b: int| #![trigger fa.m[b]] 0 <= b <= 65536 ==> fa.val(b) as int == bstart(ba, nblock, b),
        range_ok(pa, 0, nblock - 1, nblock),
        buckets_ok_pt(ba, pa, nblock),
{
    lemma_bstart_mono(ba, nblock, 0, 65536);
    assert forall|b: int| #![trigger fa.m[b]] 0 <= b <= 65536 implies fa.init(b) && fa.val(b) as int == bstart(ba, nblock, b) && (fa.val(b) & CLEARMASK) as int == bstart(ba, nblock, b) by {
        if b < 65536 {
            assert(bstart(ba, nblock, b + 1) == bstart(ba, nblock, b) + cnt_from(ba, nblock, 0, b));
            lemma_bstart_mono(ba, nblock, 0, b);
            lemma_bstart_mono(ba, nblock, b, 65536);
            lemma_mask_roundtrip(fa.val(b));
        } else {
            lemma_bstart_eq_sum(ba, nblock, 65536);
            lemma_sum_cnt_all(ba, nblock, 0);
            lemma_mask_roundtrip(fa.val(65536));
        }
    }
    // Every t in [0, nblock) lies in some bucket [bstart(b), bstart(b+1))!
    assert forall|t: int| #![trigger pa.m[t]] 0 <= t < nblock implies {
        &&& pa.init(t)
        &&& (pa.val(t) as int) < nblock
        &&& bstart(ba, nblock, bigram(ba, nblock, pa.val(t) as int)) <= t
            < bstart(ba, nblock, bigram(ba, nblock, pa.val(t) as int) + 1)
    } by {
        let b = lemma_find_bucket(ba, nblock, t, 65536);
        assert(fa.m[b] == fa.m[b]);
        assert((fa.val(b) as int) <= t < bstart(ba, nblock, b + 1));
    }
    assert forall|t1: int, t2: int|
        #![trigger pa.m[t1], pa.m[t2]]
        0 <= t1 < nblock && 0 <= t2 < nblock && t1 != t2 implies pa.val(t1) != pa.val(t2) by {
        assert(pa.m[t1] == pa.m[t1] && pa.m[t2] == pa.m[t2]);
        let b1 = bigram(ba, nblock, pa.val(t1) as int);
        let b2 = bigram(ba, nblock, pa.val(t2) as int);
        if b1 == b2 {
            assert(fa.m[b1] == fa.m[b1]);
            assert((fa.val(b1) as int) <= t1 < bstart(ba, nblock, b1 + 1));
            assert((fa.val(b1) as int) <= t2 < bstart(ba, nblock, b1 + 1));
        }
    }
}

proof fn lemma_find_bucket(ba: Arr<u8>, nblock: int, t: int, hi_b: int) -> (b: int)
    requires
        0 <= nblock,
        0 <= hi_b <= 65536,
        0 <= t < bstart(ba, nblock, hi_b),
    ensures
        0 <= b < hi_b,
        bstart(ba, nblock, b) <= t < bstart(ba, nblock, b + 1),
    decreases hi_b,
{
    if t >= bstart(ba, nblock, hi_b - 1) {
        hi_b - 1
    } else {
        lemma_find_bucket(ba, nblock, t, hi_b - 1)
    }
}

/// One counting step of Phase 1 at position p.
#[inline(always)]
fn count_step(
    block: *mut u8,
    quadrant: *mut u16,
    ftab: *mut u32,
    nblock: i32,
    p: i32,
    j: &mut i32,
    Tracked(ba): Tracked<&Arr<u8>>,
    Tracked(qa): Tracked<&mut Arr<u16>>,
    Tracked(fa): Tracked<&mut Arr<u32>>,
)
    requires
        nb_ok(nblock as int),
        0 <= p < nblock,
        ba.wf(),
        ba.base == block,
        ba.n >= nblock + 34,
        forall|t: int| #![trigger ba.m[t]] 0 <= t < nblock ==> ba.init(t),
        old(qa).wf(),
        old(qa).base == quadrant,
        old(qa).n >= nblock + 34,
        forall|t: int| #![trigger old(qa).m[t]] p < t < nblock ==> old(qa).init(t),
        old(fa).wf(),
        old(fa).base == ftab,
        old(fa).n >= 65537,
        0 <= *old(j) < 65536,
        (*old(j) >> 8u32) == ba.val(next_pos(p as int, nblock as int)) as i32,
        forall|b: int| #![trigger old(fa).m[b]] 0 <= b < 65536 ==> old(fa).init(b) && old(fa).val(b) as int == cnt_from(*ba, nblock as int, p as int + 1, b),
        old(fa).init(65536) && old(fa).val(65536) == 0u32,
    ensures
        final(qa).wf(),
        final(qa).base == quadrant,
        final(qa).n == old(qa).n,
        forall|t: int| #![trigger final(qa).m[t]] p <= t < nblock ==> final(qa).init(t),
        final(fa).wf(),
        final(fa).base == ftab,
        final(fa).n == old(fa).n,
        0 <= *final(j) < 65536,
        (*final(j) >> 8u32) == ba.val(p as int) as i32,
        forall|b: int| #![trigger final(fa).m[b]] 0 <= b < 65536 ==> final(fa).init(b) && final(fa).val(b) as int == cnt_from(*ba, nblock as int, p as int, b),
        final(fa).init(65536) && final(fa).val(65536) == 0u32,
{
    wr(quadrant, p as usize, 0u16, Tracked(&mut *qa));
    let bp: u8 = rd(block, p as usize, Tracked(ba));
    proof {
        lemma_bigram_bits_i32(*j, ba.val(next_pos(p as int, nblock as int)), bp);
        lemma_cnt_from_bounds(*ba, nblock as int, p as int + 1, (bp as int) * 256 + (ba.val(next_pos(p as int, nblock as int)) as int));
    }
    *j = (*j >> 8u32) | (((bp as u16) << 8u32) as i32);
    let fv: u32 = rd(ftab, *j as usize, Tracked(&*fa));
    wr(ftab, *j as usize, fv + 1u32, Tracked(&mut *fa));
}

/* C, blocksort.c:752-767
static
void mainSort ( UInt32* ptr,
                UChar*  block,
                UInt16* quadrant,
                UInt32* ftab,
                Int32   nblock,
                Int32   verb,
                Int32*  budget )
{
   Int32  i, j, k, ss, sb;
   Int32  runningOrder[256];
   Bool   bigDone[256];
   Int32  copyStart[256];
   Int32  copyEnd  [256];
   UChar  c1;
   Int32  numQSorted;
   UInt16 s;
*/
#[verifier::rlimit(200)]
pub fn mainSort(
    ptr: *mut u32,
    block: *mut u8,
    quadrant: *mut u16,
    ftab: *mut u32,
    nblock: i32,
    verb: i32,
    budget: &mut i32,
    Tracked(pa): Tracked<&mut Arr<u32>>,
    Tracked(ba): Tracked<&mut Arr<u8>>,
    Tracked(qa): Tracked<&mut Arr<u16>>,
    Tracked(fa): Tracked<&mut Arr<u32>>,
)
    requires
        nb_ok(nblock as int),
        pa_ok(*old(pa), ptr, nblock as int),
        old(ba).wf(),
        old(ba).base == block,
        old(ba).n >= nblock + 34,
        forall|k: int| #![trigger old(ba).m[k]] 0 <= k < nblock ==> old(ba).init(k),
        old(qa).wf(),
        old(qa).base == quadrant,
        old(qa).n >= nblock + 34,
        old(fa).wf(),
        old(fa).base == ftab,
        old(fa).n >= 65537,
        *old(budget) >= 0,
    ensures
        pa_ok(*final(pa), ptr, nblock as int),
        final(pa).n == old(pa).n,
        range_ok(*final(pa), 0, nblock as int - 1, nblock as int),
        bq_ok(*final(ba), block, *final(qa), quadrant, nblock as int),
        final(ba).n == old(ba).n,
        final(qa).n == old(qa).n,
        forall|k: int| #![trigger final(ba).m[k]] 0 <= k < nblock ==> final(ba).m[k] == old(ba).m[k],
        final(fa).wf(),
        final(fa).base == ftab,
        final(fa).n == old(fa).n,
{
    let mut i: i32;
    let mut j: i32;
    let mut k: i32;
    let mut ss: i32;
    let mut sb: i32;
    let mut runningOrder: [MaybeUninit<i32>; 256] = [MaybeUninit::uninit(); 256];
    let mut bigDone: [MaybeUninit<bool>; 256] = [MaybeUninit::uninit(); 256];
    let mut copyStart: [MaybeUninit<i32>; 256] = [MaybeUninit::uninit(); 256];
    let mut copyEnd: [MaybeUninit<i32>; 256] = [MaybeUninit::uninit(); 256];
    let mut c1: u8;
    let mut numQSorted: i32;
    let mut s: u16;

    /* C, blocksort.c:768
   if (verb >= 4) VPrintf0 ( "        main sort initialise ...\n" );
    */
    // VPrintf0: no output (as with BZ_NO_STDIO).
    let _ = verb >= 4;

    /* C, blocksort.c:771
   for (i = 65536; i >= 0; i--) ftab[i] = 0;
    */
    i = 65536;
    while i >= 0
        invariant
            -1 <= i <= 65536,
            fa.wf(),
            fa.base == ftab,
            fa.n == old(fa).n,
            fa.n >= 65537,
            forall|b: int| #![trigger fa.m[b]] i < b <= 65536 ==> fa.init(b) && fa.val(b) == 0u32,
        decreases i + 1,
    {
        wr(ftab, i as usize, 0u32, Tracked(&mut *fa));
        i = i - 1;
    }

    /* C, blocksort.c:773-793
   j = block[0] << 8;
   i = nblock-1;
   for (; i >= 3; i -= 4) {
      quadrant[i] = 0;
      j = (j >> 8) | ( ((UInt16)block[i]) << 8);
      ftab[j]++;
      quadrant[i-1] = 0;
      j = (j >> 8) | ( ((UInt16)block[i-1]) << 8);
      ftab[j]++;
      quadrant[i-2] = 0;
      j = (j >> 8) | ( ((UInt16)block[i-2]) << 8);
      ftab[j]++;
      quadrant[i-3] = 0;
      j = (j >> 8) | ( ((UInt16)block[i-3]) << 8);
      ftab[j]++;
   }
   for (; i >= 0; i--) {
      quadrant[i] = 0;
      j = (j >> 8) | ( ((UInt16)block[i]) << 8);
      ftab[j]++;
   }
    */
    let b0: u8 = rd(block, 0usize, Tracked(&*ba));
    j = (b0 as i32) << 8u32;
    assert(0 <= j < 65536 && (j >> 8u32) == b0 as i32) by (bit_vector)
        requires
            j == (b0 as i32) << 8u32,
    ;
    i = nblock - 1;
    while i >= 3
        invariant
            nb_ok(nblock as int),
            -1 <= i < nblock,
            ba.wf(),
            ba.base == block,
            ba.n == old(ba).n,
            ba.n >= nblock + 34,
            forall|t: int| #![trigger ba.m[t]] 0 <= t < nblock ==> ba.m[t] == old(ba).m[t] && ba.init(t),
            qa.wf(),
            qa.base == quadrant,
            qa.n == old(qa).n,
            qa.n >= nblock + 34,
            forall|t: int| #![trigger qa.m[t]] i < t < nblock ==> qa.init(t),
            fa.wf(),
            fa.base == ftab,
            fa.n == old(fa).n,
            fa.n >= 65537,
            0 <= j < 65536,
            (j >> 8u32) == ba.val(next_pos(i as int, nblock as int)) as i32,
            forall|b: int| #![trigger fa.m[b]] 0 <= b < 65536 ==> fa.init(b) && fa.val(b) as int == cnt_from(*ba, nblock as int, i as int + 1, b),
            fa.init(65536) && fa.val(65536) == 0u32,
        decreases i + 1,
    {
        count_step(block, quadrant, ftab, nblock, i, &mut j, Tracked(&*ba), Tracked(&mut *qa), Tracked(&mut *fa));
        count_step(block, quadrant, ftab, nblock, i - 1, &mut j, Tracked(&*ba), Tracked(&mut *qa), Tracked(&mut *fa));
        count_step(block, quadrant, ftab, nblock, i - 2, &mut j, Tracked(&*ba), Tracked(&mut *qa), Tracked(&mut *fa));
        count_step(block, quadrant, ftab, nblock, i - 3, &mut j, Tracked(&*ba), Tracked(&mut *qa), Tracked(&mut *fa));
        i = i - 4;
    }
    while i >= 0
        invariant
            nb_ok(nblock as int),
            -1 <= i < nblock,
            ba.wf(),
            ba.base == block,
            ba.n == old(ba).n,
            ba.n >= nblock + 34,
            forall|t: int| #![trigger ba.m[t]] 0 <= t < nblock ==> ba.m[t] == old(ba).m[t] && ba.init(t),
            qa.wf(),
            qa.base == quadrant,
            qa.n == old(qa).n,
            qa.n >= nblock + 34,
            forall|t: int| #![trigger qa.m[t]] i < t < nblock ==> qa.init(t),
            fa.wf(),
            fa.base == ftab,
            fa.n == old(fa).n,
            fa.n >= 65537,
            0 <= j < 65536,
            i >= 0 ==> (j >> 8u32) == ba.val(next_pos(i as int, nblock as int)) as i32,
            forall|b: int| #![trigger fa.m[b]] 0 <= b < 65536 ==> fa.init(b) && fa.val(b) as int == cnt_from(*ba, nblock as int, i as int + 1, b),
            fa.init(65536) && fa.val(65536) == 0u32,
        decreases i + 1,
    {
        count_step(block, quadrant, ftab, nblock, i, &mut j, Tracked(&*ba), Tracked(&mut *qa), Tracked(&mut *fa));
        i = i - 1;
    }

    /* C, blocksort.c:796-799
   for (i = 0; i < BZ_N_OVERSHOOT; i++) {
      block   [nblock+i] = block[i];
      quadrant[nblock+i] = 0;
   }
    */
    let ghost ba_pre_ov = *ba;
    i = 0;
    while i < BZ_N_OVERSHOOT
        invariant
            nb_ok(nblock as int),
            0 <= i <= BZ_N_OVERSHOOT,
            ba.wf(),
            ba.base == block,
            ba.n == old(ba).n,
            ba.n >= nblock + 34,
            forall|t: int| #![trigger ba.m[t]] 0 <= t < nblock ==> ba.m[t] == ba_pre_ov.m[t] && ba.m[t] == old(ba).m[t] && ba.init(t),
            forall|t: int| #![trigger ba.m[t]] nblock <= t < nblock + i ==> ba.init(t),
            qa.wf(),
            qa.base == quadrant,
            qa.n == old(qa).n,
            qa.n >= nblock + 34,
            forall|t: int| #![trigger qa.m[t]] 0 <= t < nblock + i ==> qa.init(t),
        decreases BZ_N_OVERSHOOT - i,
    {
        let bi: u8 = rd(block, i as usize, Tracked(&*ba));
        wr(block, (nblock + i) as usize, bi, Tracked(&mut *ba));
        wr(quadrant, (nblock + i) as usize, 0u16, Tracked(&mut *qa));
        i = i + 1;
    }
    proof {
        assert forall|b: int| #![trigger fa.m[b]] 0 <= b < 65536 implies fa.init(b) && fa.val(b) as int == cnt_from(*ba, nblock as int, 0, b) by {
            lemma_cnt_from_frame(ba_pre_ov, *ba, nblock as int, 0, b);
        }
    }

    /* C, blocksort.c:801
   if (verb >= 4) VPrintf0 ( "        bucket sorting ...\n" );
    */
    let _ = verb >= 4;

    /* C, blocksort.c:804
   for (i = 1; i <= 65536; i++) ftab[i] += ftab[i-1];
    */
    assert(bstart(*ba, nblock as int, 0) == 0);
    assert(bstart(*ba, nblock as int, 1) == bstart(*ba, nblock as int, 0) + cnt_from(*ba, nblock as int, 0, 0));
    i = 1;
    while i <= 65536
        invariant
            nb_ok(nblock as int),
            1 <= i <= 65537,
            fa.wf(),
            fa.base == ftab,
            fa.n == old(fa).n,
            fa.n >= 65537,
            forall|b: int| #![trigger fa.m[b]] 0 <= b < i && b < 65536 ==> fa.init(b) && fa.val(b) as int == bstart(*ba, nblock as int, b + 1),
            forall|b: int| #![trigger fa.m[b]] i <= b < 65536 ==> fa.init(b) && fa.val(b) as int == cnt_from(*ba, nblock as int, 0, b),
            i <= 65536 ==> fa.init(65536) && fa.val(65536) == 0u32,
            i == 65537 ==> fa.init(65536) && fa.val(65536) as int == nblock,
        decreases 65537 - i,
    {
        let prev: u32 = rd(ftab, (i - 1) as usize, Tracked(&*fa));
        let cur: u32 = rd(ftab, i as usize, Tracked(&*fa));
        proof {
            if i < 65536 {
                lemma_bstart_mono(*ba, nblock as int, 0, i as int + 1);
            } else {
                lemma_bstart_eq_sum(*ba, nblock as int, 65536);
                lemma_sum_cnt_all(*ba, nblock as int, 0);
            }
        }
        wr(ftab, i as usize, cur + prev, Tracked(&mut *fa));
        i = i + 1;
    }

    /* C, blocksort.c:806-830
   s = block[0] << 8;
   i = nblock-1;
   for (; i >= 3; i -= 4) {
      s = (s >> 8) | (block[i] << 8);
      j = ftab[s] -1;
      ftab[s] = j;
      ptr[j] = i;
      s = (s >> 8) | (block[i-1] << 8);
      j = ftab[s] -1;
      ftab[s] = j;
      ptr[j] = i-1;
      s = (s >> 8) | (block[i-2] << 8);
      j = ftab[s] -1;
      ftab[s] = j;
      ptr[j] = i-2;
      s = (s >> 8) | (block[i-3] << 8);
      j = ftab[s] -1;
      ftab[s] = j;
      ptr[j] = i-3;
   }
   for (; i >= 0; i--) {
      s = (s >> 8) | (block[i] << 8);
      j = ftab[s] -1;
      ftab[s] = j;
      ptr[j] = i;
   }
    */
    let b0_s: u8 = rd(block, 0usize, Tracked(&*ba));
    s = (b0_s as u16) << 8u16;
    assert((s >> 8u16) == b0_s as u16) by (bit_vector)
        requires
            s == (b0_s as u16) << 8u16,
    ;
    i = nblock - 1;
    while i >= 3
        invariant
            nb_ok(nblock as int),
            -1 <= i < nblock,
            pa_ok(*pa, ptr, nblock as int),
            pa.n == old(pa).n,
            bq_ok(*ba, block, *qa, quadrant, nblock as int),
            ba.n == old(ba).n,
            qa.n == old(qa).n,
            forall|t: int| #![trigger ba.m[t]] 0 <= t < nblock ==> ba.m[t] == old(ba).m[t],
            fa.wf(),
            fa.base == ftab,
            fa.n == old(fa).n,
            fa.n >= 65537,
            (s >> 8u16) == ba.val(next_pos(i as int, nblock as int)) as u16,
            scatter_ok(*ba, *fa, *pa, nblock as int, i as int + 1),
        decreases i + 1,
    {
        scatter_step(ptr, block, ftab, nblock, i, &mut s, Tracked(&mut *pa), Tracked(&*ba), Tracked(&mut *fa));
        scatter_step(ptr, block, ftab, nblock, i - 1, &mut s, Tracked(&mut *pa), Tracked(&*ba), Tracked(&mut *fa));
        scatter_step(ptr, block, ftab, nblock, i - 2, &mut s, Tracked(&mut *pa), Tracked(&*ba), Tracked(&mut *fa));
        scatter_step(ptr, block, ftab, nblock, i - 3, &mut s, Tracked(&mut *pa), Tracked(&*ba), Tracked(&mut *fa));
        i = i - 4;
    }
    while i >= 0
        invariant
            nb_ok(nblock as int),
            -1 <= i < nblock,
            pa_ok(*pa, ptr, nblock as int),
            pa.n == old(pa).n,
            bq_ok(*ba, block, *qa, quadrant, nblock as int),
            ba.n == old(ba).n,
            qa.n == old(qa).n,
            forall|t: int| #![trigger ba.m[t]] 0 <= t < nblock ==> ba.m[t] == old(ba).m[t],
            fa.wf(),
            fa.base == ftab,
            fa.n == old(fa).n,
            fa.n >= 65537,
            i >= 0 ==> (s >> 8u16) == ba.val(next_pos(i as int, nblock as int)) as u16,
            scatter_ok(*ba, *fa, *pa, nblock as int, i as int + 1),
        decreases i + 1,
    {
        scatter_step(ptr, block, ftab, nblock, i, &mut s, Tracked(&mut *pa), Tracked(&*ba), Tracked(&mut *fa));
        i = i - 1;
    }

    proof {
        lemma_scatter_done(*ba, *fa, *pa, ftab, nblock as int);
        assert forall|b: int| 0 <= b < 65536 implies (fa.val(b) & SETMASK) == 0 by {
            lemma_bstart_mono(*ba, nblock as int, 0, b);
            lemma_bstart_mono(*ba, nblock as int, b, 65536);
            let x = fa.val(b);
            assert((x & (1u32 << 21)) == 0) by (bit_vector)
                requires
                    x < 0x0020_0000u32,
            ;
        }
        lemma_marked_sum_zero(*fa, *ba, nblock as int, 65536);
    }

    /* C, blocksort.c:837-840
   for (i = 0; i <= 255; i++) {
      bigDone     [i] = False;
      runningOrder[i] = i;
   }
    */
    i = 0;
    while i <= 255
        invariant
            0 <= i <= 256,
            forall|c: int| #![trigger bigDone[c]] 0 <= c < i ==> ini(bigDone[c]) && !val(bigDone[c]),
            forall|c: int| #![trigger runningOrder[c]] 0 <= c < i ==> ini(runningOrder[c]) && val(runningOrder[c]) == c,
        decreases 256 - i,
    {
        bigDone[i as usize] = MaybeUninit::new(false);
        runningOrder[i as usize] = MaybeUninit::new(i);
        i = i + 1;
    }

    /* C, blocksort.c:842-859
   {
      Int32 vv;
      Int32 h = 1;
      do h = 3 * h + 1; while (h <= 256);
      do {
         h = h / 3;
         for (i = h; i <= 255; i++) {
            vv = runningOrder[i];
            j = i;
            while ( BIGFREQ(runningOrder[j-h]) > BIGFREQ(vv) ) {
               runningOrder[j] = runningOrder[j-h];
               j = j - h;
               if (j <= (h - 1)) goto zero;
            }
            zero:
            runningOrder[j] = vv;
         }
      } while (h != 1);
   }
    */
    let mut vv: i32;
    let mut h: i32 = 1;
    loop
        invariant_except_break
            h == 1 || h == 4 || h == 13 || h == 40 || h == 121,
        ensures
            h == 364,
        decreases 257 - h,
    {
        h = 3 * h + 1;
        if !(h <= 256) {
            break;
        }
    }
    loop
        invariant_except_break
            h == 4 || h == 13 || h == 40 || h == 121 || h == 364,
        invariant
            nb_ok(nblock as int),
            ftab_ok(*fa, ftab, *ba, nblock as int),
            forall|b: int| #![trigger fa.m[b]] 0 <= b <= 65536 ==> fa.val(b) as int == bstart(*ba, nblock as int, b),
            ro_ok(runningOrder),
        decreases h,
    {
        h = h / 3;
        i = h;
        while i <= 255
            invariant
                nb_ok(nblock as int),
                ftab_ok(*fa, ftab, *ba, nblock as int),
                forall|b: int| #![trigger fa.m[b]] 0 <= b <= 65536 ==> fa.val(b) as int == bstart(*ba, nblock as int, b),
                1 <= h <= 256,
                h <= i <= 256,
                ro_ok(runningOrder),
            decreases 256 - i,
        {
            vv = unsafe { runningOrder[i as usize].assume_init() };
            j = i;
            loop
                invariant_except_break
                    h <= j <= i <= 255,
                invariant
                    nb_ok(nblock as int),
                    ftab_ok(*fa, ftab, *ba, nblock as int),
                    forall|b: int| #![trigger fa.m[b]] 0 <= b <= 65536 ==> fa.val(b) as int == bstart(*ba, nblock as int, b),
                    1 <= h <= 256,
                    0 <= j <= i <= 255,
                    ro_holey(runningOrder, j as int, vv),
                decreases j,
            {
                let ro_jh: i32 = unsafe { runningOrder[(j - h) as usize].assume_init() };
                proof {
                    lemma_bstart_mono(*ba, nblock as int, ro_jh as int * 256, (ro_jh as int + 1) * 256);
                    lemma_bstart_mono(*ba, nblock as int, vv as int * 256, (vv as int + 1) * 256);
                    lemma_shl8(ro_jh);
                    lemma_shl8((ro_jh + 1) as i32);
                    lemma_shl8(vv);
                    lemma_shl8((vv + 1) as i32);
                    assert(fa.m[(ro_jh + 1) * 256] == fa.m[(ro_jh + 1) * 256]);
                    assert(fa.m[ro_jh * 256] == fa.m[ro_jh * 256]);
                    assert(fa.m[(vv + 1) * 256] == fa.m[(vv + 1) * 256]);
                    assert(fa.m[vv * 256] == fa.m[vv * 256]);
                }
                let bf1: u32 = rd(ftab, ((ro_jh + 1) << 8u32) as usize, Tracked(&*fa))
                    - rd(ftab, (ro_jh << 8u32) as usize, Tracked(&*fa));
                let bf2: u32 = rd(ftab, ((vv + 1) << 8u32) as usize, Tracked(&*fa))
                    - rd(ftab, (vv << 8u32) as usize, Tracked(&*fa));
                if !(bf1 > bf2) {
                    break;
                }
                runningOrder[j as usize] = MaybeUninit::new(ro_jh);
                j = j - h;
                if j <= (h - 1) {
                    break;
                }
            }
            runningOrder[j as usize] = MaybeUninit::new(vv);
            i = i + 1;
        }
        if h == 1 {
            break;
        }
    }

    /* C, blocksort.c:865-867
   numQSorted = 0;

   for (i = 0; i <= 255; i++) {
    */
    numQSorted = 0;
    i = 0;
    while i <= 255
        invariant
            nb_ok(nblock as int),
            0 <= i <= 256,
            pa_ok(*pa, ptr, nblock as int),
            pa.n == old(pa).n,
            range_ok(*pa, 0, nblock as int - 1, nblock as int),
            buckets_ok_pt(*ba, *pa, nblock as int),
            bq_ok(*ba, block, *qa, quadrant, nblock as int),
            ba.n == old(ba).n,
            qa.n == old(qa).n,
            forall|t: int| #![trigger ba.m[t]] 0 <= t < nblock ==> ba.m[t] == old(ba).m[t],
            ftab_ok(*fa, ftab, *ba, nblock as int),
            fa.n == old(fa).n,
            ro_ok(runningOrder),
            forall|c: int| #![trigger bigDone[c]] 0 <= c < 256 ==> ini(bigDone[c])
                && (val(bigDone[c]) <==> exists|m: int| 0 <= m < i && val(runningOrder[m]) == c),
            0 <= numQSorted <= marked_sum(*fa, *ba, nblock as int, 65536),
            *budget >= 0,
        decreases 256 - i,
    {
        /* C, blocksort.c:875
      ss = runningOrder[i];
        */
        ss = unsafe { runningOrder[i as usize].assume_init() };

        /* C, blocksort.c:885-905
      for (j = 0; j <= 255; j++) {
         if (j != ss) {
            sb = (ss << 8) + j;
            if ( ! (ftab[sb] & SETMASK) ) {
               Int32 lo = ftab[sb]   & CLEARMASK;
               Int32 hi = (ftab[sb+1] & CLEARMASK) - 1;
               if (hi > lo) {
                  if (verb >= 4)
                     VPrintf4 ( "        qsort [0x%x, 0x%x]   "
                                "done %d   this %d\n",
                                ss, j, numQSorted, hi - lo + 1 );
                  mainQSort3 (
                     ptr, block, quadrant, nblock,
                     lo, hi, BZ_N_RADIX, budget
                  );
                  numQSorted += (hi - lo + 1);
                  if (*budget < 0) return;
               }
            }
            ftab[sb] |= SETMASK;
         }
      }
        */
        j = 0;
        while j <= 255
            invariant
                nb_ok(nblock as int),
                0 <= i <= 255,
                0 <= ss < 256,
                ss == val(runningOrder[i as int]),
                0 <= j <= 256,
                pa_ok(*pa, ptr, nblock as int),
                pa.n == old(pa).n,
                range_ok(*pa, 0, nblock as int - 1, nblock as int),
                buckets_ok_pt(*ba, *pa, nblock as int),
                bq_ok(*ba, block, *qa, quadrant, nblock as int),
                ba.n == old(ba).n,
                qa.n == old(qa).n,
                forall|t: int| #![trigger ba.m[t]] 0 <= t < nblock ==> ba.m[t] == old(ba).m[t],
                ftab_ok(*fa, ftab, *ba, nblock as int),
                fa.n == old(fa).n,
                ro_ok(runningOrder),
                forall|c: int| #![trigger bigDone[c]] 0 <= c < 256 ==> ini(bigDone[c])
                    && (val(bigDone[c]) <==> exists|m: int| 0 <= m < i && val(runningOrder[m]) == c),
                0 <= numQSorted <= marked_sum(*fa, *ba, nblock as int, 65536),
                *budget >= 0,
            decreases 256 - j,
        {
            if j != ss {
                assert((ss << 8u32) == ss * 256) by (bit_vector)
                    requires
                        0 <= ss < 256,
                ;
                sb = (ss << 8u32) + j;
                let fsb: u32 = rd(ftab, sb as usize, Tracked(&*fa));
                let ghost had_mask: bool = (fsb & SETMASK) != 0;
                let ghost mut added: int = 0;
                if (fsb & SETMASK) == 0u32 {
                    proof {
                        lemma_bstart_mono(*ba, nblock as int, 0, sb as int);
                        lemma_bstart_mono(*ba, nblock as int, sb as int, sb as int + 1);
                        lemma_bstart_mono(*ba, nblock as int, sb as int + 1, 65536);
                        lemma_marked_sum_bound(*fa, *ba, nblock as int, 65536);
                    }
                    let lo: i32 = (fsb & CLEARMASK) as i32;
                    let fsb1: u32 = rd(ftab, (sb + 1) as usize, Tracked(&*fa));
                    let hi: i32 = ((fsb1 & CLEARMASK) as i32) - 1;
                    if hi > lo {
                        let _ = verb >= 4;
                        let _ = hi - lo + 1;
                        let ghost pa_pre = *pa;
                        let sg = mainQSort3(
                            ptr,
                            block,
                            quadrant,
                            nblock,
                            lo,
                            hi,
                            BZ_N_RADIX,
                            budget,
                            Tracked(&mut *pa),
                            Tracked(&*ba),
                            Tracked(&*qa),
                        );
                        proof {
                            lemma_perm_bucket_preserves_buckets_ok_pt(*ba, pa_pre, *pa, sg@, nblock as int, sb as int);
                        }
                        numQSorted = numQSorted + (hi - lo + 1);
                        proof {
                            added = hi - lo + 1;
                        }
                        if *budget < 0 {
                            return;
                        }
                    }
                }
                let ghost fa_pre = *fa;
                let cur_fsb: u32 = rd(ftab, sb as usize, Tracked(&*fa));
                let new_fsb: u32 = cur_fsb | SETMASK;
                proof {
                    assert((new_fsb & CLEARMASK) == (cur_fsb & CLEARMASK)) by (bit_vector)
                        requires
                            new_fsb == (cur_fsb | (1u32 << 21)),
                    ;
                    assert((new_fsb & SETMASK) != 0) by (bit_vector)
                        requires
                            new_fsb == (cur_fsb | (1u32 << 21)),
                    ;
                }
                wr(ftab, sb as usize, new_fsb, Tracked(&mut *fa));
                proof {
                    lemma_marked_sum_set(fa_pre, *fa, *ba, nblock as int, sb as int, 65536);
                    if !had_mask {
                        assert(added <= cnt_from(*ba, nblock as int, 0, sb as int));
                    }
                }
            }
            j = j + 1;
        }

        /* C, blocksort.c:907
      AssertH ( !bigDone[ss], 1006 );
        */
        if unsafe { bigDone[ss as usize].assume_init() } {
            BZ2_bz__AssertH__fail(1006);
        }

        /* C, blocksort.c:916-933
      {
         for (j = 0; j <= 255; j++) {
            copyStart[j] =  ftab[(j << 8) + ss]     & CLEARMASK;
            copyEnd  [j] = (ftab[(j << 8) + ss + 1] & CLEARMASK) - 1;
         }
         for (j = ftab[ss << 8] & CLEARMASK; j < copyStart[ss]; j++) {
            k = ptr[j]-1; if (k < 0) k += nblock;
            c1 = block[k];
            if (!bigDone[c1])
               ptr[ copyStart[c1]++ ] = k;
         }
         for (j = (ftab[(ss+1) << 8] & CLEARMASK) - 1; j > copyEnd[ss]; j--) {
            k = ptr[j]-1; if (k < 0) k += nblock;
            c1 = block[k];
            if (!bigDone[c1])
               ptr[ copyEnd[c1]-- ] = k;
         }
      }
        */
        let ghost pa_pre_step2 = *pa;
        {
            j = 0;
            while j <= 255
                invariant
                    nb_ok(nblock as int),
                    0 <= ss < 256,
                    0 <= j <= 256,
                    ftab_ok(*fa, ftab, *ba, nblock as int),
                    forall|c: int|
                        #![trigger copyStart[c]]
                        #![trigger copyEnd[c]]
                        0 <= c < j ==> {
                            &&& ini(copyStart[c])
                            &&& ini(copyEnd[c])
                            &&& val(copyStart[c]) == bstart(*ba, nblock as int, c * 256 + ss)
                            &&& val(copyEnd[c]) == bstart(*ba, nblock as int, c * 256 + ss + 1) - 1
                        },
                decreases 256 - j,
            {
                assert((j << 8u32) == j * 256) by (bit_vector)
                    requires
                        0 <= j < 256,
                ;
                let idx_s: i32 = (j << 8u32) + ss;
                let f0: u32 = rd(ftab, idx_s as usize, Tracked(&*fa));
                let f1: u32 = rd(ftab, (idx_s + 1) as usize, Tracked(&*fa));
                proof {
                    lemma_bstart_mono(*ba, nblock as int, 0, idx_s as int);
                    lemma_bstart_mono(*ba, nblock as int, idx_s as int + 1, 65536);
                }
                copyStart[j as usize] = MaybeUninit::new((f0 & CLEARMASK) as i32);
                copyEnd[j as usize] = MaybeUninit::new(((f1 & CLEARMASK) as i32) - 1);
                j = j + 1;
            }
            proof {
                lemma_step2_init(*ba, pa_pre_step2, nblock as int, ss as int, bigDone, copyStart, copyEnd);
            }

            proof {
                lemma_shl8(ss);
                lemma_shl8((ss + 1) as i32);
            }
            let bb_lo_u: u32 = rd(ftab, (ss << 8u32) as usize, Tracked(&*fa));
            let bb_hi_u: u32 = rd(ftab, ((ss + 1) << 8u32) as usize, Tracked(&*fa));
            let ghost bb_hi_i: int = bstart(*ba, nblock as int, (ss as int + 1) * 256);
            proof {
                lemma_bstart_mono(*ba, nblock as int, 0, ss as int * 256);
                lemma_bstart_mono(*ba, nblock as int, ss as int * 256, ss as int * 256 + ss);
                lemma_bstart_mono(*ba, nblock as int, ss as int * 256 + ss, ss as int * 256 + ss + 1);
                lemma_bstart_mono(*ba, nblock as int, ss as int * 256 + ss + 1, (ss as int + 1) * 256);
                lemma_bstart_mono(*ba, nblock as int, (ss as int + 1) * 256, 65536);
            }

            j = (bb_lo_u & CLEARMASK) as i32;
            while j < unsafe { copyStart[ss as usize].assume_init() }
                invariant
                    nb_ok(nblock as int),
                    0 <= ss < 256,
                    pa_ok(*pa, ptr, nblock as int),
                    pa.n == old(pa).n,
                    bq_ok(*ba, block, *qa, quadrant, nblock as int),
                    step2_inv(*ba, pa_pre_step2, *pa, nblock as int, ss as int, bigDone, copyStart, copyEnd, j as int, bb_hi_i - 1),
                    bb_hi_i == bstart(*ba, nblock as int, (ss as int + 1) * 256),
                    ini(copyStart[ss as int]),
                    bstart(*ba, nblock as int, ss as int * 256) <= j <= val(copyStart[ss as int]),
                decreases nblock - j,
            {
                proof {
                    lemma_step2_bb_elem(*ba, pa_pre_step2, *pa, nblock as int, ss as int, bigDone, copyStart, copyEnd, j as int, bb_hi_i - 1, j as int);
                }
                let pj: u32 = rd(ptr, j as usize, Tracked(&*pa));
                k = (pj as i32) - 1;
                if k < 0 {
                    k = k + nblock;
                }
                assert(k as int == prev_pos(pj as int, nblock as int));
                c1 = rd(block, k as usize, Tracked(&*ba));
                let ghost p_old = *pa;
                let ghost cs_old = copyStart;
                assert(ini(bigDone[c1 as int])) by { reveal(step2_inv); }
                if !unsafe { bigDone[c1 as usize].assume_init() } {
                    proof {
                        lemma_step2_can_write(*ba, pa_pre_step2, *pa, nblock as int, ss as int, bigDone, copyStart, copyEnd, j as int, bb_hi_i - 1, j as int, c1 as int);
                    }
                    assert(ini(copyStart[c1 as int])) by { reveal(step2_inv); }
                    let wpos: i32 = unsafe { copyStart[c1 as usize].assume_init() };
                    copyStart[c1 as usize] = MaybeUninit::new(wpos + 1);
                    wr(ptr, wpos as usize, k as u32, Tracked(&mut *pa));
                }
                proof {
                    lemma_step2_step_lo(*ba, pa_pre_step2, p_old, *pa, nblock as int, ss as int, bigDone, cs_old, copyStart, copyEnd, j as int, bb_hi_i - 1, k as int, c1 as int);
                }
                j = j + 1;
            }

            let ghost j_lo_done: int = val(copyStart[ss as int]) as int;
            assert(j as int == j_lo_done);
            assert(val(copyEnd[ss as int]) <= bstart(*ba, nblock as int, (ss as int + 1) * 256) - 1) by {
                reveal(step2_inv);
            }

            j = ((bb_hi_u & CLEARMASK) as i32) - 1;
            while j > unsafe { copyEnd[ss as usize].assume_init() }
                invariant
                    nb_ok(nblock as int),
                    0 <= ss < 256,
                    pa_ok(*pa, ptr, nblock as int),
                    pa.n == old(pa).n,
                    bq_ok(*ba, block, *qa, quadrant, nblock as int),
                    step2_inv(*ba, pa_pre_step2, *pa, nblock as int, ss as int, bigDone, copyStart, copyEnd, j_lo_done, j as int),
                    j_lo_done == val(copyStart[ss as int]),
                    ini(copyEnd[ss as int]),
                    val(copyEnd[ss as int]) <= j <= bstart(*ba, nblock as int, (ss as int + 1) * 256) - 1,
                decreases j + 1,
            {
                proof {
                    lemma_step2_bb_elem(*ba, pa_pre_step2, *pa, nblock as int, ss as int, bigDone, copyStart, copyEnd, j_lo_done, j as int, j as int);
                }
                let pj: u32 = rd(ptr, j as usize, Tracked(&*pa));
                k = (pj as i32) - 1;
                if k < 0 {
                    k = k + nblock;
                }
                assert(k as int == prev_pos(pj as int, nblock as int));
                c1 = rd(block, k as usize, Tracked(&*ba));
                let ghost p_old = *pa;
                let ghost ce_old = copyEnd;
                assert(ini(bigDone[c1 as int])) by { reveal(step2_inv); }
                if !unsafe { bigDone[c1 as usize].assume_init() } {
                    proof {
                        lemma_step2_can_write(*ba, pa_pre_step2, *pa, nblock as int, ss as int, bigDone, copyStart, copyEnd, j_lo_done, j as int, j as int, c1 as int);
                    }
                    assert(ini(copyEnd[c1 as int])) by { reveal(step2_inv); }
                    let wpos: i32 = unsafe { copyEnd[c1 as usize].assume_init() };
                    copyEnd[c1 as usize] = MaybeUninit::new(wpos - 1);
                    wr(ptr, wpos as usize, k as u32, Tracked(&mut *pa));
                }
                proof {
                    lemma_step2_step_hi(*ba, pa_pre_step2, p_old, *pa, nblock as int, ss as int, bigDone, copyStart, ce_old, copyEnd, j_lo_done, j as int, k as int, c1 as int);
                }
                j = j - 1;
            }
            proof {
                assert(j as int == val(copyEnd[ss as int]) as int);
                lemma_step2_finish(*ba, pa_pre_step2, *pa, nblock as int, ss as int, bigDone, copyStart, copyEnd);
            }
        }

        /* C, blocksort.c:935-942
      AssertH ( (copyStart[ss]-1 == copyEnd[ss])
                ||
                (copyStart[ss] == 0 && copyEnd[ss] == nblock-1),
                1007 )
        */
        let cs_ss: i32 = unsafe { copyStart[ss as usize].assume_init() };
        let ce_ss: i32 = unsafe { copyEnd[ss as usize].assume_init() };
        if !((cs_ss - 1 == ce_ss) || (cs_ss == 0 && ce_ss == nblock - 1)) {
            BZ2_bz__AssertH__fail(1007);
        }

        /* C, blocksort.c:944
      for (j = 0; j <= 255; j++) ftab[(j << 8) + ss] |= SETMASK;
        */
        j = 0;
        while j <= 255
            invariant
                nb_ok(nblock as int),
                0 <= ss < 256,
                0 <= j <= 256,
                ftab_ok(*fa, ftab, *ba, nblock as int),
                fa.n == old(fa).n,
                0 <= numQSorted <= marked_sum(*fa, *ba, nblock as int, 65536),
            decreases 256 - j,
        {
            assert((j << 8u32) == j * 256) by (bit_vector)
                requires
                    0 <= j < 256,
            ;
            let idx_m: i32 = (j << 8u32) + ss;
            let ghost fa_pre = *fa;
            let cur_f: u32 = rd(ftab, idx_m as usize, Tracked(&*fa));
            let new_f: u32 = cur_f | SETMASK;
            proof {
                assert((new_f & CLEARMASK) == (cur_f & CLEARMASK)) by (bit_vector)
                    requires
                        new_f == (cur_f | (1u32 << 21)),
                ;
                assert((new_f & SETMASK) != 0) by (bit_vector)
                    requires
                        new_f == (cur_f | (1u32 << 21)),
                ;
            }
            wr(ftab, idx_m as usize, new_f, Tracked(&mut *fa));
            proof {
                lemma_cnt_from_bounds(*ba, nblock as int, 0, idx_m as int);
                lemma_marked_sum_set(fa_pre, *fa, *ba, nblock as int, idx_m as int, 65536);
            }
            j = j + 1;
        }

        /* C, blocksort.c:988-1007
      bigDone[ss] = True;

      if (i < 255) {
         Int32 bbStart  = ftab[ss << 8] & CLEARMASK;
         Int32 bbSize   = (ftab[(ss+1) << 8] & CLEARMASK) - bbStart;
         Int32 shifts   = 0;

         while ((bbSize >> shifts) > 65534) shifts++;

         for (j = bbSize-1; j >= 0; j--) {
            Int32 a2update     = ptr[bbStart + j];
            UInt16 qVal        = (UInt16)(j >> shifts);
            quadrant[a2update] = qVal;
            if (a2update < BZ_N_OVERSHOOT)
               quadrant[a2update + nblock] = qVal;
         }
         AssertH ( ((bbSize-1) >> shifts) <= 65535, 1002 );
      }
        */
        bigDone[ss as usize] = MaybeUninit::new(true);

        if i < 255 {
            proof {
                lemma_shl8(ss);
                lemma_shl8((ss + 1) as i32);
            }
            let bbStart: i32 = (rd(ftab, (ss << 8u32) as usize, Tracked(&*fa)) & CLEARMASK) as i32;
            let bbEnd: i32 = (rd(ftab, ((ss + 1) << 8u32) as usize, Tracked(&*fa)) & CLEARMASK) as i32;
            proof {
                lemma_bstart_mono(*ba, nblock as int, 0, ss as int * 256);
                lemma_bstart_mono(*ba, nblock as int, ss as int * 256, (ss as int + 1) * 256);
                lemma_bstart_mono(*ba, nblock as int, (ss as int + 1) * 256, 65536);
            }
            let bbSize: i32 = bbEnd - bbStart;
            let mut shifts: i32 = 0;

            while (bbSize >> (shifts as u32)) > 65534
                invariant
                    0 <= bbSize <= 899986,
                    0 <= shifts <= 4,
                decreases 4 - shifts,
            {
                proof {
                    lemma_step3_shifts(bbSize, shifts as u32, 0);
                }
                shifts = shifts + 1;
            }

            j = bbSize - 1;
            while j >= 0
                invariant
                    nb_ok(nblock as int),
                    0 <= bbStart,
                    0 <= bbSize <= 899986,
                    bbStart + bbSize <= nblock,
                    0 <= shifts <= 4,
                    (bbSize >> (shifts as u32)) <= 65534,
                    -1 <= j < bbSize,
                    pa_ok(*pa, ptr, nblock as int),
                    range_ok(*pa, 0, nblock as int - 1, nblock as int),
                    bq_ok(*ba, block, *qa, quadrant, nblock as int),
                    qa.n == old(qa).n,
                decreases j + 1,
            {
                let a2update: i32 = rd(ptr, (bbStart + j) as usize, Tracked(&*pa)) as i32;
                proof {
                    lemma_step3_shifts(bbSize, shifts as u32, j);
                }
                let qVal: u16 = (j >> (shifts as u32)) as u16;
                wr(quadrant, a2update as usize, qVal, Tracked(&mut *qa));
                if a2update < BZ_N_OVERSHOOT {
                    wr(quadrant, (a2update + nblock) as usize, qVal, Tracked(&mut *qa));
                }
                j = j - 1;
            }
            proof {
                lemma_step3_shifts(bbSize, shifts as u32, 0);
            }
            if !(((bbSize - 1) >> (shifts as u32)) <= 65535) {
                BZ2_bz__AssertH__fail(1002);
            }
        }

        i = i + 1;
    }

    /* C, blocksort.c:1011-1013
   if (verb >= 4)
      VPrintf3 ( "        %d pointers, %d sorted, %d scanned\n",
                 nblock, numQSorted, nblock - numQSorted );
    */
    if verb >= 4 {
        proof {
            lemma_marked_sum_bound(*fa, *ba, nblock as int, 65536);
            lemma_bstart_mono(*ba, nblock as int, 0, 65536);
        }
        let _ = nblock - numQSorted;
    }
}

} // verus!
