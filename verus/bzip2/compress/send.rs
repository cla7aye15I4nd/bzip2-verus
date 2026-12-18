// sendMTFValues (compress.c:234-598 of build/compress/src, the patched tree),
// translated statement by statement. The C is in the comments, with
// file:line, above the Rust that translates it.
use crate::arr::{self, carve, rd, uncarve, wr, Arr};
use crate::bits::*;
use crate::estate::*;
use core::mem::MaybeUninit;
use verus_huffman::huffman::{self as huf, BZ2_hbAssignCodes, BZ2_hbMakeCodeLengths};
use verus_huffman::sum::{self as hsum, sumf};
use vstd::arithmetic::power2::{lemma2_to64, pow2};
use vstd::layout::{align_of, size_of, valid_layout};
use vstd::prelude::*;
use vstd::raw_ptr::*;

verus! {

broadcast use {vstd::raw_ptr::group_raw_ptr_axioms, vstd::layout::layout_of_primitives};

// bzlib_private.h:122-123, compress.c:235-236
pub const BZ_G_SIZE: i32 = 50;

pub const BZ_N_ITERS: i32 = 4;

pub const BZ_LESSER_ICOST: i32 = 0;

pub const BZ_GREATER_ICOST: i32 = 15;

// ---------------------------------------------------------------------------
// The statement
// ---------------------------------------------------------------------------

/// The most bits sendMTFValues writes for nMTF symbols: 272 for the mapping
/// table, 18 + 6 per selector (at most nMTF selectors), 6 * (5 + 33 * 258)
/// for the coding tables, 17 per symbol.
pub open spec fn send_bits(nMTF: int) -> int {
    51404 + 23 * nMTF
}

/// The state in which BZ2_compressBlock calls sendMTFValues: what
/// generateMTFValues left (mtfv[0 .. nMTF) below EOB + 1, mtfFreq[0 .. EOB]),
/// and a bit writer with room for send_bits(nMTF) bits.
pub open spec fn send_pre(e: EState, lo: Arr<u16>, z: Arr<u8>, nb: int) -> bool {
    &&& lo.wf()
    &&& lo.base == e.mtfv
    &&& ini(e.nMTF)
    &&& 1 <= val(e.nMTF) <= 900000
    &&& val(e.nMTF) <= lo.n
    &&& ini(e.nInUse)
    &&& 0 <= val(e.nInUse) <= 256
    &&& forall|c: int|
        #![trigger lo.m[c]]
        0 <= c < val(e.nMTF) ==> lo.init(c) && (lo.val(c) as int) <= val(e.nInUse) + 1
    &&& forall|k: int|
        #![trigger e.mtfFreq[k]]
        0 <= k < val(e.nInUse) + 2 ==> ini(e.mtfFreq[k]) && 0 <= val(e.mtfFreq[k]) <= val(e.nMTF)
    &&& ini(e.verbosity)
    &&& bw(e, z, nb)
    &&& send_bits(val(e.nMTF) as int) <= room(e, z, nb)
}

/// The fields sendMTFValues writes; the others are unchanged.
pub open spec fn send_frame(a: EState, b: EState) -> bool {
    b == EState {
        selector: b.selector,
        selectorMtf: b.selectorMtf,
        len: b.len,
        code: b.code,
        rfreq: b.rfreq,
        len_pack: b.len_pack,
        numZ: b.numZ,
        bsBuff: b.bsBuff,
        bsLive: b.bsLive,
        ..a
    }
}

/// Before the bit writer is used: the frame, and the bit writer unchanged.
pub open spec fn pre_frame(a: EState, b: EState) -> bool {
    &&& send_frame(a, b)
    &&& b.numZ == a.numZ
    &&& b.bsBuff == a.bsBuff
    &&& b.bsLive == a.bsLive
}

/// row[0 .. k) is written, each value in lo ..= hi.
pub open spec fn row_u8(row: [MaybeUninit<u8>; 258], k: int, lo: int, hi: int) -> bool {
    forall|v: int| #![trigger row[v]] 0 <= v < k ==> ini(row[v]) && lo <= val(row[v]) as int <= hi
}

/// row[0 .. k) is written, each value in lo ..= hi.
pub open spec fn row_i32(row: [MaybeUninit<i32>; 258], k: int, lo: int, hi: int) -> bool {
    forall|v: int| #![trigger row[v]] 0 <= v < k ==> ini(row[v]) && lo <= val(row[v]) as int <= hi
}

/// Frequency term for 1-indexed `sumf` over a row of `rfreq`.
pub open spec fn row_freq_term(row: [MaybeUninit<i32>; 258]) -> spec_fn(int) -> int {
    |x: int| val(row[x - 1]) as int
}

proof fn lemma_sum_plus2(f: spec_fn(int) -> int, g: spec_fn(int) -> int, k: int)
    requires
        k >= 0,
        forall|x: int| 1 <= x <= k ==> #[trigger] g(x) == f(x) + 2,
    ensures
        sumf(g, k) == sumf(f, k) + 2 * k,
    decreases k,
{
    if k > 0 {
        lemma_sum_plus2(f, g, k - 1);
    }
}

/// Verified adapter calling `verus_huffman::huffman::BZ2_hbMakeCodeLengths` on
/// stack/struct array rows of 258 elements.
#[verifier::exec_allows_no_decreases_clause]
fn hbMakeCodeLengths_row(
    len: &mut [MaybeUninit<u8>; 258],
    freq: &[MaybeUninit<i32>; 258],
    alphaSize: i32,
    maxLen: i32,
)
    requires
        2 <= alphaSize <= 258,
        1 <= maxLen <= 20,
        row_i32(*freq, alphaSize as int, 0, 900000),
        sumf(row_freq_term(*freq), alphaSize as int) <= 900000,
    ensures
        row_u8(*final(len), alphaSize as int, 1, maxLen as int),
{
    let align_i32 = core::mem::align_of::<i32>();
    vstd::layout::layout_for_type_is_valid::<i32>();
    proof {
        broadcast use {vstd::layout::align_properties, vstd::layout::align_nonzero};
        assert(align_i32 <= 4) by (nonlinear_arith)
            requires
                4int % (align_i32 as int) == 0,
                align_i32 > 0,
        ;
        assert(isize::MAX >= 32767);
        assert((isize::MAX as int) % (align_i32 as int) < (align_i32 as int));
        assert(valid_layout(258usize, 1usize));
        assert(valid_layout(1032usize, align_i32));
    }
    let (len_raw_ptr, Tracked(len_raw), Tracked(len_dealloc)) = allocate(258, 1);
    let (freq_raw_ptr, Tracked(freq_raw), Tracked(freq_dealloc)) = allocate(1032, align_i32);
    let freq_ptr: *mut i32 = freq_raw_ptr as *mut i32;
    let tracked mut lp: Arr<u8>;
    let tracked mut fp: Arr<i32>;
    proof {
        broadcast use {vstd::layout::align_of_u8, vstd::layout::align_properties, vstd::layout::align_nonzero};
        lp = carve::<u8>(len_raw, len_raw_ptr, 258nat);
        fp = carve::<i32>(freq_raw, freq_ptr, 258nat);
    }
    let mut k: i32 = 0;
    while k < alphaSize
        invariant
            0 <= k <= alphaSize,
            2 <= alphaSize <= 258,
            row_i32(*freq, alphaSize as int, 0, 900000),
            fp.wf(),
            fp.base == freq_ptr,
            fp.n == 258,
            forall|q: int|
                #![trigger fp.m[q]]
                0 <= q < k ==> fp.init(q) && fp.val(q) == val(freq[q]),
        decreases alphaSize - k,
    {
        let v: i32 = at(freq, k as usize);
        wr(freq_ptr, k as usize, v, Tracked(&mut fp));
        k = k + 1;
    }
    proof {
        lemma_sum_plus2(row_freq_term(*freq), huf::fterm(fp), alphaSize as int);
        assert(huf::freq_ok(fp, alphaSize as int));
    }
    BZ2_hbMakeCodeLengths(len_raw_ptr, freq_ptr, alphaSize, maxLen, Tracked(&mut lp), Tracked(&fp));
    k = 0;
    while k < alphaSize
        invariant
            0 <= k <= alphaSize,
            2 <= alphaSize <= 258,
            1 <= maxLen <= 20,
            lp.wf(),
            lp.base == len_raw_ptr,
            lp.n == 258,
            forall|q: int|
                #![trigger lp.m[q]]
                0 <= q < alphaSize ==> lp.init(q) && 1 <= lp.val(q) <= maxLen,
            row_u8(*len, k as int, 1, maxLen as int),
        decreases alphaSize - k,
    {
        let v: u8 = rd(len_raw_ptr, k as usize, Tracked(&lp));
        len[k as usize] = mk(v);
        k = k + 1;
    }
    let tracked len_raw_back = uncarve(lp);
    let tracked freq_raw_back = uncarve(fp);
    deallocate(len_raw_ptr, 258, 1, Tracked(len_raw_back), Tracked(len_dealloc));
    deallocate(freq_raw_ptr, 1032, align_i32, Tracked(freq_raw_back), Tracked(freq_dealloc));
}

/// Verified adapter calling `verus_huffman::huffman::BZ2_hbAssignCodes` on
/// stack/struct array rows of 258 elements.
fn hbAssignCodes_row(
    code: &mut [MaybeUninit<i32>; 258],
    length: &[MaybeUninit<u8>; 258],
    minLen: i32,
    maxLen: i32,
    alphaSize: i32,
)
    requires
        1 <= alphaSize <= 258,
        1 <= minLen <= maxLen <= 20,
        row_u8(*length, alphaSize as int, minLen as int, maxLen as int),
    ensures
        row_i32(*final(code), alphaSize as int, 0, 0x2000_0000 - 1),
{
    let align_i32 = core::mem::align_of::<i32>();
    vstd::layout::layout_for_type_is_valid::<i32>();
    proof {
        broadcast use {vstd::layout::align_properties, vstd::layout::align_nonzero};
        assert(align_i32 <= 4) by (nonlinear_arith)
            requires
                4int % (align_i32 as int) == 0,
                align_i32 > 0,
        ;
        assert(isize::MAX >= 32767);
        assert((isize::MAX as int) % (align_i32 as int) < (align_i32 as int));
        assert(valid_layout(258usize, 1usize));
        assert(valid_layout(1032usize, align_i32));
    }
    let (code_raw_ptr, Tracked(code_raw), Tracked(code_dealloc)) = allocate(1032, align_i32);
    let (len_raw_ptr, Tracked(len_raw), Tracked(len_dealloc)) = allocate(258, 1);
    let code_ptr: *mut i32 = code_raw_ptr as *mut i32;
    let tracked mut cp: Arr<i32>;
    let tracked mut lp: Arr<u8>;
    proof {
        broadcast use {vstd::layout::align_of_u8, vstd::layout::align_properties, vstd::layout::align_nonzero};
        cp = carve::<i32>(code_raw, code_ptr, 258nat);
        lp = carve::<u8>(len_raw, len_raw_ptr, 258nat);
    }
    let mut k: i32 = 0;
    while k < alphaSize
        invariant
            0 <= k <= alphaSize,
            1 <= alphaSize <= 258,
            1 <= minLen <= maxLen <= 20,
            row_u8(*length, alphaSize as int, minLen as int, maxLen as int),
            lp.wf(),
            lp.base == len_raw_ptr,
            lp.n == 258,
            forall|q: int|
                #![trigger lp.m[q]]
                0 <= q < k ==> lp.init(q) && minLen <= lp.val(q) <= maxLen,
        decreases alphaSize - k,
    {
        let v: u8 = at(length, k as usize);
        wr(len_raw_ptr, k as usize, v, Tracked(&mut lp));
        k = k + 1;
    }
    BZ2_hbAssignCodes(code_ptr, len_raw_ptr, minLen, maxLen, alphaSize, Tracked(&mut cp), Tracked(&lp));
    k = 0;
    while k < alphaSize
        invariant
            0 <= k <= alphaSize,
            1 <= alphaSize <= 258,
            cp.wf(),
            cp.base == code_ptr,
            cp.n == 258,
            forall|q: int|
                #![trigger cp.m[q]]
                0 <= q < alphaSize ==> cp.init(q) && 0 <= cp.val(q) < 0x2000_0000,
            row_i32(*code, k as int, 0, 0x2000_0000 - 1),
        decreases alphaSize - k,
    {
        let v: i32 = rd(code_ptr, k as usize, Tracked(&cp));
        code[k as usize] = mk(v);
        k = k + 1;
    }
    let tracked code_raw_back = uncarve(cp);
    let tracked len_raw_back = uncarve(lp);
    deallocate(code_raw_ptr, 1032, align_i32, Tracked(code_raw_back), Tracked(code_dealloc));
    deallocate(len_raw_ptr, 258, 1, Tracked(len_raw_back), Tracked(len_dealloc));
}

/// Rows [0, ng) of len: [0, a) written, values in lo ..= hi.
pub open spec fn lens_ok(e: EState, ng: int, a: int, lo: int, hi: int) -> bool {
    forall|t: int| #![trigger e.len[t]] 0 <= t < ng ==> row_u8(e.len[t], a, lo, hi)
}

/// Rows [0, ng) of rfreq: [0, a) written, values in 0 ..= hi, and row sum <= hi.
pub open spec fn rfreq_ok(e: EState, ng: int, a: int, hi: int) -> bool {
    forall|t: int|
        #![trigger e.rfreq[t]]
        0 <= t < ng ==> {
            &&& row_i32(e.rfreq[t], a, 0, hi)
            &&& sumf(row_freq_term(e.rfreq[t]), a) <= hi
        }
}

/// Rows [0, ng) of code: [0, a) written.
pub open spec fn codes_ok(e: EState, ng: int, a: int) -> bool {
    forall|t: int|
        #![trigger e.code[t]]
        0 <= t < ng ==> forall|v: int| #![trigger e.code[t][v]] 0 <= v < a ==> ini(e.code[t][v])
}

/// len_pack[0 .. a) written.
pub open spec fn pack_ok(e: EState, a: int) -> bool {
    forall|v: int|
        #![trigger e.len_pack[v]]
        0 <= v < a ==> ini(e.len_pack[v][0]) && ini(e.len_pack[v][1]) && ini(e.len_pack[v][2])
}

/// selector[0 .. n) written, each below ng.
pub open spec fn sels_ok(e: EState, n: int, ng: int) -> bool {
    forall|k: int|
        #![trigger e.selector[k]]
        0 <= k < n ==> ini(e.selector[k]) && (val(e.selector[k]) as int) < ng
}

/// selectorMtf[0 .. n) written, each below ng.
pub open spec fn selmtf_ok(e: EState, n: int, ng: int) -> bool {
    forall|k: int|
        #![trigger e.selectorMtf[k]]
        0 <= k < n ==> ini(e.selectorMtf[k]) && (val(e.selectorMtf[k]) as int) < ng
}

/// n selectors for nMTF symbols: n = ceil(nMTF / 50).
pub open spec fn nsel_ok(n: int, nMTF: int) -> bool {
    1 <= n && 50 * n - 50 < nMTF <= 50 * n
}

/// The groups of 50 symbols: after n groups, gs = min(50 n, nMTF).
pub open spec fn groups(gs: int, n: int, nMTF: int) -> bool {
    &&& 0 <= n
    &&& gs == (if 50 * n < nMTF {
        50 * n
    } else {
        nMTF
    })
    &&& n >= 1 ==> 50 * n - 50 < nMTF
}

/// pos[0 .. N) holds every value below N.
pub open spec fn has6(p: [MaybeUninit<u8>; 6], N: int, v: int) -> bool {
    exists|t: int| #![trigger p[t]] 0 <= t < N && ini(p[t]) && val(p[t]) as int == v
}

pub open spec fn pos_ok(p: [MaybeUninit<u8>; 6], N: int) -> bool {
    &&& 0 <= N <= 6
    &&& forall|t: int| #![trigger p[t]] 0 <= t < N ==> ini(p[t])
    &&& forall|v: int| 0 <= v < N ==> #[trigger] has6(p, N, v)
}

// ---------------------------------------------------------------------------
// sendMTFValues
// ---------------------------------------------------------------------------

/* C, compress.c:234-259
/*---------------------------------------------------*/
#define BZ_LESSER_ICOST  0
#define BZ_GREATER_ICOST 15

static
void sendMTFValues ( EState* s )
{
   Int32 v, t, i, j, gs, ge, totc, bt, bc, iter;
   Int32 nSelectors, alphaSize, minLen, maxLen, selCtr;
   Int32 nGroups, nBytes;

   /*--
   UChar  len [BZ_N_GROUPS][BZ_MAX_ALPHA_SIZE];
   is a global since the decoder also needs it.

   Int32  code[BZ_N_GROUPS][BZ_MAX_ALPHA_SIZE];
   Int32  rfreq[BZ_N_GROUPS][BZ_MAX_ALPHA_SIZE];
   are also globals only used in this proc.
   Made global to keep stack frame size small.
   --*/


   UInt16 cost[BZ_N_GROUPS];
   Int32  fave[BZ_N_GROUPS];

   UInt16* mtfv = s->mtfv;
*/
#[verifier::loop_isolation(false)]
#[verifier::rlimit(400)]
pub fn sendMTFValues(
    s: *mut EState,
    Tracked(sp): Tracked<&mut PointsTo<EState>>,
    Tracked(lo): Tracked<&Arr<u16>>,
    Tracked(z): Tracked<&mut Arr<u8>>,
    Ghost(nb): Ghost<int>,
)
    requires
        old(sp).ptr() == s,
        old(sp).is_init(),
        send_pre(old(sp).value(), *lo, *old(z), nb),
    ensures
        final(sp).ptr() == s,
        final(sp).is_init(),
        send_frame(old(sp).value(), final(sp).value()),
        bw(final(sp).value(), *final(z), nb),
        bits(final(sp).value()) <= bits(old(sp).value()) + send_bits(val(old(sp).value().nMTF) as int),
        same_below(*old(z), *final(z), nb),
{
    let s: &mut EState = ptr_mut_ref(s, Tracked(&mut *sp));
    let ghost e0 = *s;
    let ghost z0 = *z;
    let ghost nM = val(e0.nMTF) as int;
    let ghost B0 = bits(e0);
    let ghost NI = val(e0.nInUse) as int;

    // Rust needs a value for a local that a loop assigns; the C assigns
    // each of these before it reads it.
    let mut v: i32;
    let mut t: i32;
    let mut i: i32;
    let mut j: i32;
    let mut gs: i32;
    let mut ge: i32;
    let mut totc: i32;
    let mut bt: i32;
    let mut bc: i32;
    let mut iter: i32;
    let mut nSelectors: i32 = 0;
    let alphaSize: i32;
    let mut minLen: i32;
    let mut maxLen: i32;
    let mut selCtr: i32;
    let nGroups: i32;
    let mut nBytes: i32;
    let mut cost: [MaybeUninit<u16>; 6] = [MaybeUninit::uninit();6];
    let mut fave: [MaybeUninit<i32>; 6] = [MaybeUninit::uninit();6];
    let mtfv: *mut u16 = s.mtfv;

    /* C, compress.c:261-264
   if (s->verbosity >= 3)
      VPrintf3( "      %d in block, %d after MTF & 1-2 coding, "
                "%d+2 syms in use\n",
                s->nblock, s->nMTF, s->nInUse );
    */
    // VPrintf: no output (as with BZ_NO_STDIO); the arguments are read.
    if fld(&s.verbosity) >= 3 {
        let _ = (s.nblock, fld(&s.nMTF), fld(&s.nInUse));
    }

    /* C, compress.c:266-269
   alphaSize = s->nInUse+2;
   for (t = 0; t < BZ_N_GROUPS; t++)
      for (v = 0; v < alphaSize; v++)
         s->len[t][v] = BZ_GREATER_ICOST;
    */
    alphaSize = fld(&s.nInUse) + 2;
    t = 0;
    while t < BZ_N_GROUPS as i32
        invariant
            0 <= t <= 6,
            pre_frame(e0, *s),
            lens_ok(*s, t as int, alphaSize as int, 0, 17),
        decreases 6 - t,
    {
        v = 0;
        while v < alphaSize
            invariant
                0 <= t < 6,
                0 <= v <= alphaSize,
                pre_frame(e0, *s),
                lens_ok(*s, t as int, alphaSize as int, 0, 17),
                row_u8(s.len[t as int], v as int, 0, 17),
            decreases alphaSize - v,
        {
            s.len[t as usize][v as usize] = mk(BZ_GREATER_ICOST as u8);
            v = v + 1;
        }
        t = t + 1;
    }

    /* C, compress.c:271-277
   /*--- Decide how many coding tables to use ---*/
   AssertH ( s->nMTF > 0, 3001 );
   if (s->nMTF < 200)  nGroups = 2; else
   if (s->nMTF < 600)  nGroups = 3; else
   if (s->nMTF < 1200) nGroups = 4; else
   if (s->nMTF < 2400) nGroups = 5; else
                       nGroups = 6;
    */
    if !(fld(&s.nMTF) > 0) {
        unreached::<()>();
    }
    if fld(&s.nMTF) < 200 {
        nGroups = 2;
    } else if fld(&s.nMTF) < 600 {
        nGroups = 3;
    } else if fld(&s.nMTF) < 1200 {
        nGroups = 4;
    } else if fld(&s.nMTF) < 2400 {
        nGroups = 5;
    } else {
        nGroups = 6;
    }

    /* C, compress.c:279-285
   /*--- Generate an initial set of coding tables ---*/
   {
      Int32 nPart, remF, tFreq, aFreq;

      nPart = nGroups;
      remF  = s->nMTF;
      gs = 0;
    */
    {
        let mut nPart: i32;
        let mut remF: i32;
        let mut tFreq: i32;
        let mut aFreq: i32;
        nPart = nGroups;
        remF = fld(&s.nMTF);
        gs = 0;
        /* C, compress.c:286
      while (nPart > 0) {
        */
        while nPart > 0
            invariant
                0 <= nPart <= nGroups,
                0 <= gs <= alphaSize,
                -nM < remF <= nM,
                pre_frame(e0, *s),
                lens_ok(*s, 6, alphaSize as int, 0, 17),
            decreases nPart,
        {
            /* C, compress.c:287-293
         tFreq = remF / nPart;
         ge = gs-1;
         aFreq = 0;
         while (aFreq < tFreq && ge < alphaSize-1) {
            ge++;
            aFreq += s->mtfFreq[ge];
         }
            */
            tFreq = remF / nPart;
            // Ghost: Rust's and C's / round towards 0; nPart is one of 1 .. 6.
            assert((remF >= 0 ==> 0 <= tFreq <= remF) && (remF < 0 ==> tFreq <= 0)) by {
                if nPart == 1 {
                } else if nPart == 2 {
                } else if nPart == 3 {
                } else if nPart == 4 {
                } else if nPart == 5 {
                } else {
                }
            }
            ge = gs - 1;
            aFreq = 0;
            while aFreq < tFreq && ge < alphaSize - 1
                invariant
                    gs - 1 <= ge <= alphaSize - 1,
                    0 <= aFreq,
                    aFreq == 0 || aFreq < tFreq + nM,
                    tFreq <= 0 ==> aFreq == 0,
                    ge >= gs ==> aFreq >= val(s.mtfFreq[ge as int]),
                    pre_frame(e0, *s),
                decreases alphaSize - 1 - ge,
            {
                ge = ge + 1;
                aFreq = aFreq + at(&s.mtfFreq, ge as usize);
            }

            /* C, compress.c:295-300
         if (ge > gs
             && nPart != nGroups && nPart != 1
             && ((nGroups-nPart) % 2 == 1)) {
            aFreq -= s->mtfFreq[ge];
            ge--;
         }
            */
            if ge > gs && nPart != nGroups && nPart != 1 && ((nGroups - nPart) % 2 == 1) {
                aFreq = aFreq - at(&s.mtfFreq, ge as usize);
                ge = ge - 1;
            }

            /* C, compress.c:302-306
         if (s->verbosity >= 3)
            VPrintf5( "      initial group %d, [%d .. %d], "
                      "has %d syms (%4.1f%%)\n",
                      nPart, gs, ge, aFreq,
                      (100.0 * (float)aFreq) / (float)(s->nMTF) );
            */
            // The float argument is not computed (no float in the translation).
            if fld(&s.verbosity) >= 3 {
                let _ = (nPart, gs, ge, aFreq, fld(&s.nMTF));
            }

            /* C, compress.c:308-311
         for (v = 0; v < alphaSize; v++)
            if (v >= gs && v <= ge)
               s->len[nPart-1][v] = BZ_LESSER_ICOST; else
               s->len[nPart-1][v] = BZ_GREATER_ICOST;
            */
            v = 0;
            while v < alphaSize
                invariant
                    1 <= nPart <= nGroups,
                    0 <= v <= alphaSize,
                    pre_frame(e0, *s),
                    forall|t2: int|
                        #![trigger s.len[t2]]
                        0 <= t2 < 6 && t2 != nPart - 1 ==> row_u8(s.len[t2], alphaSize as int, 0, 17),
                    row_u8(s.len[nPart - 1], v as int, 0, 17),
                decreases alphaSize - v,
            {
                if v >= gs && v <= ge {
                    s.len[(nPart - 1) as usize][v as usize] = mk(BZ_LESSER_ICOST as u8);
                } else {
                    s.len[(nPart - 1) as usize][v as usize] = mk(BZ_GREATER_ICOST as u8);
                }
                v = v + 1;
            }

            /* C, compress.c:313-317
         nPart--;
         gs = ge+1;
         remF -= aFreq;
      }
   }
            */
            nPart = nPart - 1;
            gs = ge + 1;
            remF = remF - aFreq;
        }
    }

    /* C, compress.c:319-322
   /*---
      Iterate up to BZ_N_ITERS times to improve the tables.
   ---*/
   for (iter = 0; iter < BZ_N_ITERS; iter++) {
    */
    iter = 0;
    while iter < BZ_N_ITERS
        invariant
            0 <= iter <= BZ_N_ITERS,
            pre_frame(e0, *s),
            lens_ok(*s, nGroups as int, alphaSize as int, 0, 17),
            iter > 0 ==> lens_ok(*s, nGroups as int, alphaSize as int, 1, 17),
            iter > 0 ==> nsel_ok(nSelectors as int, nM),
            iter > 0 ==> sels_ok(*s, nSelectors as int, nGroups as int),
        decreases BZ_N_ITERS - iter,
    {
        /* C, compress.c:324
      for (t = 0; t < BZ_N_GROUPS; t++) fave[t] = 0;
        */
        t = 0;
        while t < BZ_N_GROUPS as i32
            invariant
                0 <= t <= 6,
                forall|k: int| #![trigger fave[k]] 0 <= k < t ==> ini(fave[k]) && val(fave[k]) == 0,
            decreases 6 - t,
        {
            fave[t as usize] = mk(0);
            t = t + 1;
        }

        /* C, compress.c:326-328
      for (t = 0; t < nGroups; t++)
         for (v = 0; v < alphaSize; v++)
            s->rfreq[t][v] = 0;
        */
        t = 0;
        while t < nGroups
            invariant
                0 <= t <= nGroups,
                pre_frame(e0, *s),
                lens_ok(*s, nGroups as int, alphaSize as int, 0, 17),
                iter > 0 ==> lens_ok(*s, nGroups as int, alphaSize as int, 1, 17),
                rfreq_ok(*s, t as int, alphaSize as int, 0),
            decreases nGroups - t,
        {
            v = 0;
            while v < alphaSize
                invariant
                    0 <= t < nGroups,
                    0 <= v <= alphaSize,
                    pre_frame(e0, *s),
                    lens_ok(*s, nGroups as int, alphaSize as int, 0, 17),
                    iter > 0 ==> lens_ok(*s, nGroups as int, alphaSize as int, 1, 17),
                    rfreq_ok(*s, t as int, alphaSize as int, 0),
                    row_i32(s.rfreq[t as int], v as int, 0, 0),
                    sumf(row_freq_term(s.rfreq[t as int]), v as int) == 0,
                decreases alphaSize - v,
            {
                let ghost prev_row = s.rfreq[t as int];
                s.rfreq[t as usize][v as usize] = mk(0);
                proof {
                    hsum::lemma_sum_ext(row_freq_term(prev_row), row_freq_term(s.rfreq[t as int]), v as int);
                }
                v = v + 1;
            }
            t = t + 1;
        }

        /* C, compress.c:330-340
      /*---
        Set up an auxiliary length table which is used to fast-track
	the common case (nGroups == 6).
      ---*/
      if (nGroups == 6) {
         for (v = 0; v < alphaSize; v++) {
            s->len_pack[v][0] = (s->len[1][v] << 16) | s->len[0][v];
            s->len_pack[v][1] = (s->len[3][v] << 16) | s->len[2][v];
            s->len_pack[v][2] = (s->len[5][v] << 16) | s->len[4][v];
	 }
      }
        */
        // UChar << 16 is an int shift (no sign bit reached: the value is
        // below 2^8); the int result is converted to UInt32.
        if nGroups == 6 {
            v = 0;
            while v < alphaSize
                invariant
                    0 <= v <= alphaSize,
                    pre_frame(e0, *s),
                    lens_ok(*s, nGroups as int, alphaSize as int, 0, 17),
                    iter > 0 ==> lens_ok(*s, nGroups as int, alphaSize as int, 1, 17),
                    rfreq_ok(*s, nGroups as int, alphaSize as int, 0),
                    pack_ok(*s, v as int),
                decreases alphaSize - v,
            {
                let l0: i32 = at(&s.len[0], v as usize) as i32;
                let l1: i32 = at(&s.len[1], v as usize) as i32;
                let l2: i32 = at(&s.len[2], v as usize) as i32;
                let l3: i32 = at(&s.len[3], v as usize) as i32;
                let l4: i32 = at(&s.len[4], v as usize) as i32;
                let l5: i32 = at(&s.len[5], v as usize) as i32;
                assert(0 <= l1 < 0x8000 && 0 <= l3 < 0x8000 && 0 <= l5 < 0x8000);
                s.len_pack[v as usize][0] = mk(#[verifier::truncate] (((l1 << 16i32) | l0) as u32));
                s.len_pack[v as usize][1] = mk(#[verifier::truncate] (((l3 << 16i32) | l2) as u32));
                s.len_pack[v as usize][2] = mk(#[verifier::truncate] (((l5 << 16i32) | l4) as u32));
                v = v + 1;
            }
        }

        /* C, compress.c:342-350
      nSelectors = 0;
      totc = 0;
      gs = 0;
      while (True) {

         /*--- Set group start & end marks. --*/
         if (gs >= s->nMTF) break;
         ge = gs + BZ_G_SIZE - 1;
         if (ge >= s->nMTF) ge = s->nMTF-1;
        */
        nSelectors = 0;
        totc = 0;
        gs = 0;
        loop
            invariant
                groups(gs as int, nSelectors as int, nM),
                0 <= totc <= 65535 * nSelectors,
                forall|k: int|
                    #![trigger fave[k]]
                    0 <= k < 6 ==> ini(fave[k]) && 0 <= val(fave[k]) <= nSelectors,
                pre_frame(e0, *s),
                lens_ok(*s, nGroups as int, alphaSize as int, 0, 17),
                iter > 0 ==> lens_ok(*s, nGroups as int, alphaSize as int, 1, 17),
                rfreq_ok(*s, nGroups as int, alphaSize as int, gs as int),
                nGroups == 6 ==> pack_ok(*s, alphaSize as int),
                sels_ok(*s, nSelectors as int, nGroups as int),
            decreases nM - gs,
        {
            if gs >= fld(&s.nMTF) {
                break;
            }
            ge = gs + BZ_G_SIZE - 1;
            if ge >= fld(&s.nMTF) {
                ge = fld(&s.nMTF) - 1;
            }

            /* C, compress.c:352-356
         /*--
            Calculate the cost of this group as coded
            by each of the coding tables.
         --*/
         for (t = 0; t < BZ_N_GROUPS; t++) cost[t] = 0;
            */
            t = 0;
            while t < BZ_N_GROUPS as i32
                invariant
                    0 <= t <= 6,
                    forall|k: int| #![trigger cost[k]] 0 <= k < t ==> ini(cost[k]),
                decreases 6 - t,
            {
                cost[t as usize] = mk(0);
                t = t + 1;
            }

            /* C, compress.c:358-385
         if (nGroups == 6 && 50 == ge-gs+1) {
            /*--- fast track the common case ---*/
            register UInt32 cost01, cost23, cost45;
            register UInt16 icv;
            cost01 = cost23 = cost45 = 0;

#           define BZ_ITER(nn)                \
               icv = mtfv[gs+(nn)];           \
               cost01 += s->len_pack[icv][0]; \
               cost23 += s->len_pack[icv][1]; \
               cost45 += s->len_pack[icv][2]; \

            BZ_ITER(0);  BZ_ITER(1);  BZ_ITER(2);  BZ_ITER(3);  BZ_ITER(4);
            ...
            BZ_ITER(45); BZ_ITER(46); BZ_ITER(47); BZ_ITER(48); BZ_ITER(49);

#           undef BZ_ITER

            cost[0] = cost01 & 0xffff; cost[1] = cost01 >> 16;
            cost[2] = cost23 & 0xffff; cost[3] = cost23 >> 16;
            cost[4] = cost45 & 0xffff; cost[5] = cost45 >> 16;
            */
            // The 50 expansions BZ_ITER(0) .. BZ_ITER(49) are a loop over nn.
            if nGroups == 6 && 50 == ge - gs + 1 {
                let mut cost01: u32;
                let mut cost23: u32;
                let mut cost45: u32;
                let mut icv: u16;
                cost45 = 0;
                cost23 = cost45;
                cost01 = cost23;
                let mut nn: i32 = 0;
                while nn < 50
                    invariant
                        0 <= nn <= 50,
                        gs + 50 <= nM,
                    decreases 50 - nn,
                {
                    icv = rd(mtfv, (gs + nn) as usize, Tracked(lo));
                    cost01 = cost01.wrapping_add(at(&s.len_pack[icv as usize], 0));
                    cost23 = cost23.wrapping_add(at(&s.len_pack[icv as usize], 1));
                    cost45 = cost45.wrapping_add(at(&s.len_pack[icv as usize], 2));
                    nn = nn + 1;
                }
                cost[0] = mk(#[verifier::truncate] ((cost01 & 0xffffu32) as u16));
                cost[1] = mk(#[verifier::truncate] ((cost01 >> 16u32) as u16));
                cost[2] = mk(#[verifier::truncate] ((cost23 & 0xffffu32) as u16));
                cost[3] = mk(#[verifier::truncate] ((cost23 >> 16u32) as u16));
                cost[4] = mk(#[verifier::truncate] ((cost45 & 0xffffu32) as u16));
                cost[5] = mk(#[verifier::truncate] ((cost45 >> 16u32) as u16));
            } else {
                /* C, compress.c:387-393
         } else {
	    /*--- slow version which correctly handles all situations ---*/
            for (i = gs; i <= ge; i++) {
               UInt16 icv = mtfv[i];
               for (t = 0; t < nGroups; t++) cost[t] += s->len[t][icv];
            }
         }
                */
                // cost[t] + len is an int; its conversion to UInt16 is modulo 2^16.
                i = gs;
                while i <= ge
                    invariant
                        gs <= i <= ge + 1,
                        ge < nM,
                        forall|k: int| #![trigger cost[k]] 0 <= k < 6 ==> ini(cost[k]),
                    decreases ge + 1 - i,
                {
                    let icv: u16 = rd(mtfv, i as usize, Tracked(lo));
                    t = 0;
                    while t < nGroups
                        invariant
                            0 <= t <= nGroups,
                            forall|k: int| #![trigger cost[k]] 0 <= k < 6 ==> ini(cost[k]),
                        decreases nGroups - t,
                    {
                        cost[t as usize] = mk(
                            #[verifier::truncate] (((at(&cost, t as usize) as i32) + (at(
                                &s.len[t as usize],
                                icv as usize,
                            ) as i32)) as u16),
                        );
                        t = t + 1;
                    }
                    i = i + 1;
                }
            }

            /* C, compress.c:395-405
         /*--
            Find the coding table which is best for this group,
            and record its identity in the selector table.
         --*/
         bc = 999999999; bt = -1;
         for (t = 0; t < nGroups; t++)
            if (cost[t] < bc) { bc = cost[t]; bt = t; };
         totc += bc;
         fave[bt]++;
         s->selector[nSelectors] = bt;
         nSelectors++;
            */
            bc = 999999999;
            bt = -1;
            t = 0;
            while t < nGroups
                invariant
                    0 <= t <= nGroups,
                    t == 0 ==> bc == 999999999 && bt == -1,
                    t > 0 ==> 0 <= bt < t && 0 <= bc <= 65535,
                    forall|k: int| #![trigger cost[k]] 0 <= k < 6 ==> ini(cost[k]),
                decreases nGroups - t,
            {
                if (at(&cost, t as usize) as i32) < bc {
                    bc = at(&cost, t as usize) as i32;
                    bt = t;
                }
                t = t + 1;
            }
            totc = totc + bc;
            fave[bt as usize] = mk(at(&fave, bt as usize) + 1);
            s.selector[nSelectors as usize] = mk(bt as u8);
            nSelectors = nSelectors + 1;

            /* C, compress.c:407-432
         /*--
            Increment the symbol frequencies for the selected table.
          --*/
         if (nGroups == 6 && 50 == ge-gs+1) {
            /*--- fast track the common case ---*/

#           define BZ_ITUR(nn) s->rfreq[bt][ mtfv[gs+(nn)] ]++

            BZ_ITUR(0);  BZ_ITUR(1);  BZ_ITUR(2);  BZ_ITUR(3);  BZ_ITUR(4);
            ...
            BZ_ITUR(45); BZ_ITUR(46); BZ_ITUR(47); BZ_ITUR(48); BZ_ITUR(49);

#           undef BZ_ITUR

         } else {
	    /*--- slow version which correctly handles all situations ---*/
            for (i = gs; i <= ge; i++)
               s->rfreq[bt][ mtfv[i] ]++;
         }
            */
            // The 50 expansions BZ_ITUR(0) .. BZ_ITUR(49) are a loop over nn.
            if nGroups == 6 && 50 == ge - gs + 1 {
                let mut nn: i32 = 0;
                while nn < 50
                    invariant
                        0 <= nn <= 50,
                        gs + 50 <= nM,
                        0 <= bt < nGroups,
                        pre_frame(e0, *s),
                        lens_ok(*s, nGroups as int, alphaSize as int, 0, 17),
                        iter > 0 ==> lens_ok(*s, nGroups as int, alphaSize as int, 1, 17),
                        rfreq_ok(*s, nGroups as int, alphaSize as int, (gs + nn) as int),
                        nGroups == 6 ==> pack_ok(*s, alphaSize as int),
                        sels_ok(*s, nSelectors as int, nGroups as int),
                    decreases 50 - nn,
                {
                    let m: u16 = rd(mtfv, (gs + nn) as usize, Tracked(lo));
                    let ghost prev_row = s.rfreq[bt as int];
                    s.rfreq[bt as usize][m as usize] = mk(
                        at(&s.rfreq[bt as usize], m as usize) + 1,
                    );
                    proof {
                        hsum::lemma_sum_upd(
                            row_freq_term(prev_row),
                            row_freq_term(s.rfreq[bt as int]),
                            alphaSize as int,
                            (m as int) + 1,
                        );
                    }
                    nn = nn + 1;
                }
            } else {
                i = gs;
                while i <= ge
                    invariant
                        gs <= i <= ge + 1,
                        ge < nM,
                        0 <= bt < nGroups,
                        pre_frame(e0, *s),
                        lens_ok(*s, nGroups as int, alphaSize as int, 0, 17),
                        iter > 0 ==> lens_ok(*s, nGroups as int, alphaSize as int, 1, 17),
                        rfreq_ok(*s, nGroups as int, alphaSize as int, i as int),
                        nGroups == 6 ==> pack_ok(*s, alphaSize as int),
                        sels_ok(*s, nSelectors as int, nGroups as int),
                    decreases ge + 1 - i,
                {
                    let m: u16 = rd(mtfv, i as usize, Tracked(lo));
                    let ghost prev_row = s.rfreq[bt as int];
                    s.rfreq[bt as usize][m as usize] = mk(
                        at(&s.rfreq[bt as usize], m as usize) + 1,
                    );
                    proof {
                        hsum::lemma_sum_upd(
                            row_freq_term(prev_row),
                            row_freq_term(s.rfreq[bt as int]),
                            alphaSize as int,
                            (m as int) + 1,
                        );
                    }
                    i = i + 1;
                }
            }

            /* C, compress.c:434-435
         gs = ge+1;
      }
            */
            gs = ge + 1;
        }

        /* C, compress.c:436-442
      if (s->verbosity >= 3) {
         VPrintf2 ( "      pass %d: size is %d, grp uses are ",
                   iter+1, totc/8 );
         for (t = 0; t < nGroups; t++)
            VPrintf1 ( "%d ", fave[t] );
         VPrintf0 ( "\n" );
      }
        */
        if fld(&s.verbosity) >= 3 {
            let _ = (iter + 1, totc / 8);
            t = 0;
            while t < nGroups
                invariant
                    0 <= t <= nGroups,
                    forall|k: int| #![trigger fave[k]] 0 <= k < 6 ==> ini(fave[k]),
                decreases nGroups - t,
            {
                let _ = at(&fave, t as usize);
                t = t + 1;
            }
        }

        /* C, compress.c:444-452
      /*--
        Recompute the tables based on the accumulated frequencies.
      --*/
      /* maxLen was changed from 20 to 17 in bzip2-1.0.3.  See
         comment in huffman.c for details. */
      for (t = 0; t < nGroups; t++)
         BZ2_hbMakeCodeLengths ( &(s->len[t][0]), &(s->rfreq[t][0]),
                                 alphaSize, 17 /*20*/ );
   }
        */
        proof {
            lemma2_to64();
        }
        t = 0;
        while t < nGroups
            invariant
                0 <= t <= nGroups,
                pre_frame(e0, *s),
                lens_ok(*s, nGroups as int, alphaSize as int, 0, 17),
                forall|t2: int|
                    #![trigger s.len[t2]]
                    0 <= t2 < t ==> row_u8(s.len[t2], alphaSize as int, 1, 17),
                iter > 0 ==> lens_ok(*s, nGroups as int, alphaSize as int, 1, 17),
                rfreq_ok(*s, nGroups as int, alphaSize as int, nM),
                sels_ok(*s, nSelectors as int, nGroups as int),
            decreases nGroups - t,
        {
            hbMakeCodeLengths_row(&mut s.len[t as usize], &s.rfreq[t as usize], alphaSize, 17);
            t = t + 1;
        }
        iter = iter + 1;
    }

    /* C, compress.c:455-458
   AssertH( nGroups < 8, 3002 );
   AssertH( nSelectors < 32768 &&
            nSelectors <= BZ_MAX_SELECTORS,
            3003 );
    */
    if !(nGroups < 8) {
        unreached::<()>();
    }
    if !(nSelectors < 32768 && nSelectors <= BZ_MAX_SELECTORS as i32) {
        unreached::<()>();
    }

    /* C, compress.c:461-478
   /*--- Compute MTF values for the selectors. ---*/
   {
      UChar pos[BZ_N_GROUPS], ll_i, tmp2, tmp;
      for (i = 0; i < nGroups; i++) pos[i] = i;
      for (i = 0; i < nSelectors; i++) {
         ll_i = s->selector[i];
         j = 0;
         tmp = pos[j];
         while ( ll_i != tmp ) {
            j++;
            tmp2 = tmp;
            tmp = pos[j];
            pos[j] = tmp2;
         };
         pos[0] = tmp;
         s->selectorMtf[i] = j;
      }
   };
    */
    {
        let mut pos: [MaybeUninit<u8>; 6] = [MaybeUninit::uninit();6];
        let mut ll_i: u8;
        let mut tmp2: u8;
        let mut tmp: u8;
        i = 0;
        while i < nGroups
            invariant
                0 <= i <= nGroups,
                forall|k: int| #![trigger pos[k]] 0 <= k < i ==> ini(pos[k]) && val(pos[k]) == k as u8,
            decreases nGroups - i,
        {
            pos[i as usize] = mk(i as u8);
            i = i + 1;
        }
        assert forall|w: int| 0 <= w < nGroups implies #[trigger] has6(pos, nGroups as int, w) by {
            assert(ini(pos[w]) && val(pos[w]) as int == w);
        }
        i = 0;
        while i < nSelectors
            invariant
                0 <= i <= nSelectors,
                pos_ok(pos, nGroups as int),
                pre_frame(e0, *s),
                lens_ok(*s, nGroups as int, alphaSize as int, 1, 17),
                sels_ok(*s, nSelectors as int, nGroups as int),
                selmtf_ok(*s, i as int, nGroups as int),
            decreases nSelectors - i,
        {
            ll_i = at(&s.selector, i as usize);
            j = 0;
            let ghost p0 = pos;
            let ghost N = nGroups as int;
            assert(has6(p0, N, ll_i as int));
            let ghost k = choose|q: int|
                #![trigger p0[q]]
                0 <= q < N && ini(p0[q]) && val(p0[q]) as int == ll_i as int;
            tmp = at(&pos, j as usize);
            while ll_i != tmp
                invariant
                    0 <= j <= k < N <= 6,
                    val(p0[k]) == ll_i,
                    tmp == val(p0[j as int]),
                    pos[0] == p0[0],
                    forall|q: int|
                        #![trigger pos[q]]
                        1 <= q <= j ==> ini(pos[q]) && val(pos[q]) == val(p0[q - 1]),
                    forall|q: int| #![trigger pos[q]] j < q < 6 ==> pos[q] == p0[q],
                decreases k - j,
            {
                j = j + 1;
                tmp2 = tmp;
                tmp = at(&pos, j as usize);
                pos[j as usize] = mk(tmp2);
            }
            pos[0] = mk(tmp);
            s.selectorMtf[i as usize] = mk(j as u8);
            let ghost r = j as int;
            assert forall|w: int| 0 <= w < N implies #[trigger] has6(pos, N, w) by {
                assert(has6(p0, N, w));
                let t0 = choose|q: int|
                    #![trigger p0[q]]
                    0 <= q < N && ini(p0[q]) && val(p0[q]) as int == w;
                if t0 < r {
                    assert(ini(pos[t0 + 1]) && val(pos[t0 + 1]) as int == w);
                } else if t0 == r {
                    assert(ini(pos[0]) && val(pos[0]) as int == w);
                } else {
                    assert(pos[t0] == p0[t0]);
                }
            }
            i = i + 1;
        }
    }

    /* C, compress.c:480-492
   /*--- Assign actual codes for the tables. --*/
   for (t = 0; t < nGroups; t++) {
      minLen = 32;
      maxLen = 0;
      for (i = 0; i < alphaSize; i++) {
         if (s->len[t][i] > maxLen) maxLen = s->len[t][i];
         if (s->len[t][i] < minLen) minLen = s->len[t][i];
      }
      AssertH ( !(maxLen > 17 /*20*/ ), 3004 );
      AssertH ( !(minLen < 1),  3005 );
      BZ2_hbAssignCodes ( &(s->code[t][0]), &(s->len[t][0]),
                          minLen, maxLen, alphaSize );
   }
    */
    t = 0;
    while t < nGroups
        invariant
            0 <= t <= nGroups,
            pre_frame(e0, *s),
            lens_ok(*s, nGroups as int, alphaSize as int, 1, 17),
            sels_ok(*s, nSelectors as int, nGroups as int),
            selmtf_ok(*s, nSelectors as int, nGroups as int),
            codes_ok(*s, t as int, alphaSize as int),
        decreases nGroups - t,
    {
        minLen = 32;
        maxLen = 0;
        i = 0;
        while i < alphaSize
            invariant
                0 <= t < nGroups,
                0 <= i <= alphaSize,
                pre_frame(e0, *s),
                lens_ok(*s, nGroups as int, alphaSize as int, 1, 17),
                i == 0 ==> minLen == 32 && maxLen == 0,
                i > 0 ==> 1 <= minLen <= maxLen <= 17,
                forall|q: int|
                    #![trigger s.len[t as int][q]]
                    0 <= q < i ==> minLen <= val(s.len[t as int][q]) <= maxLen,
            decreases alphaSize - i,
        {
            if at(&s.len[t as usize], i as usize) as i32 > maxLen {
                maxLen = at(&s.len[t as usize], i as usize) as i32;
            }
            if (at(&s.len[t as usize], i as usize) as i32) < minLen {
                minLen = at(&s.len[t as usize], i as usize) as i32;
            }
            i = i + 1;
        }
        if !(!(maxLen > 17)) {
            unreached::<()>();
        }
        if !(!(minLen < 1)) {
            unreached::<()>();
        }
        hbAssignCodes_row(&mut s.code[t as usize], &s.len[t as usize], minLen, maxLen, alphaSize);
        t = t + 1;
    }

    // Ghost: from here on only the bit writer changes the state.
    let ghost e1 = *s;
    assert(bw(e1, *z, nb));
    assert(lens_ok(e1, nGroups as int, alphaSize as int, 1, 17));
    assert(codes_ok(e1, nGroups as int, alphaSize as int));
    assert(sels_ok(e1, nSelectors as int, nGroups as int));
    assert(selmtf_ok(e1, nSelectors as int, nGroups as int));

    /* C, compress.c:494-501
   /*--- Transmit the mapping table. ---*/
   {
      Bool inUse16[16];
      for (i = 0; i < 16; i++) {
          inUse16[i] = False;
          for (j = 0; j < 16; j++)
             if (s->inUse[i * 16 + j]) inUse16[i] = True;
      }
    */
    {
        let mut inUse16: [MaybeUninit<u8>; 16] = [MaybeUninit::uninit();16];
        i = 0;
        while i < 16
            invariant
                0 <= i <= 16,
                forall|k: int| #![trigger inUse16[k]] 0 <= k < i ==> ini(inUse16[k]),
            decreases 16 - i,
        {
            inUse16[i as usize] = mk(0u8);
            j = 0;
            while j < 16
                invariant
                    0 <= i < 16,
                    0 <= j <= 16,
                    forall|k: int| #![trigger inUse16[k]] 0 <= k <= i ==> ini(inUse16[k]),
                decreases 16 - j,
            {
                if s.inUse[(i * 16 + j) as usize] != 0 {
                    inUse16[i as usize] = mk(1u8);
                }
                j = j + 1;
            }
            i = i + 1;
        }

        /* C, compress.c:503-505
      nBytes = s->numZ;
      for (i = 0; i < 16; i++)
         if (inUse16[i]) bsW(s,1,1); else bsW(s,1,0);
        */
        nBytes = fld(&s.numZ);
        let ghost B1 = bits(*s);
        i = 0;
        while i < 16
            invariant
                0 <= i <= 16,
                only_bits(e1, *s),
                bw(*s, *z, nb),
                same_below(z0, *z, nb),
                bits(*s) <= B1 + i,
            decreases 16 - i,
        {
            if at(&inUse16, i as usize) != 0 {
                bsW(s, Tracked(&mut *z), Ghost(nb), 1, 1);
            } else {
                bsW(s, Tracked(&mut *z), Ghost(nb), 1, 0);
            }
            i = i + 1;
        }

        /* C, compress.c:507-511
      for (i = 0; i < 16; i++)
         if (inUse16[i])
            for (j = 0; j < 16; j++) {
               if (s->inUse[i * 16 + j]) bsW(s,1,1); else bsW(s,1,0);
            }
        */
        i = 0;
        while i < 16
            invariant
                0 <= i <= 16,
                only_bits(e1, *s),
                bw(*s, *z, nb),
                same_below(z0, *z, nb),
                bits(*s) <= B1 + 16 + 16 * i,
            decreases 16 - i,
        {
            if at(&inUse16, i as usize) != 0 {
                j = 0;
                while j < 16
                    invariant
                        0 <= i < 16,
                        0 <= j <= 16,
                        only_bits(e1, *s),
                        bw(*s, *z, nb),
                        same_below(z0, *z, nb),
                        bits(*s) <= B1 + 16 + 16 * i + j,
                    decreases 16 - j,
                {
                    if s.inUse[(i * 16 + j) as usize] != 0 {
                        bsW(s, Tracked(&mut *z), Ghost(nb), 1, 1);
                    } else {
                        bsW(s, Tracked(&mut *z), Ghost(nb), 1, 0);
                    }
                    j = j + 1;
                }
            }
            i = i + 1;
        }

        /* C, compress.c:513-515
      if (s->verbosity >= 3)
         VPrintf1( "      bytes: mapping %d, ", s->numZ-nBytes );
   }
        */
        if fld(&s.verbosity) >= 3 {
            let _ = fld(&s.numZ) - nBytes;
        }
    }

    /* C, compress.c:517-526
   /*--- Now the selectors. ---*/
   nBytes = s->numZ;
   bsW ( s, 3, nGroups );
   bsW ( s, 15, nSelectors );
   for (i = 0; i < nSelectors; i++) {
      for (j = 0; j < s->selectorMtf[i]; j++) bsW(s,1,1);
      bsW(s,1,0);
   }
   if (s->verbosity >= 3)
      VPrintf1( "selectors %d, ", s->numZ-nBytes );
    */
    nBytes = fld(&s.numZ);
    let ghost B2 = bits(*s);
    bsW(s, Tracked(&mut *z), Ghost(nb), 3, nGroups as u32);
    bsW(s, Tracked(&mut *z), Ghost(nb), 15, nSelectors as u32);
    i = 0;
    while i < nSelectors
        invariant
            0 <= i <= nSelectors,
            only_bits(e1, *s),
            bw(*s, *z, nb),
            same_below(z0, *z, nb),
            bits(*s) <= B2 + 18 + 6 * i,
        decreases nSelectors - i,
    {
        j = 0;
        while j < at(&s.selectorMtf, i as usize) as i32
            invariant
                0 <= i < nSelectors,
                0 <= j <= val(s.selectorMtf[i as int]),
                only_bits(e1, *s),
                bw(*s, *z, nb),
                same_below(z0, *z, nb),
                bits(*s) <= B2 + 18 + 6 * i + j,
            decreases val(s.selectorMtf[i as int]) - j,
        {
            bsW(s, Tracked(&mut *z), Ghost(nb), 1, 1);
            j = j + 1;
        }
        bsW(s, Tracked(&mut *z), Ghost(nb), 1, 0);
        i = i + 1;
    }
    if fld(&s.verbosity) >= 3 {
        let _ = fld(&s.numZ) - nBytes;
    }

    /* C, compress.c:528-542
   /*--- Now the coding tables. ---*/
   nBytes = s->numZ;

   for (t = 0; t < nGroups; t++) {
      Int32 curr = s->len[t][0];
      bsW ( s, 5, curr );
      for (i = 0; i < alphaSize; i++) {
         while (curr < s->len[t][i]) { bsW(s,2,2); curr++; /* 10 */ };
         while (curr > s->len[t][i]) { bsW(s,2,3); curr--; /* 11 */ };
         bsW ( s, 1, 0 );
      }
   }

   if (s->verbosity >= 3)
      VPrintf1 ( "code lengths %d, ", s->numZ-nBytes );
    */
    nBytes = fld(&s.numZ);
    let ghost B3 = bits(*s);
    t = 0;
    while t < nGroups
        invariant
            0 <= t <= nGroups,
            only_bits(e1, *s),
            bw(*s, *z, nb),
            same_below(z0, *z, nb),
            bits(*s) <= B3 + 8519 * t,
        decreases nGroups - t,
    {
        let mut curr: i32 = at(&s.len[t as usize], 0) as i32;
        bsW(s, Tracked(&mut *z), Ghost(nb), 5, curr as u32);
        i = 0;
        while i < alphaSize
            invariant
                0 <= t < nGroups,
                0 <= i <= alphaSize,
                1 <= curr <= 17,
                only_bits(e1, *s),
                bw(*s, *z, nb),
                same_below(z0, *z, nb),
                bits(*s) <= B3 + 8519 * t + 5 + 33 * i,
            decreases alphaSize - i,
        {
            let ghost c0: int = curr as int;
            let ghost Bi = bits(*s);
            let ghost L = val(s.len[t as int][i as int]) as int;
            while curr < at(&s.len[t as usize], i as usize) as i32
                invariant
                    c0 <= curr <= (if L > c0 { L } else { c0 }),
                    1 <= curr <= 17,
                    only_bits(e1, *s),
                    bw(*s, *z, nb),
                    same_below(z0, *z, nb),
                    bits(*s) == Bi + 2 * (curr - c0),
                decreases L - curr,
            {
                bsW(s, Tracked(&mut *z), Ghost(nb), 2, 2);
                curr = curr + 1;
            }
            let ghost c1: int = curr as int;
            while curr > at(&s.len[t as usize], i as usize) as i32
                invariant
                    (if L < c1 { L } else { c1 }) <= curr <= c1,
                    1 <= curr <= 17,
                    only_bits(e1, *s),
                    bw(*s, *z, nb),
                    same_below(z0, *z, nb),
                    bits(*s) == Bi + 2 * (c1 - c0) + 2 * (c1 - curr),
                decreases curr - L,
            {
                bsW(s, Tracked(&mut *z), Ghost(nb), 2, 3);
                curr = curr - 1;
            }
            bsW(s, Tracked(&mut *z), Ghost(nb), 1, 0);
            i = i + 1;
        }
        t = t + 1;
    }
    if fld(&s.verbosity) >= 3 {
        let _ = fld(&s.numZ) - nBytes;
    }

    /* C, compress.c:544-552
   /*--- And finally, the block data proper ---*/
   nBytes = s->numZ;
   selCtr = 0;
   gs = 0;
   while (True) {
      if (gs >= s->nMTF) break;
      ge = gs + BZ_G_SIZE - 1;
      if (ge >= s->nMTF) ge = s->nMTF-1;
      AssertH ( s->selector[selCtr] < nGroups, 3006 );
    */
    nBytes = fld(&s.numZ);
    let ghost B4 = bits(*s);
    selCtr = 0;
    gs = 0;
    loop
        invariant
            groups(gs as int, selCtr as int, nM),
            only_bits(e1, *s),
            bw(*s, *z, nb),
            same_below(z0, *z, nb),
            bits(*s) <= B4 + 17 * gs,
        decreases nM - gs,
    {
        if gs >= fld(&s.nMTF) {
            break;
        }
        ge = gs + BZ_G_SIZE - 1;
        if ge >= fld(&s.nMTF) {
            ge = fld(&s.nMTF) - 1;
        }
        if !((at(&s.selector, selCtr as usize) as i32) < nGroups) {
            unreached::<()>();
        }

        /* C, compress.c:554-579
      if (nGroups == 6 && 50 == ge-gs+1) {
            /*--- fast track the common case ---*/
            UInt16 mtfv_i;
            UChar* s_len_sel_selCtr
               = &(s->len[s->selector[selCtr]][0]);
            Int32* s_code_sel_selCtr
               = &(s->code[s->selector[selCtr]][0]);

#           define BZ_ITAH(nn)                      \
               mtfv_i = mtfv[gs+(nn)];              \
               bsW ( s,                             \
                     s_len_sel_selCtr[mtfv_i],      \
                     s_code_sel_selCtr[mtfv_i] )

            BZ_ITAH(0);  BZ_ITAH(1);  BZ_ITAH(2);  BZ_ITAH(3);  BZ_ITAH(4);
            ...
            BZ_ITAH(45); BZ_ITAH(46); BZ_ITAH(47); BZ_ITAH(48); BZ_ITAH(49);

#           undef BZ_ITAH
        */
        // The pointers to the rows s->len[sel] and s->code[sel] are the row
        // index sel; the 50 expansions of BZ_ITAH are a loop over nn.
        if nGroups == 6 && 50 == ge - gs + 1 {
            let mut mtfv_i: u16;
            let s_sel: usize = at(&s.selector, selCtr as usize) as usize;
            let mut nn: i32 = 0;
            while nn < 50
                invariant
                    0 <= nn <= 50,
                    gs + 50 <= nM,
                    s_sel < nGroups,
                    only_bits(e1, *s),
                    bw(*s, *z, nb),
                    same_below(z0, *z, nb),
                    bits(*s) <= B4 + 17 * (gs + nn),
                decreases 50 - nn,
            {
                mtfv_i = rd(mtfv, (gs + nn) as usize, Tracked(lo));
                let n: i32 = at(&s.len[s_sel], mtfv_i as usize) as i32;
                let c: u32 = #[verifier::truncate] (at(&s.code[s_sel], mtfv_i as usize) as u32);
                bsW(s, Tracked(&mut *z), Ghost(nb), n, c);
                nn = nn + 1;
            }
        } else {
            /* C, compress.c:581-588
      } else {
	 /*--- slow version which correctly handles all situations ---*/
         for (i = gs; i <= ge; i++) {
            bsW ( s,
                  s->len  [s->selector[selCtr]] [mtfv[i]],
                  s->code [s->selector[selCtr]] [mtfv[i]] );
         }
      }
            */
            i = gs;
            while i <= ge
                invariant
                    gs <= i <= ge + 1,
                    ge < nM,
                    (val(s.selector[selCtr as int]) as int) < nGroups,
                    only_bits(e1, *s),
                    bw(*s, *z, nb),
                    same_below(z0, *z, nb),
                    bits(*s) <= B4 + 17 * i,
                decreases ge + 1 - i,
            {
                // The arguments are computed before the call (Rust's borrow of s).
                let n: i32 = at(
                    &s.len[at(&s.selector, selCtr as usize) as usize],
                    rd(mtfv, i as usize, Tracked(lo)) as usize,
                ) as i32;
                let c: u32 = #[verifier::truncate] (at(
                    &s.code[at(&s.selector, selCtr as usize) as usize],
                    rd(mtfv, i as usize, Tracked(lo)) as usize,
                ) as u32);
                bsW(s, Tracked(&mut *z), Ghost(nb), n, c);
                i = i + 1;
            }
        }

        /* C, compress.c:591-593
      gs = ge+1;
      selCtr++;
   }
        */
        gs = ge + 1;
        selCtr = selCtr + 1;
    }

    /* C, compress.c:594-598
   AssertH( selCtr == nSelectors, 3007 );

   if (s->verbosity >= 3)
      VPrintf1( "codes %d\n", s->numZ-nBytes );
}
    */
    if !(selCtr == nSelectors) {
        unreached::<()>();
    }
    if fld(&s.verbosity) >= 3 {
        let _ = fld(&s.numZ) - nBytes;
    }
}

} // verus!
