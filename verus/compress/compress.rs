// makeMaps_e and generateMTFValues (compress.c:105-231 of build/src, the
// patched tree), translated statement by statement. The C is in the comments,
// with file:line, above the Rust that translates it.
use crate::arr::{self, rd, Arr};
use crate::estate::*;
use crate::mem::*;
use core::mem::MaybeUninit;
use vstd::prelude::*;
use vstd::raw_ptr::*;
use vstd::std_specs::maybe_uninit::MaybeUninitAdditionalSpecFns;

verus! {

broadcast use {vstd::raw_ptr::group_raw_ptr_axioms, vstd::layout::layout_of_primitives};

// ---------------------------------------------------------------------------
// The statement
// ---------------------------------------------------------------------------

/// Every field but nInUse, unseqToSeq, mtfFreq and nMTF (the ones the two
/// functions write) is unchanged.
pub open spec fn keeps(a: EState, b: EState) -> bool {
    b == EState { nInUse: b.nInUse, unseqToSeq: b.unseqToSeq, mtfFreq: b.mtfFreq, nMTF: b.nMTF, ..a }
}

/// After makeMaps_e: nInUse is written, and unseqToSeq[c] is written, below
/// nInUse, for every byte c in use.
pub open spec fn mapped(e: EState) -> bool {
    &&& ini(e.nInUse)
    &&& 0 <= val(e.nInUse) <= 256
    &&& forall|c: int|
        #![trigger e.unseqToSeq[c]]
        0 <= c < 256 && e.inUse[c] != 0 ==> ini(e.unseqToSeq[c]) && (val(e.unseqToSeq[c]) as int)
            < val(e.nInUse)
}

/// mtfFreq[0 .. eob] is written, each count between 0 and wr.
pub open spec fn freq_ok(e: EState, eob: int, wr: int) -> bool {
    forall|k: int|
        #![trigger e.mtfFreq[k]]
        0 <= k <= eob ==> ini(e.mtfFreq[k]) && 0 <= val(e.mtfFreq[k]) <= wr
}

/// The precondition, as `Pre` of the Lean pilot (Spec/compress.lean), with
/// permissions: arr1 (u32 cells, of which `ptr` and `mtfv` are views) and
/// arr2 (bytes, viewed by `block`). Lean's `mtfv.size >= nblock + 1` and
/// `ptr.size >= nblock` become `2 * a1.n >= nblock + 1` and `a1.n >= nblock`.
pub open spec fn pre(e: EState, a1: Arr<u32>, a2: Arr<u8>) -> bool {
    &&& 0 <= e.nblock <= 0x4000_0000
    &&& a1.wf()
    &&& a1.base == e.ptr
    &&& e.nblock <= a1.n
    &&& e.nblock + 1 <= 2 * a1.n
    &&& alias_ok(e.ptr, e.mtfv, a1.n as int)
    &&& a2.wf()
    &&& a2.base == e.block
    &&& e.nblock <= a2.n
    // ptr[0 .. nblock) is written and points into the block
    &&& forall|k: int|
        #![trigger a1.m[k]]
        0 <= k < e.nblock ==> a1.init(k) && (a1.val(k) as int) < e.nblock
    // block[0 .. nblock) is written and every byte of it is marked in use
    &&& forall|k: int|
        #![trigger a2.m[k]]
        0 <= k < e.nblock ==> a2.init(k) && e.inUse[a2.val(k) as int] != 0
}

/// `CompressBlockPre` of the Lean pilot: the state in which BZ2_compressBlock
/// calls generateMTFValues, for block size bs, with ptr[0 .. nblock) a
/// permutation of 0 .. nblock-1.
pub open spec fn compress_block_pre(e: EState, a1: Arr<u32>, a2: Arr<u8>, bs: int) -> bool {
    &&& 1 <= bs <= 9
    &&& a1.wf()
    &&& a1.base == e.ptr
    &&& a1.n == 100000 * bs
    &&& alias_ok(e.ptr, e.mtfv, a1.n as int)
    &&& a2.wf()
    &&& a2.base == e.block
    &&& a2.n == 4 * (100000 * bs + 34)
    &&& 0 <= e.nblock <= 100000 * bs - 14
    // a permutation: written, in range, and injective
    &&& forall|k: int|
        #![trigger a1.m[k]]
        0 <= k < e.nblock ==> a1.init(k) && (a1.val(k) as int) < e.nblock
    &&& forall|k1: int, k2: int|
        #![trigger a1.m[k1], a1.m[k2]]
        0 <= k1 < e.nblock && 0 <= k2 < e.nblock && k1 != k2 ==> a1.val(k1) != a1.val(k2)
    &&& forall|k: int|
        #![trigger a2.m[k]]
        0 <= k < e.nblock ==> a2.init(k) && e.inUse[a2.val(k) as int] != 0
}

pub proof fn pre_of_compress_block(e: EState, a1: Arr<u32>, a2: Arr<u8>, bs: int)
    requires
        compress_block_pre(e, a1, a2, bs),
    ensures
        pre(e, a1, a2),
{
}

/// What holds after the call: nInUse, unseqToSeq, mtfFreq[0 .. EOB] and nMTF
/// are written; mtfv[0 .. nMTF) are written u16 cells, at most EOB = nInUse + 1; arr1 is now the u16
/// cells [0, 2k) and the u32 cells [k, n), k = max(nblock, 1).
pub open spec fn post(e0: EState, e: EState, n: int, out: Arr1) -> bool {
    let k = if e0.nblock == 0 {
        1
    } else {
        e0.nblock as int
    };
    &&& keeps(e0, e)
    &&& mapped(e)
    &&& ini(e.nMTF)
    &&& 1 <= val(e.nMTF) <= e0.nblock + 1
    &&& freq_ok(e, val(e.nInUse) + 1, val(e.nMTF) as int)
    &&& out.lo.wf()
    &&& out.lo.base == e0.mtfv
    &&& out.lo.n == 2 * k
    &&& forall|c: int|
        0 <= c < val(e.nMTF) ==> #[trigger] out.lo.init(c) && (out.lo.val(c) as int) <= val(e.nInUse) + 1
    &&& hi_ok(out.hi, e0.ptr, k, e0.nblock as int, n)
}

/// yy[0 .. N) is written and holds every value below N.
pub open spec fn has(yy: [MaybeUninit<u8>; 256], N: int, v: int) -> bool {
    exists|t: int| #![trigger yy[t]] 0 <= t < N && ini(yy[t]) && val(yy[t]) as int == v
}

pub open spec fn yy_ok(yy: [MaybeUninit<u8>; 256], N: int) -> bool {
    &&& 0 <= N <= 256
    &&& forall|t: int| #![trigger yy[t]] 0 <= t < N ==> ini(yy[t])
    &&& forall|v: int| 0 <= v < N ==> #[trigger] has(yy, N, v)
}

// ---------------------------------------------------------------------------
// makeMaps_e
// ---------------------------------------------------------------------------

/* C, compress.c:104-109
/*---------------------------------------------------*/
static
void makeMaps_e ( EState* s )
{
   Int32 i;
   s->nInUse = 0;
*/
pub fn makeMaps_e(s: *mut EState, Tracked(sp): Tracked<&mut PointsTo<EState>>)
    requires
        old(sp).ptr() == s,
        old(sp).is_init(),
    ensures
        final(sp).ptr() == s,
        final(sp).is_init(),
        keeps(old(sp).value(), final(sp).value()),
        mapped(final(sp).value()),
{
    let s: &mut EState = ptr_mut_ref(s, Tracked(&mut *sp));
    let ghost s0 = *s;
    let mut i: i32;
    s.nInUse = MaybeUninit::new(0);
    /* C, compress.c:110
   for (i = 0; i < 256; i++)
    */
    i = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            keeps(s0, *s),
            ini(s.nInUse),
            0 <= val(s.nInUse) <= i,
            forall|c: int|
                #![trigger s.unseqToSeq[c]]
                0 <= c < i && s.inUse[c] != 0 ==> ini(s.unseqToSeq[c]) && (val(s.unseqToSeq[c])
                    as int) < val(s.nInUse),
        decreases 256 - i,
    {
        /* C, compress.c:111-114
      if (s->inUse[i]) {
         s->unseqToSeq[i] = s->nInUse;
         s->nInUse++;
      }
        */
        if s.inUse[i as usize] != 0 {
            s.unseqToSeq[i as usize] = MaybeUninit::new(unsafe { s.nInUse.assume_init() } as u8);
            s.nInUse = MaybeUninit::new(unsafe { s.nInUse.assume_init() } + 1);
        }
        i = i + 1;
    }
    /* C, compress.c:115
}
    */
}

// ---------------------------------------------------------------------------
// generateMTFValues
// ---------------------------------------------------------------------------

/* C, compress.c:118-127 (the comment of lines 128-149 is left out)
/*---------------------------------------------------*/
static
void generateMTFValues ( EState* s )
{
   UChar   yy[256];
   Int32   i, j;
   Int32   zPend;
   Int32   wr;
   Int32   EOB;
*/
#[verifier::loop_isolation(false)]
// The default rlimit, 10, is not enough for this body; 20 is (2026-12-18).
#[verifier::rlimit(30)]
pub fn generateMTFValues(
    s: *mut EState,
    Tracked(sp): Tracked<&mut PointsTo<EState>>,
    Tracked(a1): Tracked<Arr<u32>>,
    Tracked(a2): Tracked<&Arr<u8>>,
) -> (out: Tracked<Arr1>)
    requires
        old(sp).ptr() == s,
        old(sp).is_init(),
        pre(old(sp).value(), a1, *a2),
    ensures
        final(sp).ptr() == s,
        final(sp).is_init(),
        post(old(sp).value(), final(sp).value(), a1.n as int, out@),
{
    let mut yy: [MaybeUninit<u8>; 256] = [MaybeUninit::uninit(); 256];
    let mut i: i32;
    let mut j: i32;
    let mut zPend: i32;
    let mut wr: i32;
    let EOB: i32;

    /* C, compress.c:150-152
   UInt32* ptr   = s->ptr;
   UChar* block  = s->block;
   UInt16* mtfv  = s->mtfv;
    */
    let ptr: *mut u32 = ptr_ref(s, Tracked(&*sp)).ptr;
    let block: *mut u8 = ptr_ref(s, Tracked(&*sp)).block;
    let mtfv: *mut u16 = ptr_ref(s, Tracked(&*sp)).mtfv;

    // Ghost: arr1 starts as n u32 cells and no u16 cell.
    let ghost s0 = sp.value();
    let ghost nb = s0.nblock as int;
    let ghost n = a1.n as int;
    let tracked mut hi: Map<int, PointsTo<u32>> = a1.m;
    let tracked mut lo: Arr<u16> = no_u16_cell(ptr, mtfv, n);

    /* C, compress.c:154
   makeMaps_e ( s );
    */
    makeMaps_e(s, Tracked(&mut *sp));
    // From here on, `s->f` is `s.f` of the `&mut EState` that `s` points to.
    let s: &mut EState = ptr_mut_ref(s, Tracked(&mut *sp));
    let ghost N = val(s.nInUse) as int;

    /* C, compress.c:155
   EOB = s->nInUse+1;
    */
    EOB = unsafe { s.nInUse.assume_init() } + 1;

    /* C, compress.c:157
   for (i = 0; i <= EOB; i++) s->mtfFreq[i] = 0;
    */
    i = 0;
    while i <= EOB
        invariant
            0 <= i <= EOB + 1,
            EOB == N + 1,
            keeps(s0, *s),
            mapped(*s),
            val(s.nInUse) == N,
            forall|k: int| #![trigger s.mtfFreq[k]] 0 <= k < i ==> ini(s.mtfFreq[k]) && val(s.mtfFreq[k]) == 0,
        decreases EOB + 1 - i,
    {
        s.mtfFreq[i as usize] = MaybeUninit::new(0);
        i = i + 1;
    }

    /* C, compress.c:159-161
   wr = 0;
   zPend = 0;
   for (i = 0; i < s->nInUse; i++) yy[i] = (UChar) i;
    */
    wr = 0;
    zPend = 0;
    i = 0;
    while i < unsafe { s.nInUse.assume_init() }
        invariant
            0 <= i <= N,
            N <= 256,
            mapped(*s),
            val(s.nInUse) == N,
            forall|t: int| #![trigger yy[t]] 0 <= t < i ==> ini(yy[t]) && val(yy[t]) == t as u8,
        decreases N - i,
    {
        yy[i as usize] = MaybeUninit::new(i as u8);
        i = i + 1;
    }
    assert forall|v: int| 0 <= v < N implies #[trigger] has(yy, N, v) by {
        assert(ini(yy[v]) && val(yy[v]) as int == v);
    }

    /* C, compress.c:163
   for (i = 0; i < s->nblock; i++) {
    */
    i = 0;
    while i < s.nblock
        invariant
            0 <= i <= nb,
            nb == s.nblock,
            keeps(s0, *s),
            mapped(*s),
            val(s.nInUse) == N,
            EOB == N + 1,
            0 <= zPend,
            0 <= wr,
            wr + zPend <= i,
            freq_ok(*s, EOB as int, wr as int),
            yy_ok(yy, N),
            hi_ok(hi, ptr, i as int, nb, n),
            lo.wf(),
            lo.base == mtfv,
            lo.n == 2 * (i as int),
            forall|c: int| 0 <= c < wr ==> #[trigger] lo.init(c) && (lo.val(c) as int) <= N + 1,
        decreases nb - i,
    {
        /* C, compress.c:164-165
      UChar ll_i;
      AssertD ( wr <= i, "generateMTFValues(1)" );
        */
        let ll_i: u8;
        assert(wr <= i);

        /* C, compress.c:166
      j = ptr[i]-1; if (j < 0) j += s->nblock;
        */
        // ptr[i] - 1 is UInt32 arithmetic (it wraps for ptr[i] == 0); its
        // conversion to Int32 is implementation-defined in C, modulo 2^32 in gcc.
        let p: u32 = rd_hi(ptr, i as usize, Tracked(&hi));
        let d: u32 = p.wrapping_sub(1);
        j = #[verifier::truncate] (d as i32);
        assert(d < 0x8000_0000 ==> j as u32 == d) by (bit_vector)
            requires
                j == #[verifier::truncate] (d as i32),
        ;
        assert(d == 0xffff_ffff ==> j == -1) by (bit_vector)
            requires
                j == #[verifier::truncate] (d as i32),
        ;
        // Ghost: ptr[i] is dead; its bytes become mtfv[2i] and mtfv[2i+1].
        proof {
            retype(&mut hi, &mut lo, ptr, mtfv, i as int, nb, n);
        }
        if j < 0 {
            j = j + s.nblock;
        }

        /* C, compress.c:167-168
      ll_i = s->unseqToSeq[block[j]];
      AssertD ( ll_i < s->nInUse, "generateMTFValues(2a)" );
        */
        let c: u8 = rd(block, j as usize, Tracked(a2));
        assert(s.inUse[c as int] != 0 && ini(s.unseqToSeq[c as int]));
        ll_i = unsafe { s.unseqToSeq[c as usize].assume_init() };
        assert((ll_i as i32) < val(s.nInUse));

        /* C, compress.c:170
      if (yy[0] == ll_i) {
        */
        if (unsafe { yy[0].assume_init() } as i32) == (ll_i as i32) {
            /* C, compress.c:171
         zPend++;
            */
            zPend = zPend + 1;
        } else {
            let ghost W = wr + zPend;
            /* C, compress.c:174-176
         if (zPend > 0) {
            zPend--;
            while (True) {
            */
            if zPend > 0 {
                zPend = zPend - 1;
                loop
                    invariant
                        wr + zPend + 1 <= W,
                        0 <= zPend,
                        0 <= wr,
                        W <= i,
                        keeps(s0, *s),
                        mapped(*s),
                        val(s.nInUse) == N,
                        freq_ok(*s, EOB as int, wr as int),
                        lo.wf(),
                        lo.base == mtfv,
                        lo.n == 2 * (i as int) + 2,
                        forall|c: int| 0 <= c < wr ==> #[trigger] lo.init(c) && (lo.val(c) as int) <= N + 1,
                    decreases zPend,
                {
                    /* C, compress.c:177-183
               if (zPend & 1) {
                  mtfv[wr] = BZ_RUNB; wr++;
                  s->mtfFreq[BZ_RUNB]++;
               } else {
                  mtfv[wr] = BZ_RUNA; wr++;
                  s->mtfFreq[BZ_RUNA]++;
               }
                    */
                    if zPend & 1 != 0 {
                        arr::wr(mtfv, wr as usize, BZ_RUNB as u16, Tracked(&mut lo));
                        wr = wr + 1;
                        s.mtfFreq[BZ_RUNB as usize] = MaybeUninit::new(
                            unsafe { s.mtfFreq[BZ_RUNB as usize].assume_init() } + 1,
                        );
                    } else {
                        arr::wr(mtfv, wr as usize, BZ_RUNA as u16, Tracked(&mut lo));
                        wr = wr + 1;
                        s.mtfFreq[BZ_RUNA as usize] = MaybeUninit::new(
                            unsafe { s.mtfFreq[BZ_RUNA as usize].assume_init() } + 1,
                        );
                    }
                    /* C, compress.c:184-186
               if (zPend < 2) break;
               zPend = (zPend - 2) / 2;
            };
                    */
                    if zPend < 2 {
                        break;
                    }
                    zPend = (zPend - 2) / 2;
                }
                /* C, compress.c:187-188
            zPend = 0;
         }
                */
                zPend = 0;
            }
            /* C, compress.c:189-196
         {
            register UChar  rtmp;
            register UChar* ryy_j;
            register UChar  rll_i;
            rtmp  = yy[1];
            yy[1] = yy[0];
            ryy_j = &(yy[1]);
            rll_i = ll_i;
            */
            {
                // `ryy_j` is the index of the cell of yy it points to:
                // Verus gives no permission for a pointer to a local.
                let mut rtmp: u8;
                let mut ryy_j: usize;
                let rll_i: u8;
                // Ghost: yy before the shift, and where ll_i is in it.
                let ghost y0 = yy;
                assert(has(y0, N, ll_i as int));
                let ghost k = choose|t: int|
                    #![trigger y0[t]]
                    0 <= t < N && ini(y0[t]) && val(y0[t]) as int == ll_i as int;
                assert(k != 0);
                rtmp = unsafe { yy[1].assume_init() };
                yy[1] = MaybeUninit::new(unsafe { yy[0].assume_init() });
                ryy_j = 1;
                rll_i = ll_i;
                /* C, compress.c:197-203
            while ( rll_i != rtmp ) {
               register UChar rtmp2;
               ryy_j++;
               rtmp2  = rtmp;
               rtmp   = *ryy_j;
               *ryy_j = rtmp2;
            };
                */
                while (rll_i as i32) != (rtmp as i32)
                    invariant
                        1 <= ryy_j <= k < N <= 256,
                        rll_i == ll_i,
                        val(y0[k]) == ll_i,
                        rtmp == val(y0[ryy_j as int]),
                        yy[0] == y0[0],
                        forall|t: int|
                            #![trigger yy[t]]
                            1 <= t <= ryy_j ==> ini(yy[t]) && val(yy[t]) == val(y0[t - 1]),
                        forall|t: int| #![trigger yy[t]] ryy_j < t < 256 ==> yy[t] == y0[t],
                    decreases k - ryy_j,
                {
                    let rtmp2: u8;
                    ryy_j = ryy_j + 1;
                    // C: the pointer stays inside yy
                    assert(ryy_j < 256);
                    rtmp2 = rtmp;
                    rtmp = unsafe { yy[ryy_j].assume_init() };
                    yy[ryy_j] = MaybeUninit::new(rtmp2);
                }
                /* C, compress.c:204-207
            yy[0] = rtmp;
            j = ryy_j - &(yy[0]);
            mtfv[wr] = j+1; wr++; s->mtfFreq[j+1]++;
         }
                */
                yy[0] = MaybeUninit::new(rtmp);
                // the ptrdiff_t ryy_j - &(yy[0]), converted to Int32
                j = ryy_j as i32;
                arr::wr(mtfv, wr as usize, (j + 1) as u16, Tracked(&mut lo));
                wr = wr + 1;
                s.mtfFreq[(j + 1) as usize] = MaybeUninit::new(
                    unsafe { s.mtfFreq[(j + 1) as usize].assume_init() } + 1,
                );
                // Ghost: yy still holds every value below N.
                let ghost r = ryy_j as int;
                assert forall|v: int| 0 <= v < N implies #[trigger] has(yy, N, v) by {
                    assert(has(y0, N, v));
                    let t0 = choose|t: int|
                        #![trigger y0[t]]
                        0 <= t < N && ini(y0[t]) && val(y0[t]) as int == v;
                    if t0 < r {
                        assert(ini(yy[t0 + 1]) && val(yy[t0 + 1]) as int == v);
                    } else if t0 == r {
                        assert(ini(yy[0]) && val(yy[0]) as int == v);
                    } else {
                        assert(yy[t0] == y0[t0]);
                    }
                }
            }
            /* C, compress.c:209
      }
            */
        }
        /* C, compress.c:210
   }
        */
        i = i + 1;
    }

    // Ghost: with nblock == 0 no ptr cell was read; mtfv[0] for EOB takes the
    // bytes of the u32 cell 0.
    proof {
        if nb == 0 {
            retype(&mut hi, &mut lo, ptr, mtfv, 0, nb, n);
        }
    }
    let ghost K = if nb == 0 { 1 } else { nb };

    /* C, compress.c:212-214
   if (zPend > 0) {
      zPend--;
      while (True) {
    */
    let ghost W = wr + zPend;
    if zPend > 0 {
        zPend = zPend - 1;
        loop
            invariant
                wr + zPend + 1 <= W,
                0 <= zPend,
                0 <= wr,
                W <= nb,
                keeps(s0, *s),
                mapped(*s),
                val(s.nInUse) == N,
                freq_ok(*s, EOB as int, wr as int),
                lo.wf(),
                lo.base == mtfv,
                lo.n == 2 * K,
                forall|c: int| 0 <= c < wr ==> #[trigger] lo.init(c) && (lo.val(c) as int) <= N + 1,
            decreases zPend,
        {
            /* C, compress.c:215-221
         if (zPend & 1) {
            mtfv[wr] = BZ_RUNB; wr++;
            s->mtfFreq[BZ_RUNB]++;
         } else {
            mtfv[wr] = BZ_RUNA; wr++;
            s->mtfFreq[BZ_RUNA]++;
         }
            */
            if zPend & 1 != 0 {
                arr::wr(mtfv, wr as usize, BZ_RUNB as u16, Tracked(&mut lo));
                wr = wr + 1;
                s.mtfFreq[BZ_RUNB as usize] = MaybeUninit::new(
                    unsafe { s.mtfFreq[BZ_RUNB as usize].assume_init() } + 1,
                );
            } else {
                arr::wr(mtfv, wr as usize, BZ_RUNA as u16, Tracked(&mut lo));
                wr = wr + 1;
                s.mtfFreq[BZ_RUNA as usize] = MaybeUninit::new(
                    unsafe { s.mtfFreq[BZ_RUNA as usize].assume_init() } + 1,
                );
            }
            /* C, compress.c:222-224
         if (zPend < 2) break;
         zPend = (zPend - 2) / 2;
      };
            */
            if zPend < 2 {
                break;
            }
            zPend = (zPend - 2) / 2;
        }
        /* C, compress.c:225-226
      zPend = 0;
   }
        */
        zPend = 0;
    }

    /* C, compress.c:228
   mtfv[wr] = EOB; wr++; s->mtfFreq[EOB]++;
    */
    arr::wr(mtfv, wr as usize, EOB as u16, Tracked(&mut lo));
    wr = wr + 1;
    s.mtfFreq[EOB as usize] = MaybeUninit::new(unsafe { s.mtfFreq[EOB as usize].assume_init() } + 1);

    /* C, compress.c:230-231
   s->nMTF = wr;
}
    */
    s.nMTF = MaybeUninit::new(wr);
    Tracked(Arr1 { lo, hi })
}

} // verus!
