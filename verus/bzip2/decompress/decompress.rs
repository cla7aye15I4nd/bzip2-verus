// BZ2_decompress and makeMaps_d (decompress.c), translated from the patched
// tree (bzip2/ at f5dfc96 with patches/; `build/src/decompress.c`). The C,
// with its line numbers, is in the comments above each block.
//
// Control flow: the C switch on s->state with `case` labels inside the
// GET_BITS macro becomes a loop over a label `pc` (BZ2_decompress, below).
// Each label is one arm: `case lll: s->state = lll;`, the GET_BITS loop, and
// the C that follows up to the next label. An arm returns Step::Next(label)
// to go on, Step::Ret(v) for RETURN(v) (goto save_state_and_return), and
// Step::Exit(v) for the `return True;` of BZ_GET_FAST / BZ_GET_SMALL.
// The locals of BZ2_decompress live in a struct Loc; gLimit, gBase and gPerm
// are row indexes into s->limit, s->base, s->perm (-1 for NULL).
use crate::arr::*;
use crate::huffman::*;
use crate::lemmas::*;
use crate::types::*;
use bzlib_sys::bz_block;
use core::mem::MaybeUninit;
use vstd::layout::*;
use vstd::prelude::*;
use vstd::raw_ptr::*;

verus! {

broadcast use {vstd::raw_ptr::group_raw_ptr_axioms, vstd::layout::layout_of_primitives};

/// The locals of BZ2_decompress that have a save slot (decompress.c:114-137).
pub struct Loc {
    pub i: i32,
    pub j: i32,
    pub t: i32,
    pub alphaSize: i32,
    pub nGroups: i32,
    pub nSelectors: i32,
    pub EOB: i32,
    pub groupNo: i32,
    pub groupPos: i32,
    pub nextSym: i32,
    pub nblockMAX: i32,
    pub nblock: i32,
    pub es: i32,
    pub N: i32,
    pub curr: i32,
    pub zt: i32,
    pub zn: i32,
    pub zvec: i32,
    pub zj: i32,
    pub gSel: i32,
    pub gMinlen: i32,
    pub gLimit: i32,
    pub gBase: i32,
    pub gPerm: i32,
}

pub enum Step {
    Next(i32),
    Ret(i32),
    Exit(i32),
}

// ---------------------------------------------------------------- the input
/// The caller's input: inp is the permission for the bytes of the chunk it
/// passed, next_in points into it with avail_in bytes left.
pub open spec fn in_ok(strm: BzStream, inp: Arr<u8>) -> bool {
    &&& inp.wf()
    &&& inp.base.addr() + inp.n < usize::MAX
    &&& strm.avail_in <= inp.n
    &&& (strm.next_in as *mut u8) == elem(inp.base, inp.n - strm.avail_in)
    &&& forall|k: int| 0 <= k < inp.n ==> (#[trigger] inp.m[k]).is_init()
}

/// Bits that the decoder can still read in this call.
pub open spec fn bits(s: DState, strm: BzStream) -> int {
    strm.avail_in as int * 8 + s.bsLive as int
}

// ------------------------------------------------------- the invariant
/// Ownership of whichever heap arrays (tt, ll16, ll4) are non-null.
pub open spec fn heap_own(s: DState, h: Heap) -> bool {
    &&& (s.tt@.addr != 0 ==> h.tt.wf() && h.tt.base == s.tt
        && bz_block(s.tt as *mut u8, 4 * h.tt.n as int))
    &&& (s.ll16@.addr != 0 ==> h.ll16.wf() && h.ll16.base == s.ll16
        && bz_block(s.ll16 as *mut u8, 2 * h.ll16.n as int))
    &&& (s.ll4@.addr != 0 ==> h.ll4.wf() && h.ll4.base == s.ll4
        && bz_block(s.ll4 as *mut u8, h.ll4.n as int))
}

/// BzStream frame for BZ2_decompress: only input fields change, and avail_in does not increase.
pub open spec fn strm_in_frame(ostrm: BzStream, strm: BzStream) -> bool {
    &&& strm == (BzStream {
        next_in: strm.next_in,
        avail_in: strm.avail_in,
        total_in_lo32: strm.total_in_lo32,
        total_in_hi32: strm.total_in_hi32,
        ..ostrm
    })
    &&& strm.avail_in <= ostrm.avail_in
}

/// tt, or ll16 and ll4, allocated for blockSize100k (states BZ_X_BLKHDR_1 on).
pub open spec fn alloc_ok(s: DState, h: Heap) -> bool {
    &&& heap_own(s, h)
    &&& ini(s.blockSize100k)
    &&& 1 <= val(s.blockSize100k) <= 9
    &&& if s.smallDecompress != 0 {
        &&& h.ll16.wf()
        &&& h.ll16.base == s.ll16
        &&& h.ll16.n == val(s.blockSize100k) * 100000
        &&& h.ll4.wf()
        &&& h.ll4.base == s.ll4
        &&& h.ll4.n == (1 + val(s.blockSize100k) * 100000) / 2
        &&& forall|k: int| 0 <= k < h.ll4.n ==> (#[trigger] h.ll4.m[k]).is_init()
    } else {
        &&& h.tt.wf()
        &&& h.tt.base == s.tt
        &&& h.tt.n == val(s.blockSize100k) * 100000
    }
}

/// States BZ_X_ORIGPTR_1 on: origPtr and blockRandomised are written.
pub open spec fn hdr_ok(s: DState, h: Heap) -> bool {
    &&& alloc_ok(s, h)
    &&& ini(s.storedBlockCRC)
    &&& ini(s.origPtr)
    &&& 0 <= val(s.origPtr) < 0x100_0000
    &&& ini(s.blockRandomised)
}

/// States BZ_X_SELECTOR_1 on: makeMaps_d has run.
pub open spec fn maps_ok(s: DState, l: Loc, h: Heap) -> bool {
    &&& hdr_ok(s, h)
    &&& ini(s.nInUse)
    &&& 1 <= val(s.nInUse) <= 256
    &&& forall|k: int| 0 <= k < val(s.nInUse) ==> ini(#[trigger] s.seqToUnseq[k])
    &&& l.alphaSize == val(s.nInUse) + 2
}

pub open spec fn selmtf_ok(s: DState, n: int, nGroups: int) -> bool {
    forall|k: int| 0 <= k < n ==> ini(#[trigger] s.selectorMtf[k]) && val(s.selectorMtf[k]) < nGroups
}

/// States BZ_X_CODING_1 on: the selectors are decoded.
pub open spec fn sel_ok(s: DState, l: Loc, h: Heap) -> bool {
    &&& maps_ok(s, l, h)
    &&& 2 <= l.nGroups <= 6
    &&& 1 <= l.nSelectors <= 18002
    &&& forall|k: int|
        0 <= k < l.nSelectors ==> ini(#[trigger] s.selector[k]) && val(s.selector[k]) < l.nGroups
}

/// Code lengths of the groups before t.
pub open spec fn lens_ok(s: DState, t: int, alphaSize: int) -> bool {
    forall|u: int| 0 <= u < t ==> lens_in(#[trigger] s.len[u], alphaSize, 1, 20)
}

pub open spec fn huff_ok(s: DState, t: int, alphaSize: int) -> bool {
    &&& ini(s.minLens[t])
    &&& 1 <= val(s.minLens[t]) <= 20
    &&& tables_ok(s.limit[t], s.base[t], s.perm[t], val(s.minLens[t]) as int, alphaSize)
}

/// The decoded symbols so far: tt[0..nblock) or ll16[0..nblock).
pub open spec fn dat(s: DState, h: Heap) -> spec_fn(int) -> int {
    if s.smallDecompress != 0 {
        |k: int| h.ll16.val(k) as int
    } else {
        |k: int| h.tt.val(k) as int
    }
}

pub open spec fn data_ok(s: DState, h: Heap, nblock: int) -> bool {
    &&& if s.smallDecompress != 0 {
        forall|k: int| 0 <= k < nblock ==> (#[trigger] h.ll16.m[k]).is_init() && h.ll16.m[k].value() < 256
    } else {
        forall|k: int| 0 <= k < nblock ==> (#[trigger] h.tt.m[k]).is_init() && h.tt.m[k].value() < 256
    }
    &&& forall|u: int|
        0 <= u < 256 ==> ini(#[trigger] s.unzftab[u]) && val(s.unzftab[u]) == cnt_eq(dat(s, h), nblock, u)
}

/// Logical position p of the MTF list: mtfa[mtfbase[p / 16] + p % 16].
pub open spec fn lpos(s: DState, p: int) -> int {
    val(s.mtfbase[p / 16]) + p % 16
}

pub open spec fn mtf_list_ok(s: DState) -> bool {
    &&& forall|k: int| 0 <= k < 16 ==> ini(#[trigger] s.mtfbase[k])
    &&& 1 <= val(s.mtfbase[0])
    &&& forall|k: int| 0 <= k < 15 ==> val(#[trigger] s.mtfbase[k]) + 16 <= val(s.mtfbase[k + 1])
    &&& val(s.mtfbase[15]) + 16 <= 4096
    &&& forall|k: int, m: int|
        0 <= k < 16 && 0 <= m < 16 ==> ini(#[trigger] s.mtfa[val(s.mtfbase[k]) + m])
    &&& forall|p: int| 0 <= p < val(s.nInUse) ==> val(#[trigger] s.mtfa[lpos(s, p)]) < val(s.nInUse)
}

pub open spec fn is_lab1(pc: i32) -> bool {
    pc == BZ_X_MTF_1 || pc == BZ_X_MTF_3 || pc == BZ_X_MTF_5
}

/// States BZ_X_MTF_1 to BZ_X_MTF_6.
pub open spec fn mtf_ok(pc: i32, s: DState, l: Loc, h: Heap) -> bool {
    &&& sel_ok(s, l, h)
    &&& forall|t: int| 0 <= t < l.nGroups ==> #[trigger] huff_ok(s, t, l.alphaSize as int)
    &&& l.EOB == val(s.nInUse) + 1
    &&& l.nblockMAX == 100000 * val(s.blockSize100k)
    &&& 0 <= l.groupNo < l.nSelectors
    &&& 0 <= l.groupPos < 50
    &&& l.gSel == val(s.selector[l.groupNo as int])
    &&& l.gMinlen == val(s.minLens[l.gSel as int])
    &&& l.gLimit == l.gSel && l.gBase == l.gSel && l.gPerm == l.gSel
    &&& 0 <= l.nblock <= l.nblockMAX
    &&& data_ok(s, h, l.nblock as int)
    &&& mtf_list_ok(s)
    &&& is_lab1(pc) ==> l.zn == l.gMinlen
    &&& !is_lab1(pc) ==> l.gMinlen < l.zn <= 21 && 0 <= l.zvec < p2(l.zn - 1)
    &&& (pc == BZ_X_MTF_3 || pc == BZ_X_MTF_4) ==> 2 <= l.N <= 0x40_0000 && l.N - 2 <= l.es <= 2 * l.N - 3
}

pub open spec fn rows_ok(l: Loc) -> bool {
    &&& -1 <= l.gLimit < 6
    &&& -1 <= l.gBase < 6
    &&& -1 <= l.gPerm < 6
}

/// What holds at label pc, about the DState s, the locals l and the heap h.
pub open spec fn inv_at(pc: i32, s: DState, l: Loc, h: Heap) -> bool {
    &&& 0 <= s.bsLive <= 32
    &&& rows_ok(l)
    &&& heap_own(s, h)
    &&& if pc < BZ_X_MAGIC_1 {
        false
    } else if pc <= BZ_X_MAGIC_4 {
        true
    } else if pc <= BZ_X_BLKHDR_6 {
        alloc_ok(s, h)
    } else if pc <= BZ_X_BCRC_4 {
        alloc_ok(s, h) && ini(s.storedBlockCRC)
    } else if pc == BZ_X_RANDBIT {
        alloc_ok(s, h) && ini(s.storedBlockCRC)
    } else if pc <= BZ_X_ORIGPTR_3 {
        &&& alloc_ok(s, h)
        &&& ini(s.storedBlockCRC)
        &&& ini(s.origPtr)
        &&& 0 <= val(s.origPtr) < p2(8 * (pc - BZ_X_ORIGPTR_1))
        &&& ini(s.blockRandomised)
    } else if pc == BZ_X_MAPPING_1 {
        &&& hdr_ok(s, h)
        &&& 0 <= l.i < 16
        &&& forall|k: int| 0 <= k < l.i ==> ini(#[trigger] s.inUse16[k])
    } else if pc == BZ_X_MAPPING_2 {
        &&& hdr_ok(s, h)
        &&& 0 <= l.i < 16
        &&& 0 <= l.j < 16
        &&& forall|k: int| 0 <= k < 16 ==> ini(#[trigger] s.inUse16[k])
        &&& forall|k: int| 0 <= k < 256 ==> ini(#[trigger] s.inUse[k])
    } else if pc == BZ_X_SELECTOR_1 {
        maps_ok(s, l, h)
    } else if pc == BZ_X_SELECTOR_2 {
        maps_ok(s, l, h) && 2 <= l.nGroups <= 6
    } else if pc == BZ_X_SELECTOR_3 {
        &&& maps_ok(s, l, h)
        &&& 2 <= l.nGroups <= 6
        &&& 1 <= l.nSelectors < 0x8000
        &&& 0 <= l.i < l.nSelectors
        &&& 0 <= l.j < l.nGroups
        &&& selmtf_ok(s, if l.i < 18002 { l.i as int } else { 18002 }, l.nGroups as int)
    } else if pc == BZ_X_CODING_1 {
        &&& sel_ok(s, l, h)
        &&& 0 <= l.t < l.nGroups
        &&& lens_ok(s, l.t as int, l.alphaSize as int)
    } else if pc <= BZ_X_CODING_3 {
        &&& sel_ok(s, l, h)
        &&& 0 <= l.t < l.nGroups
        &&& lens_ok(s, l.t as int, l.alphaSize as int)
        &&& 0 <= l.i < l.alphaSize
        &&& 1 <= l.curr <= 20
        &&& lens_in(s.len[l.t as int], l.i as int, 1, 20)
    } else if pc <= BZ_X_MTF_6 {
        mtf_ok(pc, s, l, h)
    } else if pc <= BZ_X_ENDHDR_6 {
        true
    } else if pc <= BZ_X_CCRC_4 {
        ini(s.storedCombinedCRC)
    } else {
        false
    }
}

/// Output-stage state ready for unRLE_obuf_to_output_FAST/_SMALL.
pub open spec fn out_ready(s: DState, nblock: int, h: Heap) -> bool {
    &&& alloc_ok(s, h)
    &&& ini(s.blockRandomised)
    &&& ini(s.state_out_len) && 0 <= val(s.state_out_len) <= 259
    &&& ini(s.state_out_ch)
    &&& ini(s.nblock_used) && 0 <= val(s.nblock_used) <= 1_000_000
    &&& ini(s.k0) && 0 <= val(s.k0) < 256
    &&& ini(s.tPos)
    &&& ini(s.calculatedBlockCRC)
    &&& ini(s.storedBlockCRC)
    &&& (val(s.blockRandomised) != 0 ==> {
        &&& ini(s.rNToGo) && 0 <= val(s.rNToGo)
        &&& ini(s.rTPos) && 0 <= val(s.rTPos) < 512
    })
    &&& if s.smallDecompress != 0 {
        &&& 0 <= nblock <= h.ll16.n
        &&& forall|k: int| 0 <= k < 257 ==> ini(#[trigger] s.cftab[k])
        &&& (val(s.tPos) < nblock || val(s.tPos) >= h.ll16.n)
        &&& forall|k: int| 0 <= k < nblock ==> {
            &&& (#[trigger] h.ll16.m[k]).is_init()
            &&& 0 <= #[trigger] ll_val(h, k) < nblock
        }
    } else {
        &&& 0 <= nblock <= h.tt.n
        &&& (val(s.tPos) < nblock || val(s.tPos) >= h.tt.n)
        &&& forall|k: int| 0 <= k < nblock ==> {
            &&& (#[trigger] h.tt.m[k]).is_init()
            &&& (h.tt.m[k].value() >> 8u32) < nblock
        }
    }
}

/// After RETURN(BZ_OK): suspended at a label, or a block is decoded.
pub open spec fn ret_ok(s: DState, l: Loc, h: Heap) -> bool {
    ||| (BZ_X_MAGIC_1 <= s.state <= BZ_X_CCRC_4 && inv_at(s.state, s, l, h))
    ||| (s.state == BZ_X_OUTPUT && inv_at(BZ_X_BLKHDR_1, s, l, h) && out_ready(s, l.nblock as int, h))
}

pub open spec fn step_post(
    os: DState,
    ostrm: BzStream,
    s: DState,
    strm: BzStream,
    l: Loc,
    h: Heap,
    inp: Arr<u8>,
    r: Step,
) -> bool {
    &&& in_ok(strm, inp)
    &&& strm_in_frame(ostrm, strm)
    &&& 0 <= s.bsLive <= 32
    &&& bits(s, strm) <= bits(os, ostrm)
    &&& s.strm == os.strm
    &&& s.smallDecompress == os.smallDecompress
    &&& heap_own(s, h)
    &&& match r {
        Step::Next(n) => inv_at(n, s, l, h) && bits(s, strm) < bits(os, ostrm),
        Step::Ret(v) => {
            &&& (v == BZ_OK ==> ret_ok(s, l, h) && (s.state == BZ_X_OUTPUT ==> bits(s, strm) < bits(os, ostrm)))
            &&& (v == BZ_STREAM_END ==> s.state == BZ_X_IDLE && ini(s.storedCombinedCRC))
            &&& (v != BZ_OK && v != BZ_STREAM_END ==> s.state != BZ_X_OUTPUT)
        },
        Step::Exit(_) => false,
    }
}

// ------------------------------------------------------- GET_BITS
pub proof fn lemma_shl_p2(n: u32)
    requires
        n <= 30,
    ensures
        (1i32 << n) as int == p2(n as int),
        (1i32 << n) >= 1,
    decreases n,
{
    if n == 0 {
        assert(1i32 << 0u32 == 1) by (bit_vector);
    } else {
        let m = (n - 1) as u32;
        lemma_shl_p2(m);
        assert((1i32 << n) == 2 * (1i32 << m)) by (bit_vector)
            requires
                m == n - 1,
                1 <= n <= 30,
        ;
    }
}

/// GET_BITS(lll,vvv,nnn) of decompress.c:43-65 without `case lll:
/// s->state = lll;` (the arm does it) and with RETURN(BZ_OK) as None.
pub fn get_bits(s: &mut DState, strm: &mut BzStream, nnn: i32, Tracked(inp): Tracked<&Arr<u8>>) -> (r:
    Option<u32>)
    requires
        1 <= nnn <= 20,
        0 <= old(s).bsLive <= 32,
        in_ok(*old(strm), *inp),
    ensures
        *final(s) == (DState { bsBuff: final(s).bsBuff, bsLive: final(s).bsLive, ..*old(s) }),
        strm_in_frame(*old(strm), *final(strm)),
        final(strm).bzalloc == old(strm).bzalloc,
        final(strm).opaque == old(strm).opaque,
        0 <= final(s).bsLive <= 32,
        in_ok(*final(strm), *inp),
        r is Some ==> bits(*final(s), *final(strm)) == bits(*old(s), *old(strm)) - nnn,
        r is Some ==> (r->0 as int) < p2(nnn as int),
        r is Some && nnn == 1 ==> r->0 < 2,
        r is Some && nnn == 3 ==> r->0 < 8,
        r is Some && nnn == 5 ==> r->0 < 32,
        r is Some && nnn == 8 ==> r->0 < 256,
        r is Some && nnn == 15 ==> r->0 < 0x8000,
        r is None ==> bits(*final(s), *final(strm)) == bits(*old(s), *old(strm)),
{
    // while (True) {
    loop
        invariant
            1 <= nnn <= 20,
            0 <= s.bsLive <= 32,
            in_ok(*strm, *inp),
            *s == (DState { bsBuff: s.bsBuff, bsLive: s.bsLive, ..*old(s) }),
            strm_in_frame(*old(strm), *strm),
            strm.bzalloc == old(strm).bzalloc,
            strm.opaque == old(strm).opaque,
            bits(*s, *strm) == bits(*old(s), *old(strm)),
        decreases strm.avail_in,
    {
        // if (s->bsLive >= nnn) {
        //    UInt32 v;
        //    v = (s->bsBuff >> (s->bsLive-nnn)) & ((1 << nnn)-1);
        //    s->bsLive -= nnn;
        //    vvv = v;
        //    break;
        // }
        if s.bsLive >= nnn {
            let sh = (s.bsLive - nnn) as u32;
            let buf = s.bsBuff;
            let n = nnn as u32;
            proof {
                lemma_shl_p2(n);
                reveal_with_fuel(p2, 16);
            }
            // `1 << nnn` is an int shift: no UB as nnn <= 20
            let mask: i32 = (1i32 << n) - 1;
            let v: u32 = (buf >> sh) & (mask as u32);
            let m = mask as u32;
            assert(v <= m) by (bit_vector)
                requires
                    v == (buf >> sh) & m,
            ;
            s.bsLive = s.bsLive - nnn;
            return Some(v);
        }
        // if (s->strm->avail_in == 0) RETURN(BZ_OK);
        if strm.avail_in == 0 {
            return None;
        }
        // s->bsBuff
        //    = (s->bsBuff << 8) |
        //      ((UInt32)
        //         (*((UChar*)(s->strm->next_in))));
        let ghost k: int = inp.n - strm.avail_in;
        let b: u8 = *ptr_ref(strm.next_in as *mut u8, Tracked(inp.m.tracked_borrow(k)));
        s.bsBuff = (s.bsBuff << 8u32) | (b as u32);
        // s->bsLive += 8;
        s.bsLive = s.bsLive + 8;
        // s->strm->next_in++;  (stays inside the chunk or one past its end)
        assert(strm.next_in.addr() + 1 <= inp.base.addr() + inp.n);
        strm.next_in = strm.next_in.with_addr(strm.next_in.addr() + 1);
        // s->strm->avail_in--;
        strm.avail_in = strm.avail_in - 1;
        // s->strm->total_in_lo32++;
        strm.total_in_lo32 = strm.total_in_lo32.wrapping_add(1);
        // if (s->strm->total_in_lo32 == 0)
        //    s->strm->total_in_hi32++;
        if strm.total_in_lo32 == 0 {
            strm.total_in_hi32 = strm.total_in_hi32.wrapping_add(1);
        }
    }
}

/// `AssertH ( False, n )`: proved unreachable (bzlib_private.h:59).
pub fn assert_h_false(errcode: i32)
    requires
        false,
{
}

// ------------------------------------------------------- makeMaps_d
/// decompress.c:26-36
pub fn makeMaps_d(s: &mut DState)
    requires
        forall|k: int| 0 <= k < 256 ==> ini(#[trigger] old(s).inUse[k]),
    ensures
        *final(s) == (DState { nInUse: final(s).nInUse, seqToUnseq: final(s).seqToUnseq, ..*old(s) }),
        ini(final(s).nInUse),
        0 <= val(final(s).nInUse) <= 256,
        forall|k: int| 0 <= k < val(final(s).nInUse) ==> ini(#[trigger] final(s).seqToUnseq[k]),
{
    // Int32 i;
    let mut i: i32;
    // s->nInUse = 0;
    s.nInUse = mk(0);
    // for (i = 0; i < 256; i++)
    //    if (s->inUse[i]) {
    //       s->seqToUnseq[s->nInUse] = i;
    //       s->nInUse++;
    //    }
    i = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            forall|k: int| 0 <= k < 256 ==> ini(#[trigger] s.inUse[k]),
            *s == (DState { nInUse: s.nInUse, seqToUnseq: s.seqToUnseq, ..*old(s) }),
            ini(s.nInUse),
            0 <= val(s.nInUse) <= i,
            forall|k: int| 0 <= k < val(s.nInUse) ==> ini(#[trigger] s.seqToUnseq[k]),
        decreases 256 - i,
    {
        if ga(&s.inUse, i as usize) != 0 {
            let n = gs(&s.nInUse);
            s.seqToUnseq[n as usize] = mk(i as u8);
            s.nInUse = mk(n + 1);
        }
        i = i + 1;
    }
}

// ------------------------------------------------------- the header arms
/// Arms BZ_X_MAGIC_1 to BZ_X_ORIGPTR_3 and BZ_X_ENDHDR_2 to BZ_X_CCRC_4.
pub fn arm_hdr(
    pc: i32,
    s: &mut DState,
    strm: &mut BzStream,
    l: &mut Loc,
    Tracked(h): Tracked<&mut Heap>,
    Tracked(inp): Tracked<&Arr<u8>>,
) -> (r: Step)
    requires
        (BZ_X_MAGIC_1 <= pc <= BZ_X_ORIGPTR_3) || (BZ_X_ENDHDR_2 <= pc <= BZ_X_CCRC_4),
        inv_at(pc, *old(s), *old(l), *old(h)),
        in_ok(*old(strm), *inp),
    ensures
        step_post(*old(s), *old(strm), *final(s), *final(strm), *final(l), *final(h), *inp, r),
{
    let uc: u8;
    if pc == BZ_X_MAGIC_1 {
        // C decompress.c:197-198
        //    GET_UCHAR(BZ_X_MAGIC_1, uc);
        //    if (uc != BZ_HDR_B) RETURN(BZ_DATA_ERROR_MAGIC);
        s.state = BZ_X_MAGIC_1;
        match get_bits(s, strm, 8, Tracked(inp)) {
            Some(v) => uc = v as u8,
            None => return Step::Ret(BZ_OK),
        }
        if uc != BZ_HDR_B {
            return Step::Ret(BZ_DATA_ERROR_MAGIC);
        }
        Step::Next(BZ_X_MAGIC_2)
    } else if pc == BZ_X_MAGIC_2 {
        // C decompress.c:200-201
        //    GET_UCHAR(BZ_X_MAGIC_2, uc);
        //    if (uc != BZ_HDR_Z) RETURN(BZ_DATA_ERROR_MAGIC);
        s.state = BZ_X_MAGIC_2;
        match get_bits(s, strm, 8, Tracked(inp)) {
            Some(v) => uc = v as u8,
            None => return Step::Ret(BZ_OK),
        }
        if uc != BZ_HDR_Z {
            return Step::Ret(BZ_DATA_ERROR_MAGIC);
        }
        Step::Next(BZ_X_MAGIC_3)
    } else if pc == BZ_X_MAGIC_3 {
        // C decompress.c:203-204
        //    GET_UCHAR(BZ_X_MAGIC_3, uc)
        //    if (uc != BZ_HDR_h) RETURN(BZ_DATA_ERROR_MAGIC);
        s.state = BZ_X_MAGIC_3;
        match get_bits(s, strm, 8, Tracked(inp)) {
            Some(v) => uc = v as u8,
            None => return Step::Ret(BZ_OK),
        }
        if uc != BZ_HDR_h {
            return Step::Ret(BZ_DATA_ERROR_MAGIC);
        }
        Step::Next(BZ_X_MAGIC_4)
    } else if pc == BZ_X_MAGIC_4 {
        arm_magic_4(s, strm, l, Tracked(h), Tracked(inp))
    } else if pc == BZ_X_BLKHDR_1 {
        // C decompress.c:222-225
        //    GET_UCHAR(BZ_X_BLKHDR_1, uc);
        //    if (uc == 0x17) goto endhdr_2;
        //    if (uc != 0x31) RETURN(BZ_DATA_ERROR);
        s.state = BZ_X_BLKHDR_1;
        match get_bits(s, strm, 8, Tracked(inp)) {
            Some(v) => uc = v as u8,
            None => return Step::Ret(BZ_OK),
        }
        if uc == 0x17 {
            // endhdr_2: is the label of GET_UCHAR(BZ_X_ENDHDR_2, uc)
            return Step::Next(BZ_X_ENDHDR_2);
        }
        if uc != 0x31 {
            return Step::Ret(BZ_DATA_ERROR);
        }
        Step::Next(BZ_X_BLKHDR_2)
    } else if pc == BZ_X_BLKHDR_2 {
        // C decompress.c:226-227
        //    GET_UCHAR(BZ_X_BLKHDR_2, uc);
        //    if (uc != 0x41) RETURN(BZ_DATA_ERROR);
        s.state = BZ_X_BLKHDR_2;
        match get_bits(s, strm, 8, Tracked(inp)) {
            Some(v) => uc = v as u8,
            None => return Step::Ret(BZ_OK),
        }
        if uc != 0x41 {
            return Step::Ret(BZ_DATA_ERROR);
        }
        Step::Next(BZ_X_BLKHDR_3)
    } else if pc == BZ_X_BLKHDR_3 {
        // C decompress.c:228-229
        //    GET_UCHAR(BZ_X_BLKHDR_3, uc);
        //    if (uc != 0x59) RETURN(BZ_DATA_ERROR);
        s.state = BZ_X_BLKHDR_3;
        match get_bits(s, strm, 8, Tracked(inp)) {
            Some(v) => uc = v as u8,
            None => return Step::Ret(BZ_OK),
        }
        if uc != 0x59 {
            return Step::Ret(BZ_DATA_ERROR);
        }
        Step::Next(BZ_X_BLKHDR_4)
    } else if pc == BZ_X_BLKHDR_4 {
        // C decompress.c:230-231
        //    GET_UCHAR(BZ_X_BLKHDR_4, uc);
        //    if (uc != 0x26) RETURN(BZ_DATA_ERROR);
        s.state = BZ_X_BLKHDR_4;
        match get_bits(s, strm, 8, Tracked(inp)) {
            Some(v) => uc = v as u8,
            None => return Step::Ret(BZ_OK),
        }
        if uc != 0x26 {
            return Step::Ret(BZ_DATA_ERROR);
        }
        Step::Next(BZ_X_BLKHDR_5)
    } else if pc == BZ_X_BLKHDR_5 {
        // C decompress.c:232-233
        //    GET_UCHAR(BZ_X_BLKHDR_5, uc);
        //    if (uc != 0x53) RETURN(BZ_DATA_ERROR);
        s.state = BZ_X_BLKHDR_5;
        match get_bits(s, strm, 8, Tracked(inp)) {
            Some(v) => uc = v as u8,
            None => return Step::Ret(BZ_OK),
        }
        if uc != 0x53 {
            return Step::Ret(BZ_DATA_ERROR);
        }
        Step::Next(BZ_X_BLKHDR_6)
    } else if pc == BZ_X_BLKHDR_6 {
        // C decompress.c:234-241
        //    GET_UCHAR(BZ_X_BLKHDR_6, uc);
        //    if (uc != 0x59) RETURN(BZ_DATA_ERROR);
        //
        //    s->currBlockNo++;
        //    if (s->verbosity >= 2)
        //       VPrintf1 ( "\n    [%u: huff+mtf ", s->currBlockNo );
        //
        //    s->storedBlockCRC = 0;
        s.state = BZ_X_BLKHDR_6;
        match get_bits(s, strm, 8, Tracked(inp)) {
            Some(v) => uc = v as u8,
            None => return Step::Ret(BZ_OK),
        }
        if uc != 0x59 {
            return Step::Ret(BZ_DATA_ERROR);
        }
        // currBlockNo is a UInt32 (patch counters-0002): wraps
        s.currBlockNo = s.currBlockNo.wrapping_add(1);
        // (the VPrintf1 is left out: NOTES.md, deviation D3)
        s.storedBlockCRC = mk(0u32);
        Step::Next(BZ_X_BCRC_1)
    } else if BZ_X_BCRC_1 <= pc && pc <= BZ_X_BCRC_4 {
        // C decompress.c:242-249, one arm per label:
        //    GET_UCHAR(BZ_X_BCRC_1, uc);
        //    s->storedBlockCRC = (s->storedBlockCRC << 8) | ((UInt32)uc);
        //    (and the same for BZ_X_BCRC_2, _3, _4)
        s.state = pc;
        match get_bits(s, strm, 8, Tracked(inp)) {
            Some(v) => uc = v as u8,
            None => return Step::Ret(BZ_OK),
        }
        s.storedBlockCRC = mk((gs(&s.storedBlockCRC) << 8u32) | (uc as u32));
        if pc == BZ_X_BCRC_4 {
            Step::Next(BZ_X_RANDBIT)
        } else {
            Step::Next(pc + 1)
        }
    } else if pc == BZ_X_RANDBIT {
        // C decompress.c:251-253
        //    GET_BITS(BZ_X_RANDBIT, s->blockRandomised, 1);
        //
        //    s->origPtr = 0;
        s.state = BZ_X_RANDBIT;
        match get_bits(s, strm, 1, Tracked(inp)) {
            Some(v) => s.blockRandomised = mk(v as u8),
            None => return Step::Ret(BZ_OK),
        }
        s.origPtr = mk(0i32);
        proof {
            reveal_with_fuel(p2, 2);
        }
        Step::Next(BZ_X_ORIGPTR_1)
    } else if pc == BZ_X_ORIGPTR_1 || pc == BZ_X_ORIGPTR_2 {
        // C decompress.c:254-257
        //    GET_UCHAR(BZ_X_ORIGPTR_1, uc);
        //    s->origPtr = (s->origPtr << 8) | ((Int32)uc);
        //    (and the same for BZ_X_ORIGPTR_2)
        s.state = pc;
        match get_bits(s, strm, 8, Tracked(inp)) {
            Some(v) => uc = v as u8,
            None => return Step::Ret(BZ_OK),
        }
        let o = gs(&s.origPtr);
        proof {
            reveal_with_fuel(p2, 17);
            assert(p2(0) == 1 && p2(8) == 256 && p2(16) == 0x1_0000);
        }
        // `s->origPtr << 8` is an int shift: no UB as origPtr < 2^16
        assert(0 <= o < 0x1_0000);
        let o8 = o << 8u32;
        assert(o8 == o * 256) by (bit_vector)
            requires
                o8 == o << 8u32,
                0 <= o < 0x1_0000,
        ;
        let o2 = o8 | (uc as i32);
        assert(o2 == o8 + uc) by (bit_vector)
            requires
                o8 == o << 8u32,
                0 <= o < 0x1_0000,
                o2 == o8 | (uc as i32),
        ;
        s.origPtr = mk(o2);
        Step::Next(pc + 1)
    } else if pc == BZ_X_ORIGPTR_3 {
        arm_origptr_3(s, strm, l, Tracked(h), Tracked(inp))
    } else if pc == BZ_X_ENDHDR_2 {
        // C decompress.c:588-591
        //  endhdr_2:
        //    GET_UCHAR(BZ_X_ENDHDR_2, uc);
        //    if (uc != 0x72) RETURN(BZ_DATA_ERROR);
        s.state = BZ_X_ENDHDR_2;
        match get_bits(s, strm, 8, Tracked(inp)) {
            Some(v) => uc = v as u8,
            None => return Step::Ret(BZ_OK),
        }
        if uc != 0x72 {
            return Step::Ret(BZ_DATA_ERROR);
        }
        Step::Next(BZ_X_ENDHDR_3)
    } else if pc == BZ_X_ENDHDR_3 {
        // C decompress.c:592-593
        //    GET_UCHAR(BZ_X_ENDHDR_3, uc);
        //    if (uc != 0x45) RETURN(BZ_DATA_ERROR);
        s.state = BZ_X_ENDHDR_3;
        match get_bits(s, strm, 8, Tracked(inp)) {
            Some(v) => uc = v as u8,
            None => return Step::Ret(BZ_OK),
        }
        if uc != 0x45 {
            return Step::Ret(BZ_DATA_ERROR);
        }
        Step::Next(BZ_X_ENDHDR_4)
    } else if pc == BZ_X_ENDHDR_4 {
        // C decompress.c:594-595
        //    GET_UCHAR(BZ_X_ENDHDR_4, uc);
        //    if (uc != 0x38) RETURN(BZ_DATA_ERROR);
        s.state = BZ_X_ENDHDR_4;
        match get_bits(s, strm, 8, Tracked(inp)) {
            Some(v) => uc = v as u8,
            None => return Step::Ret(BZ_OK),
        }
        if uc != 0x38 {
            return Step::Ret(BZ_DATA_ERROR);
        }
        Step::Next(BZ_X_ENDHDR_5)
    } else if pc == BZ_X_ENDHDR_5 {
        // C decompress.c:596-597
        //    GET_UCHAR(BZ_X_ENDHDR_5, uc);
        //    if (uc != 0x50) RETURN(BZ_DATA_ERROR);
        s.state = BZ_X_ENDHDR_5;
        match get_bits(s, strm, 8, Tracked(inp)) {
            Some(v) => uc = v as u8,
            None => return Step::Ret(BZ_OK),
        }
        if uc != 0x50 {
            return Step::Ret(BZ_DATA_ERROR);
        }
        Step::Next(BZ_X_ENDHDR_6)
    } else if pc == BZ_X_ENDHDR_6 {
        // C decompress.c:598-601
        //    GET_UCHAR(BZ_X_ENDHDR_6, uc);
        //    if (uc != 0x90) RETURN(BZ_DATA_ERROR);
        //
        //    s->storedCombinedCRC = 0;
        s.state = BZ_X_ENDHDR_6;
        match get_bits(s, strm, 8, Tracked(inp)) {
            Some(v) => uc = v as u8,
            None => return Step::Ret(BZ_OK),
        }
        if uc != 0x90 {
            return Step::Ret(BZ_DATA_ERROR);
        }
        s.storedCombinedCRC = mk(0u32);
        Step::Next(BZ_X_CCRC_1)
    } else {
        // C decompress.c:602-612, one arm per label:
        //    GET_UCHAR(BZ_X_CCRC_1, uc);
        //    s->storedCombinedCRC = (s->storedCombinedCRC << 8) | ((UInt32)uc);
        //    (and the same for BZ_X_CCRC_2, _3, _4, after which:)
        //    s->state = BZ_X_IDLE;
        //    RETURN(BZ_STREAM_END);
        s.state = pc;
        match get_bits(s, strm, 8, Tracked(inp)) {
            Some(v) => uc = v as u8,
            None => return Step::Ret(BZ_OK),
        }
        s.storedCombinedCRC = mk((gs(&s.storedCombinedCRC) << 8u32) | (uc as u32));
        if pc == BZ_X_CCRC_4 {
            s.state = BZ_X_IDLE;
            Step::Ret(BZ_STREAM_END)
        } else {
            Step::Next(pc + 1)
        }
    }
}

proof fn lemma_align_u16(x: int)
    requires
        x % 8 == 0,
    ensures
        align_of::<u16>() > 0,
        size_of::<u16>() % align_of::<u16>() == 0,
        x % (align_of::<u16>() as int) == 0,
{
    broadcast use {vstd::layout::align_properties, vstd::layout::align_nonzero};

    let a = align_of::<u16>() as int;
    assert(2int % a == 0 && a > 0);
    assert(a == 1 || a == 2) by (nonlinear_arith)
        requires
            2int % a == 0,
            a > 0,
    ;
    assert(x % a == 0) by (nonlinear_arith)
        requires
            x % 8 == 0,
            a == 1 || a == 2,
    ;
}

proof fn lemma_align_u32(x: int)
    requires
        x % 8 == 0,
    ensures
        align_of::<u32>() > 0,
        size_of::<u32>() % align_of::<u32>() == 0,
        x % (align_of::<u32>() as int) == 0,
{
    broadcast use {vstd::layout::align_properties, vstd::layout::align_nonzero};

    let a = align_of::<u32>() as int;
    assert(4int % a == 0 && a > 0);
    assert(a == 1 || a == 2 || a == 4) by (nonlinear_arith)
        requires
            4int % a == 0,
            a > 0,
    ;
    assert(x % a == 0) by (nonlinear_arith)
        requires
            x % 8 == 0,
            a == 1 || a == 2 || a == 4,
    ;
}

/// Arm BZ_X_MAGIC_4: decompress.c:206-220.
pub fn arm_magic_4(
    s: &mut DState,
    strm: &mut BzStream,
    l: &mut Loc,
    Tracked(h): Tracked<&mut Heap>,
    Tracked(inp): Tracked<&Arr<u8>>,
) -> (r: Step)
    requires
        inv_at(BZ_X_MAGIC_4, *old(s), *old(l), *old(h)),
        in_ok(*old(strm), *inp),
    ensures
        step_post(*old(s), *old(strm), *final(s), *final(strm), *final(l), *final(h), *inp, r),
{
    // GET_BITS(BZ_X_MAGIC_4, s->blockSize100k, 8)
    s.state = BZ_X_MAGIC_4;
    match get_bits(s, strm, 8, Tracked(inp)) {
        Some(v) => s.blockSize100k = mk(v as i32),
        None => return Step::Ret(BZ_OK),
    }
    // if (s->blockSize100k < (BZ_HDR_0 + 1) ||
    //     s->blockSize100k > (BZ_HDR_0 + 9)) RETURN(BZ_DATA_ERROR_MAGIC);
    if gs(&s.blockSize100k) < (BZ_HDR_0 + 1) || gs(&s.blockSize100k) > (BZ_HDR_0 + 9) {
        return Step::Ret(BZ_DATA_ERROR_MAGIC);
    }
    // s->blockSize100k -= BZ_HDR_0;
    s.blockSize100k = mk(gs(&s.blockSize100k) - BZ_HDR_0);
    let bs = gs(&s.blockSize100k);
    // if (s->smallDecompress) {
    if s.smallDecompress != 0 {
        // s->ll16 = BZALLOC( s->blockSize100k * 100000 * sizeof(UInt16) );
        // (Int32 * int * size_t is a size_t, passed as the int nnn)
        let n16: usize = (bs * 100000) as usize * core::mem::size_of::<u16>();
        let (p16, Tracked(raw16)) = call_bzalloc(strm, n16 as i32);
        s.ll16 = p16 as *mut u16;
        // s->ll4  = BZALLOC(
        //              ((1 + s->blockSize100k * 100000) >> 1) * sizeof(UChar)
        //           );
        let x4: i32 = 1 + bs * 100000;
        let y4: i32 = x4 >> 1u32;
        assert(y4 == x4 / 2) by (bit_vector)
            requires
                0 <= x4,
                y4 == x4 >> 1u32,
        ;
        let n4: usize = y4 as usize * core::mem::size_of::<u8>();
        let (p4, Tracked(raw4)) = call_bzalloc(strm, n4 as i32);
        s.ll4 = p4;
        if s.ll16 != core::ptr::null_mut() {
            proof {
                lemma_align_u16(s.ll16.addr() as int);
                h.ll16 = carve::<u16>(raw16, s.ll16, (bs * 100000) as nat);
            }
        }
        if s.ll4 != core::ptr::null_mut() {
            proof {
                broadcast use vstd::layout::align_of_u8;
                h.ll4 = carve::<u8>(raw4, s.ll4, ((1 + bs * 100000) / 2) as nat);
            }
        }
        // if (s->ll16 == NULL || s->ll4 == NULL) RETURN(BZ_MEM_ERROR);
        if s.ll16 == core::ptr::null_mut() || s.ll4 == core::ptr::null_mut() {
            return Step::Ret(BZ_MEM_ERROR);
        }
        // Not in the C (deviation D1, NOTES.md): ll4 is zero-filled, because
        // SET_LL4 reads the byte it updates, which the C leaves uninitialized.
        let mut k: usize = 0;
        while k < n4
            invariant
                h.ll4.wf(),
                h.ll4.base == s.ll4,
                h.ll4.n == n4,
                k <= n4,
                forall|m: int| 0 <= m < k ==> (#[trigger] h.ll4.m[m]).is_init(),
            decreases n4 - k,
        {
            wr(s.ll4, k, 0u8, Tracked(&mut h.ll4));
            k = k + 1;
        }
    } else {
        // s->tt  = BZALLOC( s->blockSize100k * 100000 * sizeof(Int32) );
        let nt: usize = (bs * 100000) as usize * core::mem::size_of::<i32>();
        let (pt, Tracked(rawt)) = call_bzalloc(strm, nt as i32);
        s.tt = pt as *mut u32;
        // if (s->tt == NULL) RETURN(BZ_MEM_ERROR);
        if s.tt == core::ptr::null_mut() {
            return Step::Ret(BZ_MEM_ERROR);
        }
        proof {
            lemma_align_u32(s.tt.addr() as int);
            h.tt = carve::<u32>(rawt, s.tt, (bs * 100000) as nat);
        }
    }
    // next: GET_UCHAR(BZ_X_BLKHDR_1, uc);
    Step::Next(BZ_X_BLKHDR_1)
}

/// Arm BZ_X_ORIGPTR_3: decompress.c:258-268 (up to the first GET_BIT of the
/// mapping table).
pub fn arm_origptr_3(
    s: &mut DState,
    strm: &mut BzStream,
    l: &mut Loc,
    Tracked(h): Tracked<&mut Heap>,
    Tracked(inp): Tracked<&Arr<u8>>,
) -> (r: Step)
    requires
        inv_at(BZ_X_ORIGPTR_3, *old(s), *old(l), *old(h)),
        in_ok(*old(strm), *inp),
    ensures
        step_post(*old(s), *old(strm), *final(s), *final(strm), *final(l), *final(h), *inp, r),
{
    let uc: u8;
    // GET_UCHAR(BZ_X_ORIGPTR_3, uc);
    // s->origPtr = (s->origPtr << 8) | ((Int32)uc);
    s.state = BZ_X_ORIGPTR_3;
    match get_bits(s, strm, 8, Tracked(inp)) {
        Some(v) => uc = v as u8,
        None => return Step::Ret(BZ_OK),
    }
    let o = gs(&s.origPtr);
    proof {
        reveal_with_fuel(p2, 17);
        assert(p2(16) == 0x1_0000);
    }
    // `s->origPtr << 8` is an int shift: no UB as origPtr < 2^16
    assert(0 <= o < 0x1_0000);
    let o8 = o << 8u32;
    assert(o8 == o * 256) by (bit_vector)
        requires
            o8 == o << 8u32,
            0 <= o < 0x1_0000,
    ;
    let o2 = o8 | (uc as i32);
    assert(o2 == o8 + uc) by (bit_vector)
        requires
            o8 == o << 8u32,
            0 <= o < 0x1_0000,
            o2 == o8 | (uc as i32),
    ;
    s.origPtr = mk(o2);
    // if (s->origPtr < 0)
    //    RETURN(BZ_DATA_ERROR);
    if gs(&s.origPtr) < 0 {
        return Step::Ret(BZ_DATA_ERROR);
    }
    // if (s->origPtr > 10 + 100000*s->blockSize100k)
    //    RETURN(BZ_DATA_ERROR);
    if gs(&s.origPtr) > 10 + 100000 * gs(&s.blockSize100k) {
        return Step::Ret(BZ_DATA_ERROR);
    }
    // /*--- Receive the mapping table ---*/
    // for (i = 0; i < 16; i++) {
    //    GET_BIT(BZ_X_MAPPING_1, uc);
    l.i = 0;
    Step::Next(BZ_X_MAPPING_1)
}

// ------------------------------------------------------- the table arms
/// The rest of the loops of decompress.c:276-284 from (i, j = 0), after the
/// inUse16 bits: the next GET_BIT(BZ_X_MAPPING_2), or makeMaps_d.
pub fn mapping_2_from(s: &mut DState, l: &mut Loc, Tracked(h): Tracked<&Heap>) -> (r: Step)
    requires
        hdr_ok(*old(s), *h),
        0 <= old(l).i <= 16,
        rows_ok(*old(l)),
        0 <= old(s).bsLive <= 32,
        forall|k: int| 0 <= k < 16 ==> ini(#[trigger] old(s).inUse16[k]),
        forall|k: int| 0 <= k < 256 ==> ini(#[trigger] old(s).inUse[k]),
    ensures
        final(s).strm == old(s).strm,
        final(s).smallDecompress == old(s).smallDecompress,
        final(s).bsLive == old(s).bsLive,
        final(s).state == old(s).state,
        heap_own(*final(s), *h),
        match r {
            Step::Next(n) => inv_at(n, *final(s), *final(l), *h),
            Step::Ret(v) => v != BZ_OK && v != BZ_STREAM_END,
            Step::Exit(_) => false,
        },
{
    // for (i = 0; i < 16; i++)
    //    if (s->inUse16[i])
    //       for (j = 0; j < 16; j++) {
    //          GET_BIT(BZ_X_MAPPING_2, uc);
    //          if (uc == 1) s->inUse[i * 16 + j] = True;
    //       }
    while l.i < 16
        invariant
            hdr_ok(*s, *h),
            0 <= l.i <= 16,
            rows_ok(*l),
            0 <= s.bsLive <= 32,
            s.strm == old(s).strm,
            s.smallDecompress == old(s).smallDecompress,
            s.bsLive == old(s).bsLive,
            forall|k: int| 0 <= k < 16 ==> ini(#[trigger] s.inUse16[k]),
            forall|k: int| 0 <= k < 256 ==> ini(#[trigger] s.inUse[k]),
        decreases 16 - l.i,
    {
        if ga(&s.inUse16, l.i as usize) != 0 {
            l.j = 0;
            return Step::Next(BZ_X_MAPPING_2);
        }
        l.i = l.i + 1;
    }
    // makeMaps_d ( s );
    makeMaps_d(s);
    // if (s->nInUse == 0) RETURN(BZ_DATA_ERROR);
    if gs(&s.nInUse) == 0 {
        return Step::Ret(BZ_DATA_ERROR);
    }
    // alphaSize = s->nInUse+2;
    l.alphaSize = gs(&s.nInUse) + 2;
    // /*--- Now the selectors ---*/
    // GET_BITS(BZ_X_SELECTOR_1, nGroups, 3);
    Step::Next(BZ_X_SELECTOR_1)
}

/// Arms BZ_X_MAPPING_1 to BZ_X_CODING_3: decompress.c:267-335.
pub fn arm_tab(
    pc: i32,
    s: &mut DState,
    strm: &mut BzStream,
    l: &mut Loc,
    Tracked(h): Tracked<&mut Heap>,
    Tracked(inp): Tracked<&Arr<u8>>,
) -> (r: Step)
    requires
        BZ_X_MAPPING_1 <= pc <= BZ_X_CODING_3,
        inv_at(pc, *old(s), *old(l), *old(h)),
        in_ok(*old(strm), *inp),
    ensures
        step_post(*old(s), *old(strm), *final(s), *final(strm), *final(l), *final(h), *inp, r),
{
    if pc == BZ_X_MAPPING_1 {
        arm_mapping_1(s, strm, l, Tracked(h), Tracked(inp))
    } else if pc == BZ_X_MAPPING_2 {
        arm_mapping_2(s, strm, l, Tracked(h), Tracked(inp))
    } else if pc == BZ_X_SELECTOR_1 {
        arm_selector_1(s, strm, l, Tracked(h), Tracked(inp))
    } else if pc == BZ_X_SELECTOR_2 {
        arm_selector_2(s, strm, l, Tracked(h), Tracked(inp))
    } else if pc == BZ_X_SELECTOR_3 {
        arm_selector_3(s, strm, l, Tracked(h), Tracked(inp))
    } else if pc == BZ_X_CODING_1 {
        arm_coding_1(s, strm, l, Tracked(h), Tracked(inp))
    } else if pc == BZ_X_CODING_2 {
        arm_coding_2(s, strm, l, Tracked(h), Tracked(inp))
    } else {
        arm_coding_3(s, strm, l, Tracked(h), Tracked(inp))
    }
}

pub fn arm_mapping_1(
    s: &mut DState,
    strm: &mut BzStream,
    l: &mut Loc,
    Tracked(h): Tracked<&mut Heap>,
    Tracked(inp): Tracked<&Arr<u8>>,
) -> (r: Step)
    requires
        inv_at(BZ_X_MAPPING_1, *old(s), *old(l), *old(h)),
        in_ok(*old(strm), *inp),
    ensures
        step_post(*old(s), *old(strm), *final(s), *final(strm), *final(l), *final(h), *inp, r),
{
    let uc: u8;
    // C decompress.c:267-282
    //    for (i = 0; i < 16; i++) {
    //       GET_BIT(BZ_X_MAPPING_1, uc);
    //       if (uc == 1)
    //          s->inUse16[i] = True; else
    //          s->inUse16[i] = False;
    //    }
    //
    //    for (i = 0; i < 256; i++) s->inUse[i] = False;
    //
    //    for (i = 0; i < 16; i++)
    //       if (s->inUse16[i])
    //          for (j = 0; j < 16; j++) {
    //             GET_BIT(BZ_X_MAPPING_2, uc);
    s.state = BZ_X_MAPPING_1;
    match get_bits(s, strm, 1, Tracked(inp)) {
        Some(v) => uc = v as u8,
        None => return Step::Ret(BZ_OK),
    }
    if uc == 1 {
        s.inUse16[l.i as usize] = mk(True);
    } else {
        s.inUse16[l.i as usize] = mk(False);
    }
    l.i = l.i + 1;
    if l.i < 16 {
        return Step::Next(BZ_X_MAPPING_1);
    }
    l.i = 0;
    while l.i < 256
        invariant
            0 <= l.i <= 256,
            forall|k: int| 0 <= k < l.i ==> ini(#[trigger] s.inUse[k]),
        decreases 256 - l.i,
    {
        s.inUse[l.i as usize] = mk(False);
        l.i = l.i + 1;
    }
    l.i = 0;
    mapping_2_from(s, l, Tracked(&*h))
}

pub fn arm_mapping_2(
    s: &mut DState,
    strm: &mut BzStream,
    l: &mut Loc,
    Tracked(h): Tracked<&mut Heap>,
    Tracked(inp): Tracked<&Arr<u8>>,
) -> (r: Step)
    requires
        inv_at(BZ_X_MAPPING_2, *old(s), *old(l), *old(h)),
        in_ok(*old(strm), *inp),
    ensures
        step_post(*old(s), *old(strm), *final(s), *final(strm), *final(l), *final(h), *inp, r),
{
    let uc: u8;
    // C decompress.c:279-280 (and the loops around them, 276-278)
    //             GET_BIT(BZ_X_MAPPING_2, uc);
    //             if (uc == 1) s->inUse[i * 16 + j] = True;
    //          }
    s.state = BZ_X_MAPPING_2;
    match get_bits(s, strm, 1, Tracked(inp)) {
        Some(v) => uc = v as u8,
        None => return Step::Ret(BZ_OK),
    }
    if uc == 1 {
        s.inUse[(l.i * 16 + l.j) as usize] = mk(True);
    }
    l.j = l.j + 1;
    if l.j < 16 {
        return Step::Next(BZ_X_MAPPING_2);
    }
    l.i = l.i + 1;
    mapping_2_from(s, l, Tracked(&*h))
}

pub fn arm_selector_1(
    s: &mut DState,
    strm: &mut BzStream,
    l: &mut Loc,
    Tracked(h): Tracked<&mut Heap>,
    Tracked(inp): Tracked<&Arr<u8>>,
) -> (r: Step)
    requires
        inv_at(BZ_X_SELECTOR_1, *old(s), *old(l), *old(h)),
        in_ok(*old(strm), *inp),
    ensures
        step_post(*old(s), *old(strm), *final(s), *final(strm), *final(l), *final(h), *inp, r),
{
    let uc: u8;
    // C decompress.c:287-288
    //    GET_BITS(BZ_X_SELECTOR_1, nGroups, 3);
    //    if (nGroups < 2 || nGroups > BZ_N_GROUPS) RETURN(BZ_DATA_ERROR);
    s.state = BZ_X_SELECTOR_1;
    match get_bits(s, strm, 3, Tracked(inp)) {
        Some(v) => l.nGroups = v as i32,
        None => return Step::Ret(BZ_OK),
    }
    if l.nGroups < 2 || l.nGroups > BZ_N_GROUPS {
        return Step::Ret(BZ_DATA_ERROR);
    }
    Step::Next(BZ_X_SELECTOR_2)
}

pub fn arm_selector_2(
    s: &mut DState,
    strm: &mut BzStream,
    l: &mut Loc,
    Tracked(h): Tracked<&mut Heap>,
    Tracked(inp): Tracked<&Arr<u8>>,
) -> (r: Step)
    requires
        inv_at(BZ_X_SELECTOR_2, *old(s), *old(l), *old(h)),
        in_ok(*old(strm), *inp),
    ensures
        step_post(*old(s), *old(strm), *final(s), *final(strm), *final(l), *final(h), *inp, r),
{
    let uc: u8;
    // C decompress.c:289-294
    //    GET_BITS(BZ_X_SELECTOR_2, nSelectors, 15);
    //    if (nSelectors < 1) RETURN(BZ_DATA_ERROR);
    //    for (i = 0; i < nSelectors; i++) {
    //       j = 0;
    //       while (True) {
    //          GET_BIT(BZ_X_SELECTOR_3, uc);
    s.state = BZ_X_SELECTOR_2;
    match get_bits(s, strm, 15, Tracked(inp)) {
        Some(v) => l.nSelectors = v as i32,
        None => return Step::Ret(BZ_OK),
    }
    if l.nSelectors < 1 {
        return Step::Ret(BZ_DATA_ERROR);
    }
    l.i = 0;
    l.j = 0;
    Step::Next(BZ_X_SELECTOR_3)
}

pub fn arm_selector_3(
    s: &mut DState,
    strm: &mut BzStream,
    l: &mut Loc,
    Tracked(h): Tracked<&mut Heap>,
    Tracked(inp): Tracked<&Arr<u8>>,
) -> (r: Step)
    requires
        inv_at(BZ_X_SELECTOR_3, *old(s), *old(l), *old(h)),
        in_ok(*old(strm), *inp),
    ensures
        step_post(*old(s), *old(strm), *final(s), *final(strm), *final(l), *final(h), *inp, r),
{
    let uc: u8;
    // C decompress.c:294-304
    //          GET_BIT(BZ_X_SELECTOR_3, uc);
    //          if (uc == 0) break;
    //          j++;
    //          if (j >= nGroups) RETURN(BZ_DATA_ERROR);
    //       }
    //       if (i < BZ_MAX_SELECTORS)
    //         s->selectorMtf[i] = j;
    //    }
    s.state = BZ_X_SELECTOR_3;
    match get_bits(s, strm, 1, Tracked(inp)) {
        Some(v) => uc = v as u8,
        None => return Step::Ret(BZ_OK),
    }
    if uc != 0 {
        l.j = l.j + 1;
        if l.j >= l.nGroups {
            return Step::Ret(BZ_DATA_ERROR);
        }
        return Step::Next(BZ_X_SELECTOR_3);
    }
    if l.i < BZ_MAX_SELECTORS {
        s.selectorMtf[l.i as usize] = mk(l.j as u8);
    }
    l.i = l.i + 1;
    if l.i < l.nSelectors {
        l.j = 0;
        return Step::Next(BZ_X_SELECTOR_3);
    }
    selectors_done(s, l, Tracked(&*h))
}

pub fn arm_coding_1(
    s: &mut DState,
    strm: &mut BzStream,
    l: &mut Loc,
    Tracked(h): Tracked<&mut Heap>,
    Tracked(inp): Tracked<&Arr<u8>>,
) -> (r: Step)
    requires
        inv_at(BZ_X_CODING_1, *old(s), *old(l), *old(h)),
        in_ok(*old(strm), *inp),
    ensures
        step_post(*old(s), *old(strm), *final(s), *final(strm), *final(l), *final(h), *inp, r),
{
    let uc: u8;
    // C decompress.c:324-328
    //       GET_BITS(BZ_X_CODING_1, curr, 5);
    //       for (i = 0; i < alphaSize; i++) {
    //          while (True) {
    //             if (curr < 1 || curr > 20) RETURN(BZ_DATA_ERROR);
    //             GET_BIT(BZ_X_CODING_2, uc);
    s.state = BZ_X_CODING_1;
    match get_bits(s, strm, 5, Tracked(inp)) {
        Some(v) => l.curr = v as i32,
        None => return Step::Ret(BZ_OK),
    }
    l.i = 0;
    if l.curr < 1 || l.curr > 20 {
        return Step::Ret(BZ_DATA_ERROR);
    }
    Step::Next(BZ_X_CODING_2)
}

pub fn arm_coding_2(
    s: &mut DState,
    strm: &mut BzStream,
    l: &mut Loc,
    Tracked(h): Tracked<&mut Heap>,
    Tracked(inp): Tracked<&Arr<u8>>,
) -> (r: Step)
    requires
        inv_at(BZ_X_CODING_2, *old(s), *old(l), *old(h)),
        in_ok(*old(strm), *inp),
    ensures
        step_post(*old(s), *old(strm), *final(s), *final(strm), *final(l), *final(h), *inp, r),
{
    let uc: u8;
    // C decompress.c:328-335
    //             GET_BIT(BZ_X_CODING_2, uc);
    //             if (uc == 0) break;
    //             GET_BIT(BZ_X_CODING_3, uc);
    //             if (uc == 0) curr++; else curr--;
    //          }
    //          s->len[t][i] = curr;
    //       }
    //    }
    s.state = BZ_X_CODING_2;
    match get_bits(s, strm, 1, Tracked(inp)) {
        Some(v) => uc = v as u8,
        None => return Step::Ret(BZ_OK),
    }
    if uc != 0 {
        return Step::Next(BZ_X_CODING_3);
    }
    s.len[l.t as usize][l.i as usize] = mk(l.curr as u8);
    l.i = l.i + 1;
    if l.i < l.alphaSize {
        if l.curr < 1 || l.curr > 20 {
            return Step::Ret(BZ_DATA_ERROR);
        }
        return Step::Next(BZ_X_CODING_2);
    }
    l.t = l.t + 1;
    if l.t < l.nGroups {
        return Step::Next(BZ_X_CODING_1);
    }
    coding_done(s, l, Tracked(&*h))
}

pub fn arm_coding_3(
    s: &mut DState,
    strm: &mut BzStream,
    l: &mut Loc,
    Tracked(h): Tracked<&mut Heap>,
    Tracked(inp): Tracked<&Arr<u8>>,
) -> (r: Step)
    requires
        inv_at(BZ_X_CODING_3, *old(s), *old(l), *old(h)),
        in_ok(*old(strm), *inp),
    ensures
        step_post(*old(s), *old(strm), *final(s), *final(strm), *final(l), *final(h), *inp, r),
{
    let uc: u8;
    // C decompress.c:330-331 and the loop head 326-327
    //             GET_BIT(BZ_X_CODING_3, uc);
    //             if (uc == 0) curr++; else curr--;
    //          }  (while (True) { if (curr < 1 || curr > 20) RETURN(BZ_DATA_ERROR);
    s.state = BZ_X_CODING_3;
    match get_bits(s, strm, 1, Tracked(inp)) {
        Some(v) => uc = v as u8,
        None => return Step::Ret(BZ_OK),
    }
    if uc == 0 {
        l.curr = l.curr + 1;
    } else {
        l.curr = l.curr - 1;
    }
    if l.curr < 1 || l.curr > 20 {
        return Step::Ret(BZ_DATA_ERROR);
    }
    Step::Next(BZ_X_CODING_2)
}

/// decompress.c:305-324: after the last selector, up to GET_BITS(BZ_X_CODING_1).
pub fn selectors_done(s: &mut DState, l: &mut Loc, Tracked(h): Tracked<&Heap>) -> (r: Step)
    requires
        maps_ok(*old(s), *old(l), *h),
        rows_ok(*old(l)),
        0 <= old(s).bsLive <= 32,
        2 <= old(l).nGroups <= 6,
        1 <= old(l).nSelectors < 0x8000,
        old(l).i == old(l).nSelectors,
        selmtf_ok(*old(s), if old(l).i < 18002 { old(l).i as int } else { 18002 }, old(l).nGroups as int),
    ensures
        final(s).strm == old(s).strm,
        final(s).smallDecompress == old(s).smallDecompress,
        final(s).bsLive == old(s).bsLive,
        r == Step::Next(BZ_X_CODING_1),
        inv_at(BZ_X_CODING_1, *final(s), *final(l), *h),
{
    // if (nSelectors > BZ_MAX_SELECTORS)
    //   nSelectors = BZ_MAX_SELECTORS;
    if l.nSelectors > BZ_MAX_SELECTORS {
        l.nSelectors = BZ_MAX_SELECTORS;
    }
    // /*--- Undo the MTF values for the selectors. ---*/
    // {
    //    UChar pos[BZ_N_GROUPS], tmp, v;
    //    for (v = 0; v < nGroups; v++) pos[v] = v;
    let mut pos: [MaybeUninit<u8>; 6] = [MaybeUninit::uninit();6];
    let mut tmp: u8;
    let mut v: u8;
    v = 0;
    while (v as i32) < l.nGroups
        invariant
            v <= l.nGroups <= 6,
            forall|k: int| 0 <= k < v ==> ini(#[trigger] pos[k]) && val(pos[k]) == k,
        decreases l.nGroups - v,
    {
        pos[v as usize] = mk(v);
        v = v + 1;
    }
    //    for (i = 0; i < nSelectors; i++) {
    //       v = s->selectorMtf[i];
    //       tmp = pos[v];
    //       while (v > 0) { pos[v] = pos[v-1]; v--; }
    //       pos[0] = tmp;
    //       s->selector[i] = tmp;
    //    }
    // }
    l.i = 0;
    while l.i < l.nSelectors
        invariant
            maps_ok(*s, *l, *h),
            2 <= l.nGroups <= 6,
            1 <= l.nSelectors <= 18002,
            0 <= l.i <= l.nSelectors,
            selmtf_ok(*s, l.nSelectors as int, l.nGroups as int),
            forall|k: int| 0 <= k < l.nGroups ==> ini(#[trigger] pos[k]) && val(pos[k]) < l.nGroups,
            forall|k: int| 0 <= k < l.i ==> ini(#[trigger] s.selector[k]) && val(s.selector[k]) < l.nGroups,
            s.strm == old(s).strm,
            s.smallDecompress == old(s).smallDecompress,
            s.bsLive == old(s).bsLive,
            l.gLimit == old(l).gLimit && l.gBase == old(l).gBase && l.gPerm == old(l).gPerm,
        decreases l.nSelectors - l.i,
    {
        v = ga(&s.selectorMtf, l.i as usize);
        tmp = ga(&pos, v as usize);
        while v > 0
            invariant
                (v as int) < l.nGroups <= 6,
                tmp < l.nGroups,
                forall|k: int| 0 <= k < l.nGroups ==> ini(#[trigger] pos[k]) && val(pos[k]) < l.nGroups,
            decreases v,
        {
            pos[v as usize] = pos[(v - 1) as usize];
            v = v - 1;
        }
        pos[0] = mk(tmp);
        s.selector[l.i as usize] = mk(tmp);
        l.i = l.i + 1;
    }
    // /*--- Now the coding tables ---*/
    // for (t = 0; t < nGroups; t++) {
    //    GET_BITS(BZ_X_CODING_1, curr, 5);
    l.t = 0;
    Step::Next(BZ_X_CODING_1)
}

/// decompress.c:337-379: after the last code length, the Huffman tables, the
/// MTF set-up, and the head of the first GET_MTF_VAL.
pub fn coding_done(s: &mut DState, l: &mut Loc, Tracked(h): Tracked<&Heap>) -> (r: Step)
    requires
        sel_ok(*old(s), *old(l), *h),
        rows_ok(*old(l)),
        0 <= old(s).bsLive <= 32,
        old(l).t == old(l).nGroups,
        lens_ok(*old(s), old(l).t as int, old(l).alphaSize as int),
    ensures
        final(s).strm == old(s).strm,
        final(s).smallDecompress == old(s).smallDecompress,
        final(s).bsLive == old(s).bsLive,
        final(s).state == old(s).state,
        heap_own(*final(s), *h),
        match r {
            Step::Next(n) => inv_at(n, *final(s), *final(l), *h),
            Step::Ret(v) => v != BZ_OK && v != BZ_STREAM_END,
            Step::Exit(_) => false,
        },
{
    let mut minLen: i32;
    let mut maxLen: i32;
    // /*--- Create the Huffman decoding tables ---*/
    // for (t = 0; t < nGroups; t++) {
    //    minLen = 32;
    //    maxLen = 0;
    //    for (i = 0; i < alphaSize; i++) {
    //       if (s->len[t][i] > maxLen) maxLen = s->len[t][i];
    //       if (s->len[t][i] < minLen) minLen = s->len[t][i];
    //    }
    //    BZ2_hbCreateDecodeTables (
    //       &(s->limit[t][0]),
    //       &(s->base[t][0]),
    //       &(s->perm[t][0]),
    //       &(s->len[t][0]),
    //       minLen, maxLen, alphaSize
    //    );
    //    s->minLens[t] = minLen;
    // }
    l.t = 0;
    while l.t < l.nGroups
        invariant
            sel_ok(*s, *l, *h),
            0 <= l.t <= l.nGroups,
            lens_ok(*s, l.nGroups as int, l.alphaSize as int),
            forall|u: int| 0 <= u < l.t ==> #[trigger] huff_ok(*s, u, l.alphaSize as int),
            s.strm == old(s).strm,
            s.smallDecompress == old(s).smallDecompress,
            s.bsLive == old(s).bsLive,
            l.gLimit == old(l).gLimit && l.gBase == old(l).gBase && l.gPerm == old(l).gPerm,
        decreases l.nGroups - l.t,
    {
        let t = l.t as usize;
        assert(lens_in(s.len[t as int], l.alphaSize as int, 1, 20));
        minLen = 32;
        maxLen = 0;
        l.i = 0;
        while l.i < l.alphaSize
            invariant
                0 <= l.i <= l.alphaSize <= 258,
                t < 6,
                lens_in(s.len[t as int], l.alphaSize as int, 1, 20),
                l.i == 0 ==> minLen == 32 && maxLen == 0,
                l.i > 0 ==> 1 <= minLen <= maxLen <= 20,
                forall|k: int| 0 <= k < l.i ==> minLen <= val(#[trigger] s.len[t as int][k]) <= maxLen,
            decreases l.alphaSize - l.i,
        {
            if ga(&s.len[t], l.i as usize) as i32 > maxLen {
                maxLen = ga(&s.len[t], l.i as usize) as i32;
            }
            if (ga(&s.len[t], l.i as usize) as i32) < minLen {
                minLen = ga(&s.len[t], l.i as usize) as i32;
            }
            l.i = l.i + 1;
        }
        let ghost s0 = *s;
        BZ2_hbCreateDecodeTables(
            &mut s.limit[t],
            &mut s.base[t],
            &mut s.perm[t],
            &s.len[t],
            minLen,
            maxLen,
            l.alphaSize,
        );
        s.minLens[t] = mk(minLen);
        proof {
            assert forall|u: int| 0 <= u <= t implies #[trigger] huff_ok(*s, u, l.alphaSize as int) by {
                if u < t {
                    assert(huff_ok(s0, u, l.alphaSize as int));
                    assert(s.limit[u] == s0.limit[u] && s.base[u] == s0.base[u]);
                    assert(s.perm[u] == s0.perm[u] && s.minLens[u] == s0.minLens[u]);
                }
            }
        }
        l.t = l.t + 1;
    }
    // /*--- Now the MTF values ---*/
    //
    // EOB      = s->nInUse+1;
    // nblockMAX = 100000 * s->blockSize100k;
    // groupNo  = -1;
    // groupPos = 0;
    l.EOB = gs(&s.nInUse) + 1;
    l.nblockMAX = 100000 * gs(&s.blockSize100k);
    l.groupNo = -1;
    l.groupPos = 0;
    // for (i = 0; i <= 255; i++) s->unzftab[i] = 0;
    let ghost s1 = *s;
    assert(forall|u: int| 0 <= u < l.nGroups ==> #[trigger] huff_ok(s1, u, l.alphaSize as int));
    l.i = 0;
    while l.i <= 255
        invariant
            0 <= l.i <= 256,
            forall|k: int| 0 <= k < l.i ==> ini(#[trigger] s.unzftab[k]) && val(s.unzftab[k]) == 0,
            *s == (DState { unzftab: s.unzftab, ..s1 }),
        decreases 256 - l.i,
    {
        s.unzftab[l.i as usize] = mk(0);
        l.i = l.i + 1;
    }
    // /*-- MTF init --*/
    // {
    //    Int32 ii, jj, kk;
    //    kk = MTFA_SIZE-1;
    //    for (ii = 256 / MTFL_SIZE - 1; ii >= 0; ii--) {
    //       for (jj = MTFL_SIZE-1; jj >= 0; jj--) {
    //          s->mtfa[kk] = (UChar)(ii * MTFL_SIZE + jj);
    //          kk--;
    //       }
    //       s->mtfbase[ii] = kk + 1;
    //    }
    // }
    // /*-- end MTF init --*/
    // (the block's locals ii, jj, kk are declared here)
    let mut ii: i32;
    let mut jj: i32;
    let mut kk: i32;
    let ghost s2 = *s;
    kk = MTFA_SIZE - 1;
    ii = 256 / MTFL_SIZE - 1;
    while ii >= 0
        invariant
            -1 <= ii <= 15,
            kk == 3840 + 16 * ii + 15,
            forall|x: int| 3840 + 16 * (ii + 1) <= x < 4096 ==> ini(#[trigger] s.mtfa[x]) && val(s.mtfa[x]) == x - 3840,
            forall|k: int| ii < k < 16 ==> ini(#[trigger] s.mtfbase[k]) && val(s.mtfbase[k]) == 3840 + 16 * k,
            *s == (DState { mtfa: s.mtfa, mtfbase: s.mtfbase, ..s2 }),
        decreases ii + 1,
    {
        jj = MTFL_SIZE - 1;
        while jj >= 0
            invariant
                0 <= ii <= 15,
                -1 <= jj <= 15,
                kk == 3840 + 16 * ii + jj,
                forall|x: int| 3840 + 16 * ii + jj < x < 4096 ==> ini(#[trigger] s.mtfa[x]) && val(s.mtfa[x]) == x - 3840,
                forall|k: int| ii < k < 16 ==> ini(#[trigger] s.mtfbase[k]) && val(s.mtfbase[k]) == 3840 + 16 * k,
                *s == (DState { mtfa: s.mtfa, mtfbase: s.mtfbase, ..s2 }),
            decreases jj + 1,
        {
            s.mtfa[kk as usize] = mk((ii * MTFL_SIZE + jj) as u8);
            kk = kk - 1;
            jj = jj - 1;
        }
        s.mtfbase[ii as usize] = mk(kk + 1);
        ii = ii - 1;
    }
    // nblock = 0;
    // GET_MTF_VAL(BZ_X_MTF_1, BZ_X_MTF_2, nextSym);
    l.nblock = 0;
    proof {
        assert forall|p: int| 0 <= p < 256 implies lpos(*s, p) == 3840 + p by {
            assert(16 * (p / 16) + p % 16 == p);
        }
        assert(mtf_list_ok(*s));
        assert forall|u: int| 0 <= u < 256 implies ini(#[trigger] s.unzftab[u]) && val(s.unzftab[u]) == cnt_eq(dat(*s, *h), 0, u) by {}
        assert(data_ok(*s, *h, 0));
        assert forall|t: int| 0 <= t < l.nGroups implies #[trigger] huff_ok(*s, t, l.alphaSize as int) by {
            assert(huff_ok(s1, t, l.alphaSize as int));
            assert(s.limit[t] == s1.limit[t] && s.base[t] == s1.base[t]);
            assert(s.perm[t] == s1.perm[t] && s.minLens[t] == s1.minLens[t]);
        }
    }
    gmv_head(BZ_X_MTF_1, s, l, Tracked(h))
}

// ------------------------------------------------------- the MTF arms
/// The state of the MTF decoding outside the GET_MTF_VAL macro.
pub open spec fn mtf_core(s: DState, l: Loc, h: Heap) -> bool {
    &&& sel_ok(s, l, h)
    &&& forall|t: int| 0 <= t < l.nGroups ==> #[trigger] huff_ok(s, t, l.alphaSize as int)
    &&& l.EOB == val(s.nInUse) + 1
    &&& l.nblockMAX == 100000 * val(s.blockSize100k)
    &&& 0 <= l.nblock <= l.nblockMAX
    &&& data_ok(s, h, l.nblock as int)
    &&& mtf_list_ok(s)
    &&& rows_ok(l)
    &&& 0 <= s.bsLive <= 32
}

pub open spec fn group_ok(s: DState, l: Loc) -> bool {
    &&& -1 <= l.groupNo < l.nSelectors
    &&& 0 <= l.groupPos <= 50
    &&& l.groupPos > 0 ==> l.groupNo >= 0
    &&& l.groupNo >= 0 ==> {
        &&& l.gSel == val(s.selector[l.groupNo as int])
        &&& l.gMinlen == val(s.minLens[l.gSel as int])
        &&& l.gLimit == l.gSel && l.gBase == l.gSel && l.gPerm == l.gSel
    }
}

/// mtf_list_ok depends on mtfa, mtfbase and nInUse only.
pub proof fn lemma_mtf_list_frame(s0: DState, s1: DState)
    requires
        mtf_list_ok(s0),
        s1.mtfa == s0.mtfa,
        s1.mtfbase == s0.mtfbase,
        s1.nInUse == s0.nInUse,
    ensures
        mtf_list_ok(s1),
{
    assert forall|p: int| 0 <= p < val(s1.nInUse) implies val(#[trigger] s1.mtfa[lpos(s1, p)]) < val(s1.nInUse) by {
        assert(lpos(s1, p) == lpos(s0, p));
        assert(val(s0.mtfa[lpos(s0, p)]) < val(s0.nInUse));
    }
}

/// huff_ok depends on minLens, limit, base and perm only.
pub proof fn lemma_huff_frame(s0: DState, s1: DState, n: int, a: int)
    requires
        forall|t: int| 0 <= t < n ==> #[trigger] huff_ok(s0, t, a),
        s1.minLens == s0.minLens,
        s1.limit == s0.limit,
        s1.base == s0.base,
        s1.perm == s0.perm,
    ensures
        forall|t: int| 0 <= t < n ==> #[trigger] huff_ok(s1, t, a),
{
    assert forall|t: int| 0 <= t < n implies #[trigger] huff_ok(s1, t, a) by {
        assert(huff_ok(s0, t, a));
    }
}

/// GET_BITS and `s->state = lll` keep mtf_core and mtf_ok.
#[verifier::rlimit(30)]
pub proof fn lemma_mtf_frame(pc: i32, s0: DState, s1: DState, l: Loc, h: Heap)
    requires
        s1 == (DState { state: s1.state, bsBuff: s1.bsBuff, bsLive: s1.bsLive, ..s0 }),
        0 <= s1.bsLive <= 32,
    ensures
        mtf_core(s0, l, h) ==> mtf_core(s1, l, h),
        group_ok(s0, l) ==> group_ok(s1, l),
        mtf_ok(pc, s0, l, h) ==> mtf_ok(pc, s1, l, h),
{
    assert(dat(s1, h) == dat(s0, h));
    if mtf_list_ok(s0) {
        lemma_mtf_list_frame(s0, s1);
    }
    if forall|t: int| 0 <= t < l.nGroups ==> #[trigger] huff_ok(s0, t, l.alphaSize as int) {
        lemma_huff_frame(s0, s1, l.nGroups as int, l.alphaSize as int);
    }
}

/// decompress.c:74-89: the head of GET_MTF_VAL(label1, label2, lval), up to
/// its GET_BITS(label1, zvec, zn).
pub fn gmv_head(lab1: i32, s: &DState, l: &mut Loc, Tracked(h): Tracked<&Heap>) -> (r: Step)
    requires
        is_lab1(lab1),
        mtf_core(*s, *old(l), *h),
        group_ok(*s, *old(l)),
        lab1 == BZ_X_MTF_3 ==> 2 <= old(l).N <= 0x40_0000 && old(l).N - 2 <= old(l).es <= 2 * old(l).N - 3,
    ensures
        match r {
            Step::Next(n) => n == lab1 && inv_at(n, *s, *final(l), *h),
            Step::Ret(v) => v != BZ_OK && v != BZ_STREAM_END,
            Step::Exit(_) => false,
        },
        final(l).nblock == old(l).nblock,
{
    // if (groupPos == 0) {
    //    groupNo++;
    //    if (groupNo >= nSelectors)
    //       RETURN(BZ_DATA_ERROR);
    //    groupPos = BZ_G_SIZE;
    //    gSel = s->selector[groupNo];
    //    gMinlen = s->minLens[gSel];
    //    gLimit = &(s->limit[gSel][0]);
    //    gPerm = &(s->perm[gSel][0]);
    //    gBase = &(s->base[gSel][0]);
    // }
    // groupPos--;
    // zn = gMinlen;
    if l.groupPos == 0 {
        l.groupNo = l.groupNo + 1;
        if l.groupNo >= l.nSelectors {
            return Step::Ret(BZ_DATA_ERROR);
        }
        l.groupPos = BZ_G_SIZE;
        l.gSel = ga(&s.selector, l.groupNo as usize) as i32;
        assert(huff_ok(*s, l.gSel as int, l.alphaSize as int));
        l.gMinlen = ga(&s.minLens, l.gSel as usize);
        l.gLimit = l.gSel;
        l.gPerm = l.gSel;
        l.gBase = l.gSel;
    }
    l.groupPos = l.groupPos - 1;
    l.zn = l.gMinlen;
    Step::Next(lab1)
}

/// decompress.c:90-101: the loop of GET_MTF_VAL after a GET_BITS or GET_BIT,
/// and its end. None: lval (here l.nextSym) is set.
pub fn gmv_tail(lab2: i32, s: &DState, l: &mut Loc, Tracked(h): Tracked<&Heap>) -> (r: Option<Step>)
    requires
        lab2 == BZ_X_MTF_2 || lab2 == BZ_X_MTF_4 || lab2 == BZ_X_MTF_6,
        mtf_core(*s, *old(l), *h),
        group_ok(*s, *old(l)),
        0 <= old(l).groupNo,
        old(l).groupPos < 50,
        old(l).gMinlen <= old(l).zn <= 21,
        0 <= old(l).zvec < p2(old(l).zn as int),
        lab2 == BZ_X_MTF_4 ==> 2 <= old(l).N <= 0x40_0000 && old(l).N - 2 <= old(l).es <= 2 * old(l).N - 3,
    ensures
        final(l).nblock == old(l).nblock,
        final(l).groupNo == old(l).groupNo && final(l).groupPos == old(l).groupPos,
        final(l).gSel == old(l).gSel && final(l).gMinlen == old(l).gMinlen,
        final(l).gLimit == old(l).gLimit && final(l).gBase == old(l).gBase && final(l).gPerm == old(l).gPerm,
        final(l).es == old(l).es && final(l).N == old(l).N,
        final(l).EOB == old(l).EOB && final(l).nblockMAX == old(l).nblockMAX,
        final(l).alphaSize == old(l).alphaSize && final(l).nGroups == old(l).nGroups,
        final(l).nSelectors == old(l).nSelectors,
        match r {
            Some(Step::Next(n)) => n == lab2 && inv_at(n, *s, *final(l), *h),
            Some(Step::Ret(v)) => v != BZ_OK && v != BZ_STREAM_END,
            Some(Step::Exit(_)) => false,
            None => 0 <= final(l).nextSym < final(l).alphaSize,
        },
{
    let gs_ = l.gSel as usize;
    assert(huff_ok(*s, gs_ as int, l.alphaSize as int));
    // while (1) {
    //    if (zn > 20 /* the longest code */)
    //       RETURN(BZ_DATA_ERROR);
    //    if (zvec <= gLimit[zn]) break;
    //    zn++;
    //    GET_BIT(label2, zj);
    //    zvec = (zvec << 1) | zj;
    // };
    if l.zn > 20 {
        return Some(Step::Ret(BZ_DATA_ERROR));
    }
    if l.zvec <= ga(&s.limit[l.gLimit as usize], l.zn as usize) {
        // if (zvec - gBase[zn] < 0
        //     || zvec - gBase[zn] >= BZ_MAX_ALPHA_SIZE)
        //    RETURN(BZ_DATA_ERROR);
        // lval = gPerm[zvec - gBase[zn]];
        proof {
            lemma_p2_bound(l.zn as int, 21);
            reveal_with_fuel(p2, 22);
        }
        let b = ga(&s.base[l.gBase as usize], l.zn as usize);
        if l.zvec - b < 0 || l.zvec - b >= BZ_MAX_ALPHA_SIZE {
            return Some(Step::Ret(BZ_DATA_ERROR));
        }
        l.nextSym = ga(&s.perm[l.gPerm as usize], (l.zvec - b) as usize);
        return None;
    }
    l.zn = l.zn + 1;
    proof {
        lemma_p2_step(l.zn - 1);
    }
    Some(Step::Next(lab2))
}

/// Arms BZ_X_MTF_1 to BZ_X_MTF_6: decompress.c:379-492 (the GET_BITS of
/// GET_MTF_VAL at its three uses, and the code that follows each).
#[verifier::rlimit(80)]
pub fn arm_mtf(
    pc: i32,
    s: &mut DState,
    strm: &mut BzStream,
    l: &mut Loc,
    Tracked(h): Tracked<&mut Heap>,
    Tracked(inp): Tracked<&Arr<u8>>,
) -> (r: Step)
    requires
        BZ_X_MTF_1 <= pc <= BZ_X_MTF_6,
        inv_at(pc, *old(s), *old(l), *old(h)),
        in_ok(*old(strm), *inp),
    ensures
        step_post(*old(s), *old(strm), *final(s), *final(strm), *final(l), *final(h), *inp, r),
{
    proof {
        assert(mtf_ok(pc, *s, *l, *h));
        assert(ini(s.selector[l.groupNo as int]) && val(s.selector[l.groupNo as int]) < l.nGroups);
        assert(huff_ok(*s, l.gSel as int, l.alphaSize as int));
    }
    let ghost s0 = *s;
    s.state = pc;
    proof {
        lemma_mtf_frame(pc, s0, *s, *l, *h);
    }
    let ghost s1 = *s;
    let lab2 = if pc <= BZ_X_MTF_2 {
        BZ_X_MTF_2
    } else if pc <= BZ_X_MTF_4 {
        BZ_X_MTF_4
    } else {
        BZ_X_MTF_6
    };
    if is_lab1_exec(pc) {
        // GET_BITS(label1, zvec, zn);
        proof {
            lemma_p2_bound(l.zn as int, 20);
        }
        match get_bits(s, strm, l.zn, Tracked(inp)) {
            Some(v) => l.zvec = v as i32,
            None => {
                proof {
                    lemma_mtf_frame(pc, s1, *s, *l, *h);
                }
                return Step::Ret(BZ_OK);
            },
        }
    } else {
        // GET_BIT(label2, zj);
        // zvec = (zvec << 1) | zj;
        match get_bits(s, strm, 1, Tracked(inp)) {
            Some(v) => l.zj = v as i32,
            None => {
                proof {
                    lemma_mtf_frame(pc, s1, *s, *l, *h);
                }
                return Step::Ret(BZ_OK);
            },
        }
        proof {
            lemma_p2_bound(l.zn - 1, 20);
            lemma_p2_step(l.zn - 1);
        }
        // `zvec << 1` is an int shift: no UB as zvec < 2^20
        assert(0 <= l.zvec < 0x10_0000);
        let z = l.zvec;
        let zj = l.zj;
        let z2 = (z << 1u32) | zj;
        assert(z2 == 2 * z + zj) by (bit_vector)
            requires
                0 <= z < 0x10_0000,
                0 <= zj < 2,
                z2 == (z << 1u32) | zj,
        ;
        l.zvec = z2;
    }
    proof {
        lemma_mtf_frame(pc, s1, *s, *l, *h);
        lemma_mtf_frame(pc, s1, *s, *old(l), *h);
    }
    match gmv_tail(lab2, s, l, Tracked(&*h)) {
        Some(st) => return st,
        None => {},
    }
    // GET_MTF_VAL is done: the C after it.
    if pc <= BZ_X_MTF_2 {
        // decompress.c:379 done; the loop 381-492 starts.
        mtf_loop_top(s, l, Tracked(h))
    } else if pc <= BZ_X_MTF_4 {
        // decompress.c:400 done:
        //    }
        //       while (nextSym == BZ_RUNA || nextSym == BZ_RUNB);
        if l.nextSym == BZ_RUNA || l.nextSym == BZ_RUNB {
            return run_body(s, l, Tracked(&*h));
        }
        run_end(s, l, Tracked(h))
    } else {
        // decompress.c:489-490 done:
        //    continue;
        mtf_loop_top(s, l, Tracked(h))
    }
}

pub fn is_lab1_exec(pc: i32) -> (r: bool)
    ensures
        r == is_lab1(pc),
{
    pc == BZ_X_MTF_1 || pc == BZ_X_MTF_3 || pc == BZ_X_MTF_5
}

/// The head of the loop of decompress.c:381-385.
pub fn mtf_loop_top(s: &mut DState, l: &mut Loc, Tracked(h): Tracked<&mut Heap>) -> (r: Step)
    requires
        mtf_core(*old(s), *old(l), *old(h)),
        group_ok(*old(s), *old(l)),
        0 <= old(l).nextSym < old(l).alphaSize,
        old(s).state != BZ_X_OUTPUT,
    ensures
        final(s).strm == old(s).strm,
        final(s).smallDecompress == old(s).smallDecompress,
        final(s).bsLive == old(s).bsLive,
        heap_own(*final(s), *final(h)),
        match r {
            Step::Next(n) => inv_at(n, *final(s), *final(l), *final(h)),
            Step::Ret(v) => (v == BZ_OK ==> ret_ok(*final(s), *final(l), *final(h)))
                && v != BZ_STREAM_END
                && (v != BZ_OK ==> final(s).state != BZ_X_OUTPUT),
            Step::Exit(_) => false,
        },
{
    // while (True) {
    //    if (nextSym == EOB) break;
    if l.nextSym == l.EOB {
        return end_block(s, l, Tracked(h));
    }
    //    if (nextSym == BZ_RUNA || nextSym == BZ_RUNB) {
    //       es = -1;
    //       N = 1;
    //       do {
    if l.nextSym == BZ_RUNA || l.nextSym == BZ_RUNB {
        l.es = -1;
        l.N = 1;
        return run_body(s, l, Tracked(&*h));
    }
    //    } else {
    mtf_symbol(s, l, Tracked(h))
}

/// The body of the do-while of decompress.c:389-400.
pub fn run_body(s: &DState, l: &mut Loc, Tracked(h): Tracked<&Heap>) -> (r: Step)
    requires
        mtf_core(*s, *old(l), *h),
        group_ok(*s, *old(l)),
        old(l).nextSym == BZ_RUNA || old(l).nextSym == BZ_RUNB,
        1 <= old(l).N <= 0x40_0000,
        old(l).N == 1 ==> old(l).es == -1,
        old(l).N >= 2 ==> old(l).N - 2 <= old(l).es <= 2 * old(l).N - 3,
    ensures
        match r {
            Step::Next(n) => inv_at(n, *s, *final(l), *h),
            Step::Ret(v) => v != BZ_OK && v != BZ_STREAM_END,
            Step::Exit(_) => false,
        },
{
    // /* Check that N doesn't get too big, so that es doesn't
    //    go negative. ... */
    // if (N >= 2*1024*1024) RETURN(BZ_DATA_ERROR);
    // if (nextSym == BZ_RUNA) es = es + (0+1) * N; else
    // if (nextSym == BZ_RUNB) es = es + (1+1) * N;
    // N = N * 2;
    // GET_MTF_VAL(BZ_X_MTF_3, BZ_X_MTF_4, nextSym);
    if l.N >= 2 * 1024 * 1024 {
        return Step::Ret(BZ_DATA_ERROR);
    }
    assert(-1 <= l.es <= 2 * l.N && l.N < 0x20_0000);
    assert((0 + 1) * l.N == l.N && (1 + 1) * l.N == 2 * l.N) by (nonlinear_arith);
    if l.nextSym == BZ_RUNA {
        l.es = l.es + (0 + 1) * l.N;
    } else if l.nextSym == BZ_RUNB {
        l.es = l.es + (1 + 1) * l.N;
    }
    l.N = l.N * 2;
    gmv_head(BZ_X_MTF_3, s, l, Tracked(h))
}

/// decompress.c:404-423: after the do-while of a run.
#[verifier::rlimit(30)]
pub fn run_end(s: &mut DState, l: &mut Loc, Tracked(h): Tracked<&mut Heap>) -> (r: Step)
    requires
        mtf_core(*old(s), *old(l), *old(h)),
        group_ok(*old(s), *old(l)),
        0 <= old(l).nextSym < old(l).alphaSize,
        2 <= old(l).N <= 0x40_0000,
        old(l).N - 2 <= old(l).es <= 2 * old(l).N - 3,
        old(s).state != BZ_X_OUTPUT,
    ensures
        final(s).strm == old(s).strm,
        final(s).smallDecompress == old(s).smallDecompress,
        final(s).bsLive == old(s).bsLive,
        heap_own(*final(s), *final(h)),
        match r {
            Step::Next(n) => inv_at(n, *final(s), *final(l), *final(h)),
            Step::Ret(v) => (v == BZ_OK ==> ret_ok(*final(s), *final(l), *final(h)))
                && v != BZ_STREAM_END
                && (v != BZ_OK ==> final(s).state != BZ_X_OUTPUT),
            Step::Exit(_) => false,
        },
{
    let uc: u8;
    // es++;
    // uc = s->seqToUnseq[ s->mtfa[s->mtfbase[0]] ];
    // s->unzftab[uc] += es;
    l.es = l.es + 1;
    assert(lpos(*s, 0) == val(s.mtfbase[0]));
    let m0 = ga(&s.mtfa, ga(&s.mtfbase, 0) as usize);
    uc = ga(&s.seqToUnseq, m0 as usize);
    let ghost nb0 = l.nblock;
    proof {
        lemma_cnt_eq_bound(dat(*s, *h), l.nblock as int, uc as int);
    }
    let ghost s0 = *s;
    s.unzftab[uc as usize] = mk(ga(&s.unzftab, uc as usize) + l.es);
    proof {
        lemma_mtf_list_frame(s0, *s);
        lemma_huff_frame(s0, *s, l.nGroups as int, l.alphaSize as int);
        assert(dat(*s, *h) == dat(s0, *h));
    }
    let ghost l0 = *l;
    // if (s->smallDecompress)
    //    while (es > 0) {
    //       if (nblock >= nblockMAX) RETURN(BZ_DATA_ERROR);
    //       s->ll16[nblock] = (UInt16)uc;
    //       nblock++;
    //       es--;
    //    }
    // else
    //    while (es > 0) {
    //       if (nblock >= nblockMAX) RETURN(BZ_DATA_ERROR);
    //       s->tt[nblock] = (UInt32)uc;
    //       nblock++;
    //       es--;
    //    };
    if s.smallDecompress != 0 {
        while l.es > 0
            invariant
                sel_ok(*s, *l, *h),
                alloc_ok(*s, *h),
                s.smallDecompress != 0,
                s.state != BZ_X_OUTPUT,
                *l == (Loc { nblock: l.nblock, es: l.es, ..l0 }),
                0 <= l.es,
                l.nblockMAX == 100000 * val(s.blockSize100k),
                0 <= l.nblock <= l.nblockMAX,
                forall|k: int| 0 <= k < l.nblock ==> (#[trigger] h.ll16.m[k]).is_init() && h.ll16.m[k].value() < 256,
                forall|u: int|
                    0 <= u < 256 ==> ini(#[trigger] s.unzftab[u]) && val(s.unzftab[u]) == cnt_eq(dat(*s, *h), l.nblock as int, u)
                        + if u == uc { l.es as int } else { 0 },
            decreases l.es,
        {
            if l.nblock >= l.nblockMAX {
                return Step::Ret(BZ_DATA_ERROR);
            }
            let ghost d0 = dat(*s, *h);
            wr(s.ll16, l.nblock as usize, uc as u16, Tracked(&mut h.ll16));
            proof {
                lemma_cnt_eq_ext(d0, dat(*s, *h), l.nblock as int);
            }
            l.nblock = l.nblock + 1;
            l.es = l.es - 1;
        }
    } else {
        while l.es > 0
            invariant
                sel_ok(*s, *l, *h),
                alloc_ok(*s, *h),
                s.smallDecompress == 0,
                s.state != BZ_X_OUTPUT,
                *l == (Loc { nblock: l.nblock, es: l.es, ..l0 }),
                0 <= l.es,
                l.nblockMAX == 100000 * val(s.blockSize100k),
                0 <= l.nblock <= l.nblockMAX,
                forall|k: int| 0 <= k < l.nblock ==> (#[trigger] h.tt.m[k]).is_init() && h.tt.m[k].value() < 256,
                forall|u: int|
                    0 <= u < 256 ==> ini(#[trigger] s.unzftab[u]) && val(s.unzftab[u]) == cnt_eq(dat(*s, *h), l.nblock as int, u)
                        + if u == uc { l.es as int } else { 0 },
            decreases l.es,
        {
            if l.nblock >= l.nblockMAX {
                return Step::Ret(BZ_DATA_ERROR);
            }
            let ghost d0 = dat(*s, *h);
            wr(s.tt, l.nblock as usize, uc as u32, Tracked(&mut h.tt));
            proof {
                lemma_cnt_eq_ext(d0, dat(*s, *h), l.nblock as int);
            }
            l.nblock = l.nblock + 1;
            l.es = l.es - 1;
        }
    }
    // continue;
    proof {
        assert(data_ok(*s, *h, l.nblock as int));
    }
    mtf_loop_top(s, l, Tracked(h))
}

/// decompress.c:425-490: a symbol other than RUNA, RUNB and EOB.
#[verifier::rlimit(30)]
pub fn mtf_symbol(s: &mut DState, l: &mut Loc, Tracked(h): Tracked<&mut Heap>) -> (r: Step)
    requires
        mtf_core(*old(s), *old(l), *old(h)),
        group_ok(*old(s), *old(l)),
        2 <= old(l).nextSym < old(l).alphaSize,
        old(l).nextSym != old(l).EOB,
    ensures
        final(s).strm == old(s).strm,
        final(s).smallDecompress == old(s).smallDecompress,
        final(s).bsLive == old(s).bsLive,
        final(s).state == old(s).state,
        heap_own(*final(s), *final(h)),
        match r {
            Step::Next(n) => inv_at(n, *final(s), *final(l), *final(h)),
            Step::Ret(v) => v != BZ_OK && v != BZ_STREAM_END,
            Step::Exit(_) => false,
        },
{
    let uc: u8;
    // if (nblock >= nblockMAX) RETURN(BZ_DATA_ERROR);
    if l.nblock >= l.nblockMAX {
        return Step::Ret(BZ_DATA_ERROR);
    }
    // /*-- uc = MTF ( nextSym-1 ) --*/
    // { ... }
    // /*-- end uc = MTF ( nextSym-1 ) --*/
    let ghost s0 = *s;
    uc = mtf_block(s, l.nextSym);
    proof {
        lemma_huff_frame(s0, *s, l.nGroups as int, l.alphaSize as int);
        assert(dat(*s, *h) == dat(s0, *h));
        assert(data_ok(*s, *h, l.nblock as int));
    }
    // s->unzftab[s->seqToUnseq[uc]]++;
    let su = ga(&s.seqToUnseq, uc as usize);
    proof {
        lemma_cnt_eq_bound(dat(*s, *h), l.nblock as int, su as int);
    }
    let ghost s1 = *s;
    s.unzftab[su as usize] = mk(ga(&s.unzftab, su as usize) + 1);
    proof {
        lemma_mtf_list_frame(s1, *s);
        lemma_huff_frame(s1, *s, l.nGroups as int, l.alphaSize as int);
        assert(dat(*s, *h) == dat(s1, *h));
    }
    // if (s->smallDecompress)
    //    s->ll16[nblock] = (UInt16)(s->seqToUnseq[uc]); else
    //    s->tt[nblock]   = (UInt32)(s->seqToUnseq[uc]);
    let ghost d0 = dat(*s, *h);
    if s.smallDecompress != 0 {
        wr(s.ll16, l.nblock as usize, ga(&s.seqToUnseq, uc as usize) as u16, Tracked(&mut h.ll16));
    } else {
        wr(s.tt, l.nblock as usize, ga(&s.seqToUnseq, uc as usize) as u32, Tracked(&mut h.tt));
    }
    proof {
        lemma_cnt_eq_ext(d0, dat(*s, *h), l.nblock as int);
        assert(dat(*s, *h)(l.nblock as int) == su);
        assert forall|u: int| 0 <= u < 256 implies ini(#[trigger] s.unzftab[u]) && val(s.unzftab[u]) == cnt_eq(dat(*s, *h), l.nblock + 1, u) by {
            assert(cnt_eq(dat(*s, *h), l.nblock + 1, u) == cnt_eq(dat(*s, *h), l.nblock as int, u) + if dat(*s, *h)(l.nblock as int) == u { 1int } else { 0 });
        }
    }
    // nblock++;
    l.nblock = l.nblock + 1;
    // GET_MTF_VAL(BZ_X_MTF_5, BZ_X_MTF_6, nextSym);
    gmv_head(BZ_X_MTF_5, s, l, Tracked(&*h))
}

// ------------------------------------------------------- uc = MTF(nextSym-1)
/// Value at position m of sublist k.
pub open spec fn lv2(s: DState, k: int, m: int) -> int {
    val(s.mtfa[val(s.mtfbase[k]) + m]) as int
}

/// The list after moving position nn (value uc) to the front.
pub open spec fn tgt(s0: DState, nn: int, uc: int, k: int, m: int) -> int {
    if k == 0 && m == 0 {
        uc
    } else if 16 * k + m <= nn {
        if m == 0 {
            lv2(s0, k - 1, 15)
        } else {
            lv2(s0, k, m - 1)
        }
    } else {
        lv2(s0, k, m)
    }
}

/// The shape of the sublists (mtfbase[0] may be 0 before the rebuild).
pub open spec fn mtf_shape(s: DState) -> bool {
    &&& forall|k: int| 0 <= k < 16 ==> ini(#[trigger] s.mtfbase[k])
    &&& 0 <= val(s.mtfbase[0])
    &&& forall|k: int| 0 <= k < 15 ==> val(#[trigger] s.mtfbase[k]) + 16 <= val(s.mtfbase[k + 1])
    &&& val(s.mtfbase[15]) + 16 <= 4096
}

/// mtfbase[k] after the shift of the general case, before the rebuild.
pub open spec fn tbase(s0: DState, ln: int, k: int) -> int {
    if k < ln {
        val(s0.mtfbase[k]) - 1
    } else {
        val(s0.mtfbase[k]) as int
    }
}

pub open spec fn mtf_res(s0: DState, s: DState, nn: int, uc: int) -> bool {
    &&& mtf_shape(s)
    &&& forall|k: int, m: int|
        0 <= k < 16 && 0 <= m < 16 ==> ini(#[trigger] s.mtfa[val(s.mtfbase[k]) + m]) && lv2(s, k, m) == tgt(
            s0,
            nn,
            uc,
            k,
            m,
        )
}

pub proof fn lemma_chain(s: DState, a: int, b: int)
    requires
        mtf_shape(s),
        0 <= a <= b < 16,
    ensures
        val(s.mtfbase[a]) + 16 * (b - a) <= val(s.mtfbase[b]),
    decreases b - a,
{
    if a < b {
        lemma_chain(s, a, b - 1);
        assert(val(s.mtfbase[b - 1]) + 16 <= val(s.mtfbase[b]));
    }
}

pub proof fn lemma_chain_top(s: DState, b: int)
    requires
        mtf_shape(s),
        0 <= b < 16,
    ensures
        val(s.mtfbase[b]) <= 3840 + 16 * b,
{
    lemma_chain(s, b, 15);
}

pub proof fn lemma_chain_all(s: DState)
    requires
        mtf_shape(s),
    ensures
        forall|a: int, b: int|
            0 <= a <= b < 16 ==> val(#[trigger] s.mtfbase[a]) + 16 * (b - a) <= val(#[trigger] s.mtfbase[b]),
        forall|b: int| 0 <= b < 16 ==> val(#[trigger] s.mtfbase[b]) <= 3840 + 16 * b,
{
    assert forall|a: int, b: int| 0 <= a <= b < 16 implies val(#[trigger] s.mtfbase[a]) + 16 * (b - a) <= val(
        #[trigger] s.mtfbase[b],
    ) by {
        lemma_chain(s, a, b);
    }
    assert forall|b: int| 0 <= b < 16 implies val(#[trigger] s.mtfbase[b]) <= 3840 + 16 * b by {
        lemma_chain_top(s, b);
    }
}

pub proof fn lemma_list_shape(s: DState)
    requires
        mtf_list_ok(s),
    ensures
        mtf_shape(s),
{
}

/// The moved list is an MTF list again, and uc < nInUse.
pub proof fn lemma_mtf_res(s0: DState, s: DState, nn: int, uc: int)
    requires
        mtf_list_ok(s0),
        mtf_res(s0, s, nn, uc),
        1 <= val(s.mtfbase[0]),
        s.nInUse == s0.nInUse,
        1 <= nn < val(s0.nInUse) <= 256,
        uc == lv2(s0, nn / 16, nn % 16),
    ensures
        mtf_list_ok(s),
        uc < val(s0.nInUse),
{
    let ni = val(s0.nInUse) as int;
    assert(lpos(s0, nn) == val(s0.mtfbase[nn / 16]) + nn % 16);
    assert(val(s0.mtfa[lpos(s0, nn)]) < ni);
    assert forall|p: int| 0 <= p < val(s.nInUse) implies val(#[trigger] s.mtfa[lpos(s, p)]) < val(s.nInUse) by {
        let k = p / 16;
        let m = p % 16;
        assert(0 <= k < 16 && 0 <= m < 16 && p == 16 * k + m);
        assert(lpos(s, p) == val(s.mtfbase[k]) + m);
        assert(ini(s.mtfa[val(s.mtfbase[k]) + m]) && lv2(s, k, m) == tgt(s0, nn, uc, k, m));
        if k == 0 && m == 0 {
        } else if 16 * k + m <= nn {
            if m == 0 {
                assert((p - 1) / 16 == k - 1 && (p - 1) % 16 == 15);
                assert(lpos(s0, p - 1) == val(s0.mtfbase[k - 1]) + 15);
                assert(val(s0.mtfa[lpos(s0, p - 1)]) < ni);
            } else {
                assert((p - 1) / 16 == k && (p - 1) % 16 == m - 1);
                assert(lpos(s0, p - 1) == val(s0.mtfbase[k]) + m - 1);
                assert(val(s0.mtfa[lpos(s0, p - 1)]) < ni);
            }
        } else {
            assert(lpos(s0, p) == val(s0.mtfbase[k]) + m);
            assert(val(s0.mtfa[lpos(s0, p)]) < ni);
        }
    }
}

/// decompress.c:429-481: the block `uc = MTF ( nextSym-1 )`. The fast case,
/// the general case and the rebuild of the general case are in mtf_fast,
/// mtf_general and mtf_rebuild.
#[verifier::rlimit(30)]
pub fn mtf_block(s: &mut DState, nextSym: i32) -> (uc: u8)
    requires
        mtf_list_ok(*old(s)),
        ini(old(s).nInUse),
        1 <= val(old(s).nInUse) <= 256,
        2 <= nextSym <= val(old(s).nInUse),
    ensures
        *final(s) == (DState { mtfa: final(s).mtfa, mtfbase: final(s).mtfbase, ..*old(s) }),
        mtf_list_ok(*final(s)),
        uc < val(old(s).nInUse),
{
    let mut uc: u8;
    // Int32 ii, jj, kk, pp, lno, off;
    // UInt32 nn;
    let mut nn: u32;
    // nn = (UInt32)(nextSym - 1);
    nn = (nextSym - 1) as u32;
    let ghost s0 = *s;
    // if (nn < MTFL_SIZE) {
    if nn < MTFL_SIZE as u32 {
        uc = mtf_fast(s, nn);
    } else {
        uc = mtf_general(s, nn);
    }
    proof {
        lemma_mtf_res(s0, *s, nn as int, uc as int);
    }
    uc
}

/// decompress.c:431-447: nn < MTFL_SIZE.
#[verifier::rlimit(30)]
pub fn mtf_fast(s: &mut DState, nn0: u32) -> (uc: u8)
    requires
        mtf_list_ok(*old(s)),
        1 <= nn0 < 16,
    ensures
        *final(s) == (DState { mtfa: final(s).mtfa, ..*old(s) }),
        mtf_res(*old(s), *final(s), nn0 as int, uc as int),
        1 <= val(final(s).mtfbase[0]),
        uc == lv2(*old(s), nn0 as int / 16, nn0 as int % 16),
{
    let ghost s0 = *s;
    let ghost n0 = nn0 as int;
    let mut nn: u32 = nn0;
    let mut uc: u8;
    let mut pp: i32;
    proof {
        lemma_list_shape(s0);
    }
    // /* avoid general-case expense */
    // pp = s->mtfbase[0];
    // uc = s->mtfa[pp+nn];   (Int32 + UInt32 is unsigned)
    pp = ga(&s.mtfbase, 0);
    let ghost b = pp as int;
    proof {
        assert forall|x: int| b <= x < b + 16 implies ini(#[trigger] s0.mtfa[x]) by {
            assert(ini(s0.mtfa[val(s0.mtfbase[0]) + (x - b)]));
        }
    }
    uc = ga(&s.mtfa, (pp as u32 + nn) as usize);
    // while (nn > 3) {
    //    Int32 z = pp+nn;
    //    s->mtfa[(z)  ] = s->mtfa[(z)-1];
    //    s->mtfa[(z)-1] = s->mtfa[(z)-2];
    //    s->mtfa[(z)-2] = s->mtfa[(z)-3];
    //    s->mtfa[(z)-3] = s->mtfa[(z)-4];
    //    nn -= 4;
    // }
    while nn > 3
        invariant
            *s == (DState { mtfa: s.mtfa, ..s0 }),
            pp == b,
            1 <= b <= 4080,
            0 <= nn <= n0 < 16,
            forall|x: int| b <= x < b + 16 ==> ini(#[trigger] s0.mtfa[x]),
            forall|x: int| 0 <= x < 4096 && (x <= b + nn || x > b + n0) ==> #[trigger] s.mtfa[x] == s0.mtfa[x],
            forall|x: int| b + nn < x <= b + n0 ==> ini(#[trigger] s.mtfa[x]) && val(s.mtfa[x]) == val(s0.mtfa[x - 1]),
        decreases nn,
    {
        let z: i32 = (pp as u32 + nn) as i32;
        s.mtfa[z as usize] = mk(ga(&s.mtfa, (z - 1) as usize));
        s.mtfa[(z - 1) as usize] = mk(ga(&s.mtfa, (z - 2) as usize));
        s.mtfa[(z - 2) as usize] = mk(ga(&s.mtfa, (z - 3) as usize));
        s.mtfa[(z - 3) as usize] = mk(ga(&s.mtfa, (z - 4) as usize));
        nn = nn - 4;
    }
    // while (nn > 0) {
    //    s->mtfa[(pp+nn)] = s->mtfa[(pp+nn)-1]; nn--;
    // };
    while nn > 0
        invariant
            *s == (DState { mtfa: s.mtfa, ..s0 }),
            pp == b,
            1 <= b <= 4080,
            0 <= nn <= n0 < 16,
            forall|x: int| b <= x < b + 16 ==> ini(#[trigger] s0.mtfa[x]),
            forall|x: int| 0 <= x < 4096 && (x <= b + nn || x > b + n0) ==> #[trigger] s.mtfa[x] == s0.mtfa[x],
            forall|x: int| b + nn < x <= b + n0 ==> ini(#[trigger] s.mtfa[x]) && val(s.mtfa[x]) == val(s0.mtfa[x - 1]),
        decreases nn,
    {
        s.mtfa[(pp as u32 + nn) as usize] = mk(ga(&s.mtfa, ((pp as u32 + nn) - 1) as usize));
        nn = nn - 1;
    }
    // s->mtfa[pp] = uc;
    s.mtfa[pp as usize] = mk(uc);
    proof {
        lemma_chain_all(s0);
        assert(n0 / 16 == 0 && n0 % 16 == n0);
        assert forall|k: int, m: int| 0 <= k < 16 && 0 <= m < 16 implies ini(
            #[trigger] s.mtfa[val(s.mtfbase[k]) + m],
        ) && lv2(*s, k, m) == tgt(s0, n0, uc as int, k, m) by {
            assert(s.mtfbase[k] == s0.mtfbase[k]);
            assert(ini(s0.mtfa[val(s0.mtfbase[k]) + m]));
            if k > 0 {
                assert(val(s0.mtfbase[0]) + 16 * k <= val(s0.mtfbase[k]));
            }
        }
    }
    uc
}

/// decompress.c:448-480: the general case.
#[verifier::rlimit(40)]
pub fn mtf_general(s: &mut DState, nn: u32) -> (uc: u8)
    requires
        mtf_list_ok(*old(s)),
        16 <= nn < 256,
    ensures
        *final(s) == (DState { mtfa: final(s).mtfa, mtfbase: final(s).mtfbase, ..*old(s) }),
        mtf_res(*old(s), *final(s), nn as int, uc as int),
        1 <= val(final(s).mtfbase[0]),
        uc == lv2(*old(s), nn as int / 16, nn as int % 16),
{
    let ghost s0 = *s;
    let ghost n0 = nn as int;
    let mut uc: u8;
    let mut pp: i32;
    let mut lno: i32;
    let mut off: i32;
    proof {
        lemma_list_shape(s0);
        lemma_chain_top(s0, 15);
    }
    // /* general case */
    // lno = nn / MTFL_SIZE;
    // off = nn % MTFL_SIZE;
    // pp = s->mtfbase[lno] + off;
    // uc = s->mtfa[pp];
    lno = (nn / MTFL_SIZE as u32) as i32;
    off = (nn % MTFL_SIZE as u32) as i32;
    let ghost ln = lno as int;
    let ghost of = off as int;
    assert(n0 == 16 * ln + of && 1 <= ln < 16 && 0 <= of < 16);
    pp = ga(&s.mtfbase, lno as usize) + off;
    let ghost b = val(s0.mtfbase[ln]) as int;
    proof {
        assert forall|x: int| b <= x < b + 16 implies ini(#[trigger] s0.mtfa[x]) by {
            assert(ini(s0.mtfa[val(s0.mtfbase[ln]) + (x - b)]));
        }
    }
    uc = ga(&s.mtfa, pp as usize);
    // while (pp > s->mtfbase[lno]) {
    //    s->mtfa[pp] = s->mtfa[pp-1]; pp--;
    // };
    while pp > ga(&s.mtfbase, lno as usize)
        invariant
            *s == (DState { mtfa: s.mtfa, ..s0 }),
            lno == ln,
            1 <= ln < 16,
            b == val(s0.mtfbase[ln]),
            ini(s0.mtfbase[ln]),
            16 <= b <= 4080,
            b <= pp <= b + of,
            0 <= of < 16,
            forall|x: int| b <= x < b + 16 ==> ini(#[trigger] s0.mtfa[x]),
            forall|x: int| 0 <= x < 4096 && (x <= pp || x > b + of) ==> #[trigger] s.mtfa[x] == s0.mtfa[x],
            forall|x: int| pp < x <= b + of ==> ini(#[trigger] s.mtfa[x]) && val(s.mtfa[x]) == val(s0.mtfa[x - 1]),
        decreases pp,
    {
        s.mtfa[pp as usize] = mk(ga(&s.mtfa, (pp - 1) as usize));
        pp = pp - 1;
    }
    // s->mtfbase[lno]++;
    s.mtfbase[lno as usize] = mk(ga(&s.mtfbase, lno as usize) + 1);
    // while (lno > 0) {
    //    s->mtfbase[lno]--;
    //    s->mtfa[s->mtfbase[lno]]
    //       = s->mtfa[s->mtfbase[lno-1] + MTFL_SIZE - 1];
    //    lno--;
    // }
    let ghost ucv = uc as int;
    proof {
        assert forall|k: int, m: int| ln < k < 16 && 0 <= m < 16 implies ini(
            #[trigger] s.mtfa[tbase(s0, ln, k) + m],
        ) && val(s.mtfa[tbase(s0, ln, k) + m]) == tgt(s0, n0, ucv, k, m) by {
            assert(ini(s0.mtfa[val(s0.mtfbase[k]) + m]));
            lemma_chain(s0, ln, k);
        }
        assert forall|m: int| 0 <= m < 15 implies ini(#[trigger] s.mtfa[tbase(s0, ln, ln) + 1 + m]) && val(
            s.mtfa[tbase(s0, ln, ln) + 1 + m],
        ) == tgt(s0, n0, ucv, ln, m + 1) by {}
        assert forall|k: int, m: int| 0 <= k < ln && 0 <= m < 16 implies ini(
            #[trigger] s.mtfa[val(s0.mtfbase[k]) + m],
        ) && val(s.mtfa[val(s0.mtfbase[k]) + m]) == lv2(s0, k, m) by {
            assert(ini(s0.mtfa[val(s0.mtfbase[k]) + m]));
            lemma_chain(s0, k, ln);
        }
    }
    mtf_general_tail(s, lno, uc, Ghost(s0), Ghost(n0), Ghost(ln), Ghost(of));
    uc
}

/// decompress.c:455-480 for mtf_general: the shift of the sublists before
/// lno, the new front, and the rebuild.
pub fn mtf_general_tail(
    s: &mut DState,
    lno0: i32,
    uc: u8,
    Ghost(s0): Ghost<DState>,
    Ghost(n0): Ghost<int>,
    Ghost(ln): Ghost<int>,
    Ghost(of): Ghost<int>,
)
    requires
        lno0 == ln,
            *old(s) == (DState { mtfa: old(s).mtfa, mtfbase: old(s).mtfbase, ..s0 }),
            1 <= ln < 16,
            n0 == 16 * ln + of,
            0 <= of < 16,
            mtf_shape(s0),
            1 <= val(s0.mtfbase[0]),
            forall|k: int|
                0 <= k < 16 ==> ini(#[trigger] old(s).mtfbase[k]) && val(old(s).mtfbase[k]) == if k < ln {
                    val(s0.mtfbase[k]) as int
                } else if k == ln {
                    tbase(s0, ln, k) + 1
                } else {
                    tbase(s0, ln, k)
                },
            forall|k: int, m: int|
                ln < k < 16 && 0 <= m < 16 ==> ini(#[trigger] old(s).mtfa[tbase(s0, ln, k) + m]) && val(old(s).mtfa[tbase(s0, ln, k) + m])
                    == tgt(s0, n0, (uc as int), k, m),
            forall|m: int|
                0 <= m < 15 ==> ini(#[trigger] old(s).mtfa[tbase(s0, ln, ln) + 1 + m]) && val(
                    old(s).mtfa[tbase(s0, ln, ln) + 1 + m],
                ) == tgt(s0, n0, (uc as int), ln, m + 1),
            forall|k: int, m: int|
                0 <= k < ln && 0 <= m < 16 ==> ini(#[trigger] old(s).mtfa[val(s0.mtfbase[k]) + m]) && val(
                    old(s).mtfa[val(s0.mtfbase[k]) + m],
                ) == lv2(s0, k, m),
    ensures
        *final(s) == (DState { mtfa: final(s).mtfa, mtfbase: final(s).mtfbase, ..s0 }),
        mtf_res(s0, *final(s), n0, uc as int),
        1 <= val(final(s).mtfbase[0]),
{
    let mut lno: i32 = lno0;
    let ghost ucv = uc as int;
    while lno > 0
        invariant
            *s == (DState { mtfa: s.mtfa, mtfbase: s.mtfbase, ..s0 }),
            0 <= lno <= ln < 16,
            n0 == 16 * ln + of,
            0 <= of < 16,
            mtf_shape(s0),
            1 <= val(s0.mtfbase[0]),
            forall|k: int|
                0 <= k < 16 ==> ini(#[trigger] s.mtfbase[k]) && val(s.mtfbase[k]) == if k < lno {
                    val(s0.mtfbase[k]) as int
                } else if k == lno {
                    tbase(s0, ln, k) + 1
                } else {
                    tbase(s0, ln, k)
                },
            forall|k: int, m: int|
                lno < k < 16 && 0 <= m < 16 ==> ini(#[trigger] s.mtfa[tbase(s0, ln, k) + m]) && val(s.mtfa[tbase(s0, ln, k) + m])
                    == tgt(s0, n0, ucv, k, m),
            forall|m: int|
                0 <= m < 15 ==> ini(#[trigger] s.mtfa[tbase(s0, ln, lno as int) + 1 + m]) && val(
                    s.mtfa[tbase(s0, ln, lno as int) + 1 + m],
                ) == tgt(s0, n0, ucv, lno as int, m + 1),
            forall|k: int, m: int|
                0 <= k < lno && 0 <= m < 16 ==> ini(#[trigger] s.mtfa[val(s0.mtfbase[k]) + m]) && val(
                    s.mtfa[val(s0.mtfbase[k]) + m],
                ) == lv2(s0, k, m),
        decreases lno,
    {
        let ghost j = lno as int;
        let ghost sa = *s;
        s.mtfbase[lno as usize] = mk(ga(&s.mtfbase, lno as usize) - 1);
        let src = ga(&s.mtfbase, (lno - 1) as usize) + MTFL_SIZE - 1;
        let dst = ga(&s.mtfbase, lno as usize);
        proof {
            assert(src == val(s0.mtfbase[j - 1]) + 15);
            assert(dst == tbase(s0, ln, j));
            assert(val(s0.mtfbase[j - 1]) + 16 <= val(s0.mtfbase[j]));
            assert(ini(s.mtfa[val(s0.mtfbase[j - 1]) + 15]));
        }
        s.mtfa[dst as usize] = mk(ga(&s.mtfa, src as usize));
        lno = lno - 1;
        proof {
            assert(val(s.mtfa[tbase(s0, ln, j)]) == lv2(s0, j - 1, 15));
            assert forall|k: int, m: int| lno < k < 16 && 0 <= m < 16 implies ini(
                #[trigger] s.mtfa[tbase(s0, ln, k) + m],
            ) && val(s.mtfa[tbase(s0, ln, k) + m]) == tgt(s0, n0, ucv, k, m) by {
                if k == j {
                    if m == 0 {
                    } else {
                        assert(sa.mtfa[tbase(s0, ln, j) + 1 + (m - 1)] == s.mtfa[tbase(s0, ln, k) + m]);
                    }
                } else {
                    lemma_chain(s0, j, k);
                    assert(tbase(s0, ln, j) + 16 <= tbase(s0, ln, k));
                }
            }
            assert forall|m: int| 0 <= m < 15 implies ini(#[trigger] s.mtfa[tbase(s0, ln, lno as int) + 1 + m]) && val(
                s.mtfa[tbase(s0, ln, lno as int) + 1 + m],
            ) == tgt(s0, n0, ucv, lno as int, m + 1) by {
                assert(tbase(s0, ln, j - 1) + 1 + m == val(s0.mtfbase[j - 1]) + m);
                assert(sa.mtfa[val(s0.mtfbase[j - 1]) + m] == s.mtfa[val(s0.mtfbase[j - 1]) + m]);
            }
            assert forall|k: int, m: int| 0 <= k < lno && 0 <= m < 16 implies ini(
                #[trigger] s.mtfa[val(s0.mtfbase[k]) + m],
            ) && val(s.mtfa[val(s0.mtfbase[k]) + m]) == lv2(s0, k, m) by {
                lemma_chain(s0, k, j - 1);
                assert(sa.mtfa[val(s0.mtfbase[k]) + m] == s.mtfa[val(s0.mtfbase[k]) + m]);
            }
        }
    }
    // s->mtfbase[0]--;
    // s->mtfa[s->mtfbase[0]] = uc;
    s.mtfbase[0] = mk(ga(&s.mtfbase, 0) - 1);
    let b0 = ga(&s.mtfbase, 0);
    let ghost sb = *s;
    s.mtfa[b0 as usize] = mk(uc);
    proof {
        assert forall|k: int| 0 <= k < 16 implies val(#[trigger] s.mtfbase[k]) == tbase(s0, ln, k) by {}
        assert forall|k: int, m: int| 0 <= k < 16 && 0 <= m < 16 implies ini(
            #[trigger] s.mtfa[val(s.mtfbase[k]) + m],
        ) && lv2(*s, k, m) == tgt(s0, n0, ucv, k, m) by {
            assert(val(s.mtfbase[k]) == tbase(s0, ln, k));
            if k == 0 {
                if m > 0 {
                    assert(sb.mtfa[tbase(s0, ln, 0) + 1 + (m - 1)] == s.mtfa[tbase(s0, ln, 0) + m]);
                }
            } else {
                lemma_chain(s0, 0, k);
                assert(tbase(s0, ln, 0) + 16 <= tbase(s0, ln, k));
                assert(sb.mtfa[tbase(s0, ln, k) + m] == s.mtfa[tbase(s0, ln, k) + m]);
            }
        }
        assert forall|k: int| 0 <= k < 15 implies val(#[trigger] s.mtfbase[k]) + 16 <= val(s.mtfbase[k + 1]) by {
            assert(val(s0.mtfbase[k]) + 16 <= val(s0.mtfbase[k + 1]));
        }
        assert(mtf_res(s0, *s, n0, ucv));
    }
    // if (s->mtfbase[0] == 0) {
    if ga(&s.mtfbase, 0) == 0 {
        mtf_rebuild(s, Ghost(s0), Ghost(n0), Ghost(ucv));
    }
}

/// decompress.c:470-479: the rebuild of the general case.
pub fn mtf_rebuild(s: &mut DState, Ghost(s0): Ghost<DState>, Ghost(n0): Ghost<int>, Ghost(ucv): Ghost<int>)
    requires
        mtf_res(s0, *old(s), n0, ucv),
    ensures
        *final(s) == (DState { mtfa: final(s).mtfa, mtfbase: final(s).mtfbase, ..*old(s) }),
        mtf_res(s0, *final(s), n0, ucv),
        val(final(s).mtfbase[0]) == 3840,
{
    let ghost s1 = *s;
    let mut ii: i32;
    let mut jj: i32;
    let mut kk: i32;
    //    kk = MTFA_SIZE-1;
    //    for (ii = 256 / MTFL_SIZE-1; ii >= 0; ii--) {
    //       for (jj = MTFL_SIZE-1; jj >= 0; jj--) {
    //          s->mtfa[kk] = s->mtfa[s->mtfbase[ii] + jj];
    //          kk--;
    //       }
    //       s->mtfbase[ii] = kk + 1;
    //    }
    kk = MTFA_SIZE - 1;
    ii = 256 / MTFL_SIZE - 1;
    while ii >= 0
        invariant
            *s == (DState { mtfa: s.mtfa, mtfbase: s.mtfbase, ..s1 }),
            -1 <= ii <= 15,
            kk == 3840 + 16 * ii + 15,
            mtf_shape(s1),
            forall|k: int|
                0 <= k < 16 ==> ini(#[trigger] s.mtfbase[k]) && val(s.mtfbase[k]) == if k <= ii {
                    val(s1.mtfbase[k]) as int
                } else {
                    3840 + 16 * k
                },
            forall|k: int, m: int|
                ii < k < 16 && 0 <= m < 16 ==> ini(#[trigger] s.mtfa[3840 + 16 * k + m]) && val(
                    s.mtfa[3840 + 16 * k + m],
                ) == tgt(s0, n0, ucv, k, m),
            forall|k: int, m: int|
                0 <= k <= ii && 0 <= m < 16 ==> ini(#[trigger] s.mtfa[val(s1.mtfbase[k]) + m]) && val(
                    s.mtfa[val(s1.mtfbase[k]) + m],
                ) == tgt(s0, n0, ucv, k, m),
        decreases ii + 1,
    {
        let ghost i = ii as int;
        let ghost c = val(s1.mtfbase[i]) as int;
        jj = MTFL_SIZE - 1;
        while jj >= 0
            invariant
                *s == (DState { mtfa: s.mtfa, mtfbase: s.mtfbase, ..s1 }),
                0 <= ii <= 15,
                i == ii,
                c == val(s1.mtfbase[i]),
                -1 <= jj <= 15,
                kk == 3840 + 16 * ii + jj,
                mtf_shape(s1),
                forall|k: int|
                    0 <= k < 16 ==> ini(#[trigger] s.mtfbase[k]) && val(s.mtfbase[k]) == if k <= ii {
                        val(s1.mtfbase[k]) as int
                    } else {
                        3840 + 16 * k
                    },
                forall|k: int, m: int|
                    ii < k < 16 && 0 <= m < 16 ==> ini(#[trigger] s.mtfa[3840 + 16 * k + m]) && val(
                        s.mtfa[3840 + 16 * k + m],
                    ) == tgt(s0, n0, ucv, k, m),
                forall|m: int|
                    jj < m < 16 ==> ini(#[trigger] s.mtfa[3840 + 16 * i + m]) && val(s.mtfa[3840 + 16 * i + m])
                        == tgt(s0, n0, ucv, i, m),
                forall|m: int|
                    0 <= m <= jj ==> ini(#[trigger] s.mtfa[c + m]) && val(s.mtfa[c + m]) == tgt(s0, n0, ucv, i, m),
                forall|k: int, m: int|
                    0 <= k < ii && 0 <= m < 16 ==> ini(#[trigger] s.mtfa[val(s1.mtfbase[k]) + m]) && val(
                        s.mtfa[val(s1.mtfbase[k]) + m],
                    ) == tgt(s0, n0, ucv, k, m),
            decreases jj + 1,
        {
            let ghost sa = *s;
            let ghost jv = jj as int;
            proof {
                assert(val(s.mtfbase[i]) == c);
                lemma_chain_top(s1, i);
            }
            s.mtfa[kk as usize] = mk(ga(&s.mtfa, (ga(&s.mtfbase, ii as usize) + jj) as usize));
            kk = kk - 1;
            jj = jj - 1;
            proof {
                assert forall|k: int, m: int| ii < k < 16 && 0 <= m < 16 implies ini(
                    #[trigger] s.mtfa[3840 + 16 * k + m],
                ) && val(s.mtfa[3840 + 16 * k + m]) == tgt(s0, n0, ucv, k, m) by {
                    assert(sa.mtfa[3840 + 16 * k + m] == s.mtfa[3840 + 16 * k + m]);
                }
                assert forall|m: int| jj < m < 16 implies ini(#[trigger] s.mtfa[3840 + 16 * i + m]) && val(
                    s.mtfa[3840 + 16 * i + m],
                ) == tgt(s0, n0, ucv, i, m) by {
                    if m != jv {
                        assert(sa.mtfa[3840 + 16 * i + m] == s.mtfa[3840 + 16 * i + m]);
                    }
                }
                assert forall|m: int| 0 <= m <= jj implies ini(#[trigger] s.mtfa[c + m]) && val(s.mtfa[c + m])
                    == tgt(s0, n0, ucv, i, m) by {
                    assert(sa.mtfa[c + m] == s.mtfa[c + m]);
                }
                assert forall|k: int, m: int| 0 <= k < ii && 0 <= m < 16 implies ini(
                    #[trigger] s.mtfa[val(s1.mtfbase[k]) + m],
                ) && val(s.mtfa[val(s1.mtfbase[k]) + m]) == tgt(s0, n0, ucv, k, m) by {
                    lemma_chain(s1, k, i);
                    assert(sa.mtfa[val(s1.mtfbase[k]) + m] == s.mtfa[val(s1.mtfbase[k]) + m]);
                }
            }
        }
        s.mtfbase[ii as usize] = mk(kk + 1);
        ii = ii - 1;
    }
    proof {
        assert forall|k: int, m: int| 0 <= k < 16 && 0 <= m < 16 implies ini(
            #[trigger] s.mtfa[val(s.mtfbase[k]) + m],
        ) && lv2(*s, k, m) == tgt(s0, n0, ucv, k, m) by {
            assert(val(s.mtfbase[k]) == 3840 + 16 * k);
        }
    }
}

/// BZ_RAND_UPD_MASK (bzlib_private.h:143-149)
pub fn bz_rand_upd_mask(s: &mut DState)
    requires
        ini(old(s).rNToGo),
        ini(old(s).rTPos),
        0 <= val(old(s).rTPos) < 512,
        1 <= val(old(s).rNToGo) || val(old(s).rNToGo) == 0,
    ensures
        *final(s) == (DState { rNToGo: final(s).rNToGo, rTPos: final(s).rTPos, ..*old(s) }),
        ini(final(s).rNToGo),
        ini(final(s).rTPos),
        0 <= val(final(s).rTPos) < 512,
        0 <= val(final(s).rNToGo),
{
    // if (s->rNToGo == 0) {
    //    s->rNToGo = BZ2_rNums[s->rTPos];
    //    s->rTPos++;
    //    if (s->rTPos == 512) s->rTPos = 0;
    // }
    // s->rNToGo--;
    if gs(&s.rNToGo) == 0 {
        s.rNToGo = mk(BZ2_rNums[gs(&s.rTPos) as usize]);
        assert(forall|k: int| 0 <= k < 512 ==> 50 <= #[trigger] BZ2_rNums[k] <= 999);
        s.rTPos = mk(gs(&s.rTPos) + 1);
        if gs(&s.rTPos) == 512 {
            s.rTPos = mk(0);
        }
    }
    s.rNToGo = mk(gs(&s.rNToGo) - 1);
}

/// decompress.c:494-584: the block is decoded (nextSym == EOB).
pub fn end_block(s: &mut DState, l: &mut Loc, Tracked(h): Tracked<&mut Heap>) -> (r: Step)
    requires
        mtf_core(*old(s), *old(l), *old(h)),
        old(s).state != BZ_X_OUTPUT,
    ensures
        final(s).strm == old(s).strm,
        final(s).smallDecompress == old(s).smallDecompress,
        final(s).bsLive == old(s).bsLive,
        heap_own(*final(s), *final(h)),
        match r {
            Step::Next(_) => false,
            Step::Ret(v) => (v == BZ_OK ==> ret_ok(*final(s), *final(l), *final(h)))
                && v != BZ_STREAM_END
                && (v != BZ_OK ==> final(s).state != BZ_X_OUTPUT),
            Step::Exit(_) => false,
        },
{
    // /* Now we know what nblock is, we can do a better sanity
    //    check on s->origPtr.
    // */
    // if (s->origPtr < 0 || s->origPtr >= nblock)
    //    RETURN(BZ_DATA_ERROR);
    if gs(&s.origPtr) < 0 || gs(&s.origPtr) >= l.nblock {
        return Step::Ret(BZ_DATA_ERROR);
    }
    let ghost s0 = *s;
    // decompress.c:503-529: cftab
    if !make_cftab(s, l) {
        return Step::Ret(BZ_DATA_ERROR);
    }
    // s->state_out_len = 0;
    // s->state_out_ch  = 0;
    // BZ_INITIALISE_CRC ( s->calculatedBlockCRC );
    // s->state = BZ_X_OUTPUT;
    // if (s->verbosity >= 2) VPrintf0 ( "rt+rld" );
    s.state_out_len = mk(0);
    s.state_out_ch = mk(0);
    s.calculatedBlockCRC = mk(0xffffffffu32);
    s.state = BZ_X_OUTPUT;
    // (the VPrintf0 is left out: NOTES.md, deviation D3)
    proof {
        assert(dat(*s, *h) == dat(s0, *h));
        assert(data_ok(*s, *h, l.nblock as int));
        assert(bwt_pre(*s, *l, *h));
    }
    // if (s->smallDecompress) {
    if s.smallDecompress != 0 {
        if !undo_bwt_small(s, l, Tracked(h)) {
            return Step::Exit(True as i32);
        }
    } else {
        if !undo_bwt_fast(s, l, Tracked(h)) {
            return Step::Exit(True as i32);
        }
    }
    // RETURN(BZ_OK);
    Step::Ret(BZ_OK)
}

/// The cftab facts end_block checks: cftab[u] is the number of symbols < u.
pub open spec fn cftab_ok(s: DState, nblock: int) -> bool {
    &&& forall|k: int| 0 <= k < 257 ==> ini(#[trigger] s.cftab[k]) && 0 <= val(s.cftab[k]) <= nblock
    &&& forall|k: int| 1 <= k < 257 ==> val(#[trigger] s.cftab[k]) == val(s.cftab[k - 1]) + val(s.unzftab[k - 1])
    &&& val(s.cftab[0]) == 0
}

/// decompress.c:503-529: the checks of unzftab, and cftab.
pub fn make_cftab(s: &mut DState, l: &mut Loc) -> (ok: bool)
    requires
        forall|k: int| 0 <= k < 256 ==> ini(#[trigger] old(s).unzftab[k]),
        0 <= old(l).nblock <= 900000,
    ensures
        *final(s) == (DState { cftab: final(s).cftab, ..*old(s) }),
        *final(l) == (Loc { i: final(l).i, ..*old(l) }),
        ok ==> cftab_ok(*final(s), final(l).nblock as int),
{
    let nblock = l.nblock;
    let ghost s0 = *s;
    let ghost l0 = *l;
    // /*-- Set up cftab to facilitate generation of T^(-1) --*/
    // /* Check: unzftab entries in range. */
    // for (i = 0; i <= 255; i++) {
    //    if (s->unzftab[i] < 0 || s->unzftab[i] > nblock)
    //       RETURN(BZ_DATA_ERROR);
    // }
    l.i = 0;
    while l.i <= 255
        invariant
            *l == (Loc { i: l.i, ..l0 }),
            0 <= l.i <= 256,
            l.nblock == nblock,
            forall|k: int| 0 <= k < 256 ==> ini(#[trigger] s.unzftab[k]),
            forall|k: int| 0 <= k < l.i ==> 0 <= #[trigger] val(s.unzftab[k]) <= nblock,
        decreases 256 - l.i,
    {
        if ga(&s.unzftab, l.i as usize) < 0 || ga(&s.unzftab, l.i as usize) > l.nblock {
            return false;
        }
        l.i = l.i + 1;
    }
    // /* Actually generate cftab. */
    // s->cftab[0] = 0;
    // for (i = 1; i <= 256; i++) s->cftab[i] = s->unzftab[i-1];
    // for (i = 1; i <= 256; i++) s->cftab[i] += s->cftab[i-1];
    s.cftab[0] = mk(0);
    l.i = 1;
    while l.i <= 256
        invariant
            *s == (DState { cftab: s.cftab, ..s0 }),
            *l == (Loc { i: l.i, ..l0 }),
            1 <= l.i <= 257,
            l.nblock == nblock,
            forall|k: int| 0 <= k < 256 ==> ini(#[trigger] s.unzftab[k]) && 0 <= val(s.unzftab[k]) <= nblock,
            ini(s.cftab[0]) && val(s.cftab[0]) == 0,
            forall|k: int| 1 <= k < l.i ==> ini(#[trigger] s.cftab[k]) && val(s.cftab[k]) == val(s.unzftab[k - 1]),
        decreases 257 - l.i,
    {
        s.cftab[l.i as usize] = mk(ga(&s.unzftab, (l.i - 1) as usize));
        l.i = l.i + 1;
    }
    l.i = 1;
    while l.i <= 256
        invariant
            *s == (DState { cftab: s.cftab, ..s0 }),
            *l == (Loc { i: l.i, ..l0 }),
            1 <= l.i <= 257,
            l.nblock == nblock,
            0 <= nblock <= 900000,
            forall|k: int| 0 <= k < 256 ==> ini(#[trigger] s.unzftab[k]) && 0 <= val(s.unzftab[k]) <= nblock,
            forall|k: int| 0 <= k < 257 ==> ini(#[trigger] s.cftab[k]),
            val(s.cftab[0]) == 0,
            forall|k: int| 1 <= k < l.i ==> val(#[trigger] s.cftab[k]) == val(s.cftab[k - 1]) + val(s.unzftab[k - 1]),
            forall|k: int| 0 <= k < l.i ==> 0 <= #[trigger] val(s.cftab[k]) <= k * nblock,
            forall|k: int| l.i <= k < 257 ==> val(#[trigger] s.cftab[k]) == val(s.unzftab[k - 1]),
        decreases 257 - l.i,
    {
        assert((l.i - 1) * nblock + nblock <= 256 * 900000) by (nonlinear_arith)
            requires
                1 <= l.i <= 256,
                0 <= nblock <= 900000,
        ;
        s.cftab[l.i as usize] = mk(ga(&s.cftab, l.i as usize) + ga(&s.cftab, (l.i - 1) as usize));
        assert(l.i * nblock == (l.i - 1) * nblock + nblock) by (nonlinear_arith);
        l.i = l.i + 1;
    }
    // /* Check: cftab entries in range. */
    // for (i = 0; i <= 256; i++) {
    //    if (s->cftab[i] < 0 || s->cftab[i] > nblock) {
    //       /* s->cftab[i] can legitimately be == nblock */
    //       RETURN(BZ_DATA_ERROR);
    //    }
    // }
    l.i = 0;
    while l.i <= 256
        invariant
            *s == (DState { cftab: s.cftab, ..s0 }),
            *l == (Loc { i: l.i, ..l0 }),
            0 <= l.i <= 257,
            l.nblock == nblock,
            forall|k: int| 0 <= k < 257 ==> ini(#[trigger] s.cftab[k]),
            val(s.cftab[0]) == 0,
            forall|k: int| 1 <= k < 257 ==> val(#[trigger] s.cftab[k]) == val(s.cftab[k - 1]) + val(s.unzftab[k - 1]),
            forall|k: int| 0 <= k < l.i ==> 0 <= #[trigger] val(s.cftab[k]) <= nblock,
        decreases 257 - l.i,
    {
        if ga(&s.cftab, l.i as usize) < 0 || ga(&s.cftab, l.i as usize) > l.nblock {
            return false;
        }
        l.i = l.i + 1;
    }
    // /* Check: cftab entries non-descending. */
    // for (i = 1; i <= 256; i++) {
    //    if (s->cftab[i-1] > s->cftab[i]) {
    //       RETURN(BZ_DATA_ERROR);
    //    }
    // }
    l.i = 1;
    while l.i <= 256
        invariant
            *s == (DState { cftab: s.cftab, ..s0 }),
            *l == (Loc { i: l.i, ..l0 }),
            1 <= l.i <= 257,
            l.nblock == nblock,
            cftab_ok(*s, nblock as int),
        decreases 257 - l.i,
    {
        if ga(&s.cftab, (l.i - 1) as usize) > ga(&s.cftab, l.i as usize) {
            return false;
        }
        l.i = l.i + 1;
    }
    true
}

// ------------------------------------------------------- undoing the BWT
/// What end_block has checked before it undoes the BWT.
pub open spec fn bwt_pre(s: DState, l: Loc, h: Heap) -> bool {
    &&& hdr_ok(s, h)
    &&& 1 <= l.nblock <= 100000 * val(s.blockSize100k)
    &&& data_ok(s, h, l.nblock as int)
    &&& rows_ok(l)
    &&& 0 <= s.bsLive <= 32
    &&& 0 <= val(s.origPtr) < l.nblock
    &&& cftab_ok(s, l.nblock as int)
    &&& ini(s.state_out_len) && val(s.state_out_len) == 0
    &&& ini(s.state_out_ch)
    &&& ini(s.calculatedBlockCRC)
    &&& s.state == BZ_X_OUTPUT
}

pub open spec fn bwt_post(os: DState, s: DState, l: Loc, h: Heap) -> bool {
    &&& s.strm == os.strm
    &&& s.smallDecompress == os.smallDecompress
    &&& s.bsLive == os.bsLive
    &&& s.state == BZ_X_OUTPUT
    &&& alloc_ok(s, h)
    &&& rows_ok(l)
    &&& out_ready(s, l.nblock as int, h)
}

/// cftab before T^(-1): cf(u+1) == cf(u) + (the count of u in d).
pub open spec fn cf_ok(cf: spec_fn(int) -> int, d: spec_fn(int) -> int, n: int) -> bool {
    &&& cf(0) == 0
    &&& forall|u: int| 0 <= u < 256 ==> #[trigger] cf(u + 1) == cf(u) + cnt_eq(d, n, u)
    &&& forall|u: int| 0 <= u <= 256 ==> #[trigger] cf(u) <= n
}

pub proof fn lemma_cf_mono(cf: spec_fn(int) -> int, d: spec_fn(int) -> int, n: int, a: int, b: int)
    requires
        cf_ok(cf, d, n),
        n >= 0,
        0 <= a <= b <= 256,
    ensures
        cf(a) <= cf(b),
    decreases b - a,
{
    if a < b {
        lemma_cf_mono(cf, d, n, a, b - 1);
        lemma_cnt_eq_bound(d, n, b - 1);
        assert(cf((b - 1) + 1) == cf(b - 1) + cnt_eq(d, n, b - 1));
    }
}

/// The slot T^(-1) writes for symbol u at position i is below cf(u+1).
pub proof fn lemma_cf_slot(cf: spec_fn(int) -> int, d: spec_fn(int) -> int, n: int, i: int, u: int)
    requires
        cf_ok(cf, d, n),
        0 <= i < n,
        d(i) == u,
        0 <= u < 256,
    ensures
        cf(u) + cnt_eq(d, i, u) < cf(u + 1),
        cnt_eq(d, i + 1, u) == cnt_eq(d, i, u) + 1,
{
    lemma_cnt_eq_mono(d, i + 1, n, u);
}

/// The 20-bit value stored at index i across ll16 and ll4.
pub open spec fn ll_val(h: Heap, i: int) -> int {
    let l16 = h.ll16.m[i].value() as u32;
    let b = h.ll4.m[i / 2].value() as u32;
    let sh: u32 = if i % 2 == 0 { 0u32 } else { 4u32 };
    let l4 = (b >> sh) & 0xF;
    (l16 | (l4 << 16u32)) as int
}

/// SET_LL(i,n) and SET_LL4 (bzlib_private.h:459-471) for an Int32 i.
pub fn set_ll(s: &DState, Tracked(h): Tracked<&mut Heap>, i: i32, n: i32)
    requires
        alloc_ok(*s, *old(h)),
        s.smallDecompress != 0,
        0 <= i < old(h).ll16.n,
        0 <= n < 0x10_0000,
    ensures
        alloc_ok(*s, *final(h)),
        final(h).tt == old(h).tt,
        final(h).ll16.m == old(h).ll16.m.insert(i as int, final(h).ll16.m[i as int]),
        final(h).ll16.m[i as int].is_init(),
        forall|k: int| 0 <= k < final(h).ll4.n ==> (#[trigger] final(h).ll4.m[k]).is_init(),
        ll_val(*final(h), i as int) == n as int,
        forall|k: int| 0 <= k < final(h).ll16.n && k != i ==> #[trigger] ll_val(*final(h), k) == ll_val(*old(h), k),
{
    let ghost h0 = *h;
    // s->ll16[i] = (UInt16)(n & 0x0000ffff);
    let lo: u16 = (n & 0x0000ffff) as u16;
    wr(s.ll16, i as usize, lo, Tracked(&mut h.ll16));
    // SET_LL4(i, n >> 16);
    let n4: i32 = n >> 16u32;
    assert(0 <= n4 < 16) by (bit_vector)
        requires
            0 <= n < 0x10_0000,
            n4 == n >> 16u32,
    ;
    let k: usize = (i >> 1u32) as usize;
    assert(k == i / 2) by (bit_vector)
        requires
            0 <= i,
            k == (i >> 1u32),
    ;
    let b: u8 = rd(s.ll4, k, Tracked(&h.ll4));
    // { if (((i) & 0x1) == 0)
    //      s->ll4[(i) >> 1] = (s->ll4[(i) >> 1] & 0xf0) | (n); else
    //      s->ll4[(i) >> 1] = (s->ll4[(i) >> 1] & 0x0f) | ((n) << 4);
    // }
    if (i & 0x1) == 0 {
        assert(i % 2 == 0) by (bit_vector)
            requires
                0 <= i,
                (i & 0x1) == 0,
        ;
        let v: i32 = ((b as i32) & 0xf0) | n4;
        assert(0 <= v < 256) by (bit_vector)
            requires
                0 <= n4 < 16,
                b < 256,
                v == ((b as i32) & 0xf0) | n4,
        ;
        let vu: u8 = v as u8;
        wr(s.ll4, k, vu, Tracked(&mut h.ll4));
        proof {
            let l16 = lo as u32;
            let vu32 = vu as u32;
            let b32 = b as u32;
            assert(((l16 | (((vu32 >> 0u32) & 0xF) << 16u32)) as int) == n as int) by (bit_vector)
                requires
                    0 <= n < 0x10_0000,
                    l16 == ((n & 0x0000ffff) as u16) as u32,
                    n4 == n >> 16u32,
                    v == ((b as i32) & 0xf0) | n4,
                    vu == v as u8,
                    vu32 == vu as u32,
            ;
            assert(((vu32 >> 4u32) & 0xF) == ((b32 >> 4u32) & 0xF)) by (bit_vector)
                requires
                    0 <= n4 < 16,
                    v == ((b as i32) & 0xf0) | n4,
                    vu == v as u8,
                    vu32 == vu as u32,
                    b32 == b as u32,
            ;
        }
    } else {
        assert(i % 2 == 1) by (bit_vector)
            requires
                0 <= i,
                (i & 0x1) != 0,
        ;
        let v: i32 = ((b as i32) & 0x0f) | (n4 << 4u32);
        assert(0 <= v < 256) by (bit_vector)
            requires
                0 <= n4 < 16,
                b < 256,
                v == ((b as i32) & 0x0f) | (n4 << 4u32),
        ;
        let vu: u8 = v as u8;
        wr(s.ll4, k, vu, Tracked(&mut h.ll4));
        proof {
            let l16 = lo as u32;
            let vu32 = vu as u32;
            let b32 = b as u32;
            assert(((l16 | (((vu32 >> 4u32) & 0xF) << 16u32)) as int) == n as int) by (bit_vector)
                requires
                    0 <= n < 0x10_0000,
                    l16 == ((n & 0x0000ffff) as u16) as u32,
                    n4 == n >> 16u32,
                    v == ((b as i32) & 0x0f) | (n4 << 4u32),
                    vu == v as u8,
                    vu32 == vu as u32,
            ;
            assert(((vu32 >> 0u32) & 0xF) == ((b32 >> 0u32) & 0xF)) by (bit_vector)
                requires
                    0 <= n4 < 16,
                    v == ((b as i32) & 0x0f) | (n4 << 4u32),
                    vu == v as u8,
                    vu32 == vu as u32,
                    b32 == b as u32,
            ;
        }
    }
    proof {
        assert forall|m: int| 0 <= m < h.ll16.n && m != i implies #[trigger] ll_val(*h, m) == ll_val(h0, m) by {
            assert(h.ll16.m[m] == h0.ll16.m[m]);
            if m / 2 != i / 2 {
                assert(h.ll4.m[m / 2] == h0.ll4.m[m / 2]);
            } else {
                assert(m % 2 != i % 2);
            }
        }
    }
}

/// GET_LL(i) and GET_LL4 (bzlib_private.h:465-474) for an Int32 i.
pub fn get_ll(s: &DState, Tracked(h): Tracked<&Heap>, i: i32) -> (r: u32)
    requires
        alloc_ok(*s, *h),
        s.smallDecompress != 0,
        0 <= i < h.ll16.n,
        h.ll16.m[i as int].is_init(),
    ensures
        r < 0x10_0000,
        r as int == ll_val(*h, i as int),
{
    let k: usize = (i >> 1u32) as usize;
    assert(k == i / 2) by (bit_vector)
        requires
            0 <= i,
            k == (i >> 1u32),
    ;
    // `(i) << 2` is an int shift: no UB as i < 2^29
    assert(0 <= i * 4 <= i32::MAX);
    let i4: i32 = i << 2u32;
    let sh: u32 = (i4 & 0x4) as u32;
    assert(0 <= (i4 & 0x4) <= 4) by (bit_vector);
    assert(sh == (if i % 2 == 0 { 0u32 } else { 4u32 })) by (bit_vector)
        requires
            0 <= i < 0x2000_0000,
            i4 == i << 2u32,
            sh == (i4 & 0x4) as u32,
    ;
    let b: u32 = rd(s.ll4, k, Tracked(&h.ll4)) as u32;
    let l4: u32 = (b >> sh) & 0xF;
    assert(l4 <= 0xF) by (bit_vector)
        requires
            l4 == (b >> sh) & 0xF,
    ;
    let l16: u32 = rd(s.ll16, i as usize, Tracked(&h.ll16)) as u32;
    let r = l16 | (l4 << 16u32);
    assert(r < 0x10_0000) by (bit_vector)
        requires
            l16 < 0x1_0000,
            l4 <= 0xF,
            r == l16 | (l4 << 16u32),
    ;
    r
}

/// GET_LL(s->tPos): the same with the UInt32 s->tPos (bzlib_private.h:480).
pub fn get_ll_u(s: &DState, Tracked(h): Tracked<&Heap>, i: u32) -> (r: u32)
    requires
        alloc_ok(*s, *h),
        s.smallDecompress != 0,
        i < h.ll16.n,
        h.ll16.m[i as int].is_init(),
    ensures
        r < 0x10_0000,
        r as int == ll_val(*h, i as int),
{
    let k: usize = (i >> 1u32) as usize;
    assert(k == i / 2) by (bit_vector)
        requires
            k == (i >> 1u32),
    ;
    let sh: u32 = (i << 2u32) & 0x4;
    assert(sh <= 4 && sh == (if (i as int) % 2 == 0 { 0u32 } else { 4u32 })) by (bit_vector)
        requires
            sh == (i << 2u32) & 0x4,
    ;
    let b: u32 = rd(s.ll4, k, Tracked(&h.ll4)) as u32;
    let l4: u32 = (b >> sh) & 0xF;
    assert(l4 <= 0xF) by (bit_vector)
        requires
            l4 == (b >> sh) & 0xF,
    ;
    let l16: u32 = rd(s.ll16, i as usize, Tracked(&h.ll16)) as u32;
    let r = l16 | (l4 << 16u32);
    assert(r < 0x10_0000) by (bit_vector)
        requires
            l16 < 0x1_0000,
            l4 <= 0xF,
            r == l16 | (l4 << 16u32),
    ;
    r
}

/// BZ2_indexIntoF (bzlib.c:688-699)
pub fn BZ2_indexIntoF(indx: i32, cftab: &[MaybeUninit<i32>; 257]) -> (r: i32)
    requires
        forall|k: int| 0 <= k < 257 ==> ini(#[trigger] cftab[k]),
    ensures
        0 <= r < 256,
{
    // Int32 nb, na, mid;
    // nb = 0;
    // na = 256;
    // do {
    //    mid = (nb + na) >> 1;
    //    if (indx >= cftab[mid]) nb = mid; else na = mid;
    // }
    // while (na - nb != 1);
    // return nb;
    let mut nb: i32;
    let mut na: i32;
    let mut mid: i32;
    nb = 0;
    na = 256;
    loop
        invariant_except_break
            0 <= nb,
            nb + 2 <= na <= 256,
        invariant
            forall|k: int| 0 <= k < 257 ==> ini(#[trigger] cftab[k]),
        ensures
            0 <= nb < 256,
        decreases na - nb,
    {
        let sum = nb + na;
        mid = sum >> 1u32;
        assert(mid == sum / 2) by (bit_vector)
            requires
                0 <= sum,
                mid == sum >> 1u32,
        ;
        if indx >= ga(cftab, mid as usize) {
            nb = mid;
        } else {
            na = mid;
        }
        if !(na - nb != 1) {
            break;
        }
    }
    nb
}

/// BZ_GET_FAST(s->k0) (bzlib_private.h:445-450); false: its `return True;`.
pub fn bz_get_fast_k0(s: &mut DState, Tracked(h): Tracked<&Heap>) -> (ok: bool)
    requires
        alloc_ok(*old(s), *h),
        old(s).smallDecompress == 0,
        ini(old(s).tPos),
        val(old(s).tPos) < 100000 * val(old(s).blockSize100k) ==> h.tt.m[val(old(s).tPos) as int].is_init(),
    ensures
        *final(s) == (DState { tPos: final(s).tPos, k0: final(s).k0, ..*old(s) }),
        val(old(s).tPos) < 100000 * val(old(s).blockSize100k) ==> ok,
        ok ==> ini(final(s).tPos) && ini(final(s).k0)
            && 0 <= val(final(s).k0) < 256
            && val(final(s).tPos) == (h.tt.m[val(old(s).tPos) as int].value() >> 8u32),
{
    // if (s->tPos >= (UInt32)100000 * (UInt32)s->blockSize100k) return True;
    // s->tPos = s->tt[s->tPos];
    // cccc = (UChar)(s->tPos & 0xff);
    // s->tPos >>= 8;
    if gs(&s.tPos) >= (100000u32 * (gs(&s.blockSize100k) as u32)) {
        return false;
    }
    s.tPos = mk(rd(s.tt, gs(&s.tPos) as usize, Tracked(&h.tt)));
    s.k0 = mk((gs(&s.tPos) & 0xff) as u8 as i32);
    s.tPos = mk(gs(&s.tPos) >> 8u32);
    true
}

/// BZ_GET_SMALL(s->k0) (bzlib_private.h:476-480); false: its `return True;`.
pub fn bz_get_small_k0(s: &mut DState, Tracked(h): Tracked<&Heap>) -> (ok: bool)
    requires
        alloc_ok(*old(s), *h),
        old(s).smallDecompress != 0,
        ini(old(s).tPos),
        val(old(s).tPos) < 100000 * val(old(s).blockSize100k) ==> h.ll16.m[val(old(s).tPos) as int].is_init(),
        forall|k: int| 0 <= k < 257 ==> ini(#[trigger] old(s).cftab[k]),
    ensures
        *final(s) == (DState { tPos: final(s).tPos, k0: final(s).k0, ..*old(s) }),
        val(old(s).tPos) < 100000 * val(old(s).blockSize100k) ==> ok,
        ok ==> ini(final(s).tPos) && ini(final(s).k0)
            && 0 <= val(final(s).k0) < 256
            && val(final(s).tPos) as int == ll_val(*h, val(old(s).tPos) as int),
{
    // if (s->tPos >= (UInt32)100000 * (UInt32)s->blockSize100k) return True;
    // cccc = BZ2_indexIntoF ( s->tPos, s->cftab );
    // s->tPos = GET_LL(s->tPos);
    if gs(&s.tPos) >= (100000u32 * (gs(&s.blockSize100k) as u32)) {
        return false;
    }
    s.k0 = mk(BZ2_indexIntoF(gs(&s.tPos) as i32, &s.cftab));
    s.tPos = mk(get_ll_u(s, Tracked(h), gs(&s.tPos)));
    true
}

/// decompress.c:565-580 (the fast case); false: `return True;`.
pub fn undo_bwt_fast(s: &mut DState, l: &mut Loc, Tracked(h): Tracked<&mut Heap>) -> (ok: bool)
    requires
        bwt_pre(*old(s), *old(l), *old(h)),
        old(s).smallDecompress == 0,
    ensures
        ok == true,
        bwt_post(*old(s), *final(s), *final(l), *final(h)),
{
    let ghost s0 = *s;
    let ghost h0 = *h;
    let ghost nblock = l.nblock as int;
    let ghost d = dat(s0, h0);
    let ghost cf = |u: int| val(s0.cftab[u]) as int;
    proof {
        assert(cf_ok(cf, d, nblock)) by {
            assert forall|u: int| 0 <= u < 256 implies #[trigger] cf(u + 1) == cf(u) + cnt_eq(d, nblock, u) by {
                assert(val(s0.cftab[u + 1]) == val(s0.cftab[u]) + val(s0.unzftab[u]));
                assert(val(s0.unzftab[u]) == cnt_eq(d, nblock, u));
            }
        }
        assert forall|k: int| 0 <= k < nblock implies (#[trigger] h.tt.m[k]).is_init()
            && (h.tt.m[k].value() & 0xff) as int == d(k)
            && (h.tt.m[k].value() >> 8u32) < nblock by {
            let v = h.tt.m[k].value();
            assert(v < 256);
            assert((v & 0xff) == v && (v >> 8u32) == 0) by (bit_vector)
                requires
                    v < 256,
            ;
        }
    }
    let uc: u8;
    // /*-- compute the T^(-1) vector --*/
    // for (i = 0; i < nblock; i++) {
    //    uc = (UChar)(s->tt[i] & 0xff);
    //    s->tt[s->cftab[uc]] |= (i << 8);
    //    s->cftab[uc]++;
    // }
    l.i = 0;
    while l.i < l.nblock
        invariant
            *s == (DState { cftab: s.cftab, ..s0 }),
            alloc_ok(*s, *h),
            s.smallDecompress == 0,
            0 <= l.i <= l.nblock,
            l.nblock == nblock,
            1 <= nblock <= 100000 * val(s.blockSize100k),
            rows_ok(*l),
            cf_ok(cf, d, nblock),
            forall|u: int| 0 <= u < 256 ==> ini(#[trigger] s.cftab[u]) && val(s.cftab[u]) == cf(u) + cnt_eq(d, l.i as int, u),
            forall|k: int| 0 <= k < nblock ==> (#[trigger] h.tt.m[k]).is_init()
                && (h.tt.m[k].value() & 0xff) as int == d(k)
                && (h.tt.m[k].value() >> 8u32) < nblock,
            forall|u: int, k: int| #![trigger s.cftab[u], h.tt.m[k]]
                0 <= u < 256 && val(s.cftab[u]) <= k < cf(u + 1) ==> h.tt.m[k].value() < 256,
        decreases l.nblock - l.i,
    {
        let t = rd(s.tt, l.i as usize, Tracked(&h.tt));
        let uc = (t & 0xff) as u8;
        let c = ga(&s.cftab, uc as usize);
        proof {
            assert((t & 0xff) < 256 && ((t & 0xff) as u8) as u32 == (t & 0xff)) by (bit_vector);
            assert(d(l.i as int) == uc as int);
            lemma_cf_slot(cf, d, nblock, l.i as int, uc as int);
            lemma_cf_mono(cf, d, nblock, 0, uc as int);
            lemma_cnt_eq_bound(d, l.i as int, uc as int);
            assert(0 <= c < cf(uc as int + 1) <= nblock);
            assert(h.tt.m[c as int].value() < 256);
        }
        // `i << 8` is an int shift: no UB as i < 2^23
        assert(0 <= l.i * 256 <= i32::MAX);
        let i8: i32 = l.i << 8u32;
        let o = rd(s.tt, c as usize, Tracked(&h.tt));
        let nv: u32 = o | (i8 as u32);
        proof {
            let li = l.i;
            assert((nv & 0xff) == (o & 0xff) && (nv >> 8u32) == li as u32) by (bit_vector)
                requires
                    0 <= li < 0x10_0000,
                    i8 == li << 8u32,
                    o < 256,
                    nv == o | (i8 as u32),
            ;
        }
        let ghost prev_h = *h;
        let ghost prev_s = *s;
        wr(s.tt, c as usize, nv, Tracked(&mut h.tt));
        s.cftab[uc as usize] = mk(c + 1);
        proof {
            assert forall|u: int| 0 <= u < 256 implies ini(#[trigger] s.cftab[u]) && val(s.cftab[u]) == cf(u) + cnt_eq(d, l.i as int + 1, u) by {
                if u != uc as int {
                    assert(d(l.i as int) != u);
                }
            }
            assert forall|u: int, k: int| #![trigger s.cftab[u], h.tt.m[k]]
                0 <= u < 256 && val(s.cftab[u]) <= k < cf(u + 1) implies h.tt.m[k].value() < 256 by {
                if u == uc as int {
                    assert(k != c as int);
                } else if u < uc as int {
                    lemma_cf_mono(cf, d, nblock, u + 1, uc as int);
                    lemma_cnt_eq_bound(d, l.i as int, uc as int);
                    assert(k < cf(u + 1) <= cf(uc as int) <= c);
                } else {
                    lemma_cf_mono(cf, d, nblock, uc as int + 1, u);
                    lemma_cnt_eq_bound(d, l.i as int, u);
                    assert(k >= val(prev_s.cftab[u]) >= cf(u) >= cf(uc as int + 1) > c);
                }
                assert(h.tt.m[k] == prev_h.tt.m[k]);
            }
        }
        l.i = l.i + 1;
    }
    // s->tPos = s->tt[s->origPtr] >> 8;
    // s->nblock_used = 0;
    s.tPos = mk(rd(s.tt, gs(&s.origPtr) as usize, Tracked(&h.tt)) >> 8u32);
    s.nblock_used = mk(0);
    // if (s->blockRandomised) {
    //    BZ_RAND_INIT_MASK;
    //    BZ_GET_FAST(s->k0); s->nblock_used++;
    //    BZ_RAND_UPD_MASK; s->k0 ^= BZ_RAND_MASK;
    // } else {
    //    BZ_GET_FAST(s->k0); s->nblock_used++;
    // }
    if gs(&s.blockRandomised) != 0 {
        s.rNToGo = mk(0);
        s.rTPos = mk(0);
        if !bz_get_fast_k0(s, Tracked(&*h)) {
            return false;
        }
        s.nblock_used = mk(gs(&s.nblock_used) + 1);
        bz_rand_upd_mask(s);
        let k0_cur = gs(&s.k0);
        let rmask: i32 = if gs(&s.rNToGo) == 1 { 1i32 } else { 0i32 };
        let k0_new = k0_cur ^ rmask;
        assert(0 <= k0_new < 256) by (bit_vector)
            requires
                0 <= k0_cur < 256,
                rmask == 0 || rmask == 1,
                k0_new == k0_cur ^ rmask,
        ;
        s.k0 = mk(k0_new);
    } else {
        if !bz_get_fast_k0(s, Tracked(&*h)) {
            return false;
        }
        s.nblock_used = mk(gs(&s.nblock_used) + 1);
    }
    true
}

/// decompress.c:532-561 (the small case); false: `return True;`.
pub fn undo_bwt_small(s: &mut DState, l: &mut Loc, Tracked(h): Tracked<&mut Heap>) -> (ok: bool)
    requires
        bwt_pre(*old(s), *old(l), *old(h)),
        old(s).smallDecompress != 0,
    ensures
        ok == true,
        bwt_post(*old(s), *final(s), *final(l), *final(h)),
{
    let ghost s0 = *s;
    let ghost h0 = *h;
    let ghost nblock = l.nblock as int;
    let ghost d = dat(s0, h0);
    let ghost cf = |u: int| val(s0.cftab[u]) as int;
    proof {
        assert(cf_ok(cf, d, nblock)) by {
            assert forall|u: int| 0 <= u < 256 implies #[trigger] cf(u + 1) == cf(u) + cnt_eq(d, nblock, u) by {
                assert(val(s0.cftab[u + 1]) == val(s0.cftab[u]) + val(s0.unzftab[u]));
                assert(val(s0.unzftab[u]) == cnt_eq(d, nblock, u));
            }
        }
    }
    let mut uc: u8;
    // /*-- Make a copy of cftab, used in generation of T --*/
    // for (i = 0; i <= 256; i++) s->cftabCopy[i] = s->cftab[i];
    l.i = 0;
    while l.i <= 256
        invariant
            *s == (DState { cftabCopy: s.cftabCopy, ..s0 }),
            0 <= l.i <= 257,
            l.nblock == nblock,
            rows_ok(*l),
            forall|k: int| 0 <= k < 257 ==> ini(#[trigger] s.cftab[k]),
            forall|k: int| 0 <= k < l.i ==> ini(#[trigger] s.cftabCopy[k]) && val(s.cftabCopy[k]) == val(s.cftab[k]),
        decreases 257 - l.i,
    {
        s.cftabCopy[l.i as usize] = mk(ga(&s.cftab, l.i as usize));
        l.i = l.i + 1;
    }
    // /*-- compute the T vector --*/
    // for (i = 0; i < nblock; i++) {
    //    uc = (UChar)(s->ll16[i]);
    //    SET_LL(i, s->cftabCopy[uc]);
    //    s->cftabCopy[uc]++;
    // }
    l.i = 0;
    while l.i < l.nblock
        invariant
            *s == (DState { cftabCopy: s.cftabCopy, ..s0 }),
            alloc_ok(*s, *h),
            s.smallDecompress != 0,
            0 <= l.i <= l.nblock,
            l.nblock == nblock,
            1 <= nblock <= 100000 * val(s.blockSize100k),
            rows_ok(*l),
            cf_ok(cf, d, nblock),
            forall|u: int| 0 <= u < 256 ==> ini(#[trigger] s.cftabCopy[u]) && val(s.cftabCopy[u]) == cf(u) + cnt_eq(d, l.i as int, u),
            forall|k: int| 0 <= k < nblock ==> (#[trigger] h.ll16.m[k]).is_init(),
            forall|k: int| l.i <= k < nblock ==> (#[trigger] h.ll16.m[k]) == h0.ll16.m[k] && h0.ll16.m[k].value() < 256 && h0.ll16.m[k].value() as int == d(k),
            forall|k: int| 0 <= k < l.i ==> 0 <= #[trigger] ll_val(*h, k) < nblock,
        decreases l.nblock - l.i,
    {
        let raw_uc = rd(s.ll16, l.i as usize, Tracked(&h.ll16));
        assert(raw_uc < 256);
        uc = raw_uc as u8;
        let c = ga(&s.cftabCopy, uc as usize);
        proof {
            assert(s0.smallDecompress != 0);
            assert(h0.ll16.val(l.i as int) == raw_uc);
            assert(d(l.i as int) == uc as int);
            lemma_cf_slot(cf, d, nblock, l.i as int, uc as int);
            lemma_cf_mono(cf, d, nblock, 0, uc as int);
            lemma_cnt_eq_bound(d, l.i as int, uc as int);
            assert(0 <= c < cf(uc as int + 1) <= nblock);
        }
        let ghost prev_h = *h;
        set_ll(s, Tracked(h), l.i, c);
        s.cftabCopy[uc as usize] = mk(c + 1);
        proof {
            assert forall|k: int| l.i + 1 <= k < nblock implies (#[trigger] h.ll16.m[k]) == h0.ll16.m[k] && h0.ll16.m[k].value() < 256 && h0.ll16.m[k].value() as int == d(k) by {
                assert(k != l.i as int);
                assert(prev_h.ll16.m[k] == h0.ll16.m[k]);
                assert(h.ll16.m[k] == prev_h.ll16.m[k]);
            }
            assert forall|u: int| 0 <= u < 256 implies ini(#[trigger] s.cftabCopy[u]) && val(s.cftabCopy[u]) == cf(u) + cnt_eq(d, l.i as int + 1, u) by {
                if u != uc as int {
                    assert(d(l.i as int) != u);
                }
            }
        }
        l.i = l.i + 1;
    }
    // /*-- Compute T^(-1) by pointer reversal on T --*/
    // i = s->origPtr;
    // j = GET_LL(i);
    // do {
    //    Int32 tmp = GET_LL(j);
    //    SET_LL(j, i);
    //    i = j;
    //    j = tmp;
    // }
    //    while (i != s->origPtr);
    l.i = gs(&s.origPtr);
    l.j = get_ll(s, Tracked(&*h), l.i) as i32;
    reverse_pointers(s, l, Tracked(h));
    // s->tPos = s->origPtr;
    // s->nblock_used = 0;
    s.tPos = mk(gs(&s.origPtr) as u32);
    s.nblock_used = mk(0);
    // if (s->blockRandomised) {
    //    BZ_RAND_INIT_MASK;
    //    BZ_GET_SMALL(s->k0); s->nblock_used++;
    //    BZ_RAND_UPD_MASK; s->k0 ^= BZ_RAND_MASK;
    // } else {
    //    BZ_GET_SMALL(s->k0); s->nblock_used++;
    // }
    if gs(&s.blockRandomised) != 0 {
        s.rNToGo = mk(0);
        s.rTPos = mk(0);
        if !bz_get_small_k0(s, Tracked(&*h)) {
            return false;
        }
        s.nblock_used = mk(gs(&s.nblock_used) + 1);
        bz_rand_upd_mask(s);
        let k0_cur = gs(&s.k0);
        let rmask: i32 = if gs(&s.rNToGo) == 1 { 1i32 } else { 0i32 };
        let k0_new = k0_cur ^ rmask;
        assert(0 <= k0_new < 256) by (bit_vector)
            requires
                0 <= k0_cur < 256,
                rmask == 0 || rmask == 1,
                k0_new == k0_cur ^ rmask,
        ;
        s.k0 = mk(k0_new);
    } else {
        if !bz_get_small_k0(s, Tracked(&*h)) {
            return false;
        }
        s.nblock_used = mk(gs(&s.nblock_used) + 1);
    }
    true
}

/// The do-while of decompress.c:545-551.
#[verifier::exec_allows_no_decreases_clause]
pub fn reverse_pointers(s: &DState, l: &mut Loc, Tracked(h): Tracked<&mut Heap>)
    requires
        alloc_ok(*s, *old(h)),
        s.smallDecompress != 0,
        ini(s.origPtr),
        0 <= val(s.origPtr) < old(l).nblock <= old(h).ll16.n,
        0 <= old(l).i < old(l).nblock,
        0 <= old(l).j < old(l).nblock,
        forall|k: int| 0 <= k < old(l).nblock ==> (#[trigger] old(h).ll16.m[k]).is_init(),
        forall|k: int| 0 <= k < old(l).nblock ==> 0 <= #[trigger] ll_val(*old(h), k) < old(l).nblock,
    ensures
        alloc_ok(*s, *final(h)),
        final(l).nblock == old(l).nblock,
        rows_ok(*final(l)) == rows_ok(*old(l)),
        forall|k: int| 0 <= k < final(l).nblock ==> (#[trigger] final(h).ll16.m[k]).is_init(),
        forall|k: int| 0 <= k < final(l).nblock ==> 0 <= #[trigger] ll_val(*final(h), k) < final(l).nblock,
{
    let ghost l0 = *l;
    loop
        invariant
            alloc_ok(*s, *h),
            s.smallDecompress != 0,
            ini(s.origPtr),
            0 <= val(s.origPtr) < l.nblock <= h.ll16.n,
            l.nblock == l0.nblock,
            rows_ok(*l) == rows_ok(l0),
            0 <= l.i < l.nblock,
            0 <= l.j < l.nblock,
            forall|k: int| 0 <= k < l.nblock ==> (#[trigger] h.ll16.m[k]).is_init(),
            forall|k: int| 0 <= k < l.nblock ==> 0 <= #[trigger] ll_val(*h, k) < l.nblock,
    {
        let tmp: i32 = get_ll(s, Tracked(&*h), l.j) as i32;
        set_ll(s, Tracked(h), l.j, l.i);
        l.i = l.j;
        l.j = tmp;
        if !(l.i != gs(&s.origPtr)) {
            break;
        }
    }
}

// ------------------------------------------------------- BZ2_decompress
pub open spec fn save_ok(s: DState) -> bool {
    &&& ini(s.save_i) && ini(s.save_j) && ini(s.save_t) && ini(s.save_alphaSize)
    &&& ini(s.save_nGroups) && ini(s.save_nSelectors) && ini(s.save_EOB)
    &&& ini(s.save_groupNo) && ini(s.save_groupPos) && ini(s.save_nextSym)
    &&& ini(s.save_nblockMAX) && ini(s.save_nblock) && ini(s.save_es) && ini(s.save_N)
    &&& ini(s.save_curr) && ini(s.save_zt) && ini(s.save_zn) && ini(s.save_zvec)
    &&& ini(s.save_zj) && ini(s.save_gSel) && ini(s.save_gMinlen)
    &&& ini(s.save_gLimit) && ini(s.save_gBase) && ini(s.save_gPerm)
}

/// The row of s->limit (s->base, s->perm) that a saved pointer points to.
pub open spec fn row_of(p: *mut i32, b: int) -> i32 {
    if p@.addr == 0 {
        -1i32
    } else if b <= p@.addr && (p@.addr - b) % (ROW as int) == 0 && (p@.addr - b) / (ROW as int) < 6 {
        ((p@.addr - b) / (ROW as int)) as i32
    } else {
        -1i32
    }
}

pub open spec fn saved(sp: *mut DState, s: DState) -> Loc {
    Loc {
        i: val(s.save_i),
        j: val(s.save_j),
        t: val(s.save_t),
        alphaSize: val(s.save_alphaSize),
        nGroups: val(s.save_nGroups),
        nSelectors: val(s.save_nSelectors),
        EOB: val(s.save_EOB),
        groupNo: val(s.save_groupNo),
        groupPos: val(s.save_groupPos),
        nextSym: val(s.save_nextSym),
        nblockMAX: val(s.save_nblockMAX),
        nblock: val(s.save_nblock),
        es: val(s.save_es),
        N: val(s.save_N),
        curr: val(s.save_curr),
        zt: val(s.save_zt),
        zn: val(s.save_zn),
        zvec: val(s.save_zvec),
        zj: val(s.save_zj),
        gSel: val(s.save_gSel),
        gMinlen: val(s.save_gMinlen),
        gLimit: row_of(val(s.save_gLimit), sp.addr() + OFF_LIMIT),
        gBase: row_of(val(s.save_gBase), sp.addr() + OFF_BASE),
        gPerm: row_of(val(s.save_gPerm), sp.addr() + OFF_PERM),
    }
}

/// The statement: the states on which the caller may call BZ2_decompress.
pub open spec fn Inv(sp: *mut DState, s: DState, h: Heap) -> bool {
    &&& heap_own(s, h)
    &&& BZ_X_MAGIC_1 <= s.state <= BZ_X_CCRC_4
    &&& s.state == BZ_X_MAGIC_1 ==> 0 <= s.bsLive <= 32
    &&& s.state != BZ_X_MAGIC_1 ==> save_ok(s) && inv_at(s.state, s, saved(sp, s), h)
}

/// The state BZ2_bzDecompressInit leaves (bzlib.c:509-526); every other
/// field may be uninitialized.
pub open spec fn init_state(sp: *mut DState, s: DState, strm: *mut BzStream) -> bool {
    &&& s.strm == strm
    &&& s.state == BZ_X_MAGIC_1
    &&& s.bsLive == 0
    &&& s.bsBuff == 0
    &&& s.calculatedCombinedCRC == 0
    &&& s.smallDecompress == 0 || s.smallDecompress == 1
    &&& s.ll4 == core::ptr::null_mut::<u8>()
    &&& s.ll16 == core::ptr::null_mut::<u16>()
    &&& s.tt == core::ptr::null_mut::<u32>()
    &&& s.currBlockNo == 0
    &&& 0 <= s.verbosity <= 4
}

pub proof fn lemma_init_inv(sp: *mut DState, s: DState, strm: *mut BzStream, h: Heap)
    requires
        init_state(sp, s, strm),
    ensures
        Inv(sp, s, h),
{
}

/// What the caller passes: DState* s (with its bz_stream) and the bytes of
/// the input chunk (next_in, avail_in).
pub open spec fn dec_pre(sp: *mut DState, p: Perms, inp: Arr<u8>) -> bool {
    &&& p.sp.ptr() == sp
    &&& p.sp.is_init()
    &&& sp.addr() + 64144 < usize::MAX
    &&& p.strmp.ptr() == p.sp.value().strm
    &&& p.strmp.is_init()
    &&& Inv(sp, p.sp.value(), p.h)
    &&& in_ok(p.strmp.value(), inp)
}

/// The fields that unRLE_obuf_to_output_FAST/_SMALL (bzlib.c) may write
/// between BZ_X_OUTPUT and the next call.
pub ghost struct OutF {
    pub tPos: MaybeUninit<u32>,
    pub k0: MaybeUninit<i32>,
    pub nblock_used: MaybeUninit<i32>,
    pub state_out_len: MaybeUninit<i32>,
    pub state_out_ch: MaybeUninit<u8>,
    pub rNToGo: MaybeUninit<i32>,
    pub rTPos: MaybeUninit<i32>,
    pub calculatedBlockCRC: MaybeUninit<u32>,
    pub calculatedCombinedCRC: u32,
}

/// The caller after BZ_X_OUTPUT: it writes the output fields and sets the
/// state to BZ_X_BLKHDR_1 (bzlib.c:BZ2_bzDecompress).
pub open spec fn set_out(s: DState, o: OutF) -> DState {
    DState {
        state: BZ_X_BLKHDR_1,
        tPos: o.tPos,
        k0: o.k0,
        nblock_used: o.nblock_used,
        state_out_len: o.state_out_len,
        state_out_ch: o.state_out_ch,
        rNToGo: o.rNToGo,
        rTPos: o.rTPos,
        calculatedBlockCRC: o.calculatedBlockCRC,
        calculatedCombinedCRC: o.calculatedCombinedCRC,
        ..s
    }
}

/// After BZ_OK: the caller may call again (with any new input), directly or
/// after the output.
pub open spec fn dec_post(sp: *mut DState, p: Perms) -> bool {
    &&& p.sp.ptr() == sp
    &&& p.sp.is_init()
    &&& p.strmp.ptr() == p.sp.value().strm
    &&& p.strmp.is_init()
    &&& {
        ||| (BZ_X_MAGIC_1 <= p.sp.value().state <= BZ_X_CCRC_4 && Inv(sp, p.sp.value(), p.h))
        ||| (p.sp.value().state == BZ_X_OUTPUT
            && ini(p.sp.value().save_nblock)
            && out_ready(p.sp.value(), val(p.sp.value().save_nblock) as int, p.h)
            && forall|o: OutF| #[trigger] Inv(sp, set_out(p.sp.value(), o), p.h))
    }
}

/// The saved row pointer: &(s->limit[r][0]) (or base, perm), NULL for -1.
fn row_ptr(sp: *mut DState, off: usize, r: i32) -> (p: *mut i32)
    requires
        sp.addr() + 64144 < usize::MAX,
        0 < off < 64144 - 6 * ROW,
    ensures
        row_of(p, sp.addr() + off) == if -1 <= r < 6 { r } else { -1i32 },
{
    if r < 0 || r >= 6 {
        core::ptr::null_mut()
    } else {
        let a: usize = sp.addr() + off + (r as usize) * ROW;
        proof {
            assert((a - (sp.addr() + off)) == r * ROW);
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(r as int, ROW as int);
            vstd::arithmetic::div_mod::lemma_div_multiples_vanish(r as int, ROW as int);
        }
        (sp as *mut i32).with_addr(a)
    }
}

fn row_of_exec(p: *mut i32, b: usize) -> (r: i32)
    ensures
        r == row_of(p, b as int),
{
    if p.addr() == 0 {
        -1
    } else if b <= p.addr() && (p.addr() - b) % ROW == 0 && (p.addr() - b) / ROW < 6 {
        ((p.addr() - b) / ROW) as i32
    } else {
        -1
    }
}

pub open spec fn same_non_save(s0: DState, s1: DState) -> bool {
    s1 == (DState {
        save_i: s1.save_i,
        save_j: s1.save_j,
        save_t: s1.save_t,
        save_alphaSize: s1.save_alphaSize,
        save_nGroups: s1.save_nGroups,
        save_nSelectors: s1.save_nSelectors,
        save_EOB: s1.save_EOB,
        save_groupNo: s1.save_groupNo,
        save_groupPos: s1.save_groupPos,
        save_nextSym: s1.save_nextSym,
        save_nblockMAX: s1.save_nblockMAX,
        save_nblock: s1.save_nblock,
        save_es: s1.save_es,
        save_N: s1.save_N,
        save_curr: s1.save_curr,
        save_zt: s1.save_zt,
        save_zn: s1.save_zn,
        save_zvec: s1.save_zvec,
        save_zj: s1.save_zj,
        save_gSel: s1.save_gSel,
        save_gMinlen: s1.save_gMinlen,
        save_gLimit: s1.save_gLimit,
        save_gBase: s1.save_gBase,
        save_gPerm: s1.save_gPerm,
        ..s0
    })
}

fn init_save_area(s: &mut DState, sp: *mut DState)
    requires
        sp.addr() + 64144 < usize::MAX,
    ensures
        same_non_save(*old(s), *final(s)),
        save_ok(*final(s)),
        rows_ok(saved(sp, *final(s))),
{
    s.save_i = mk(0);
    s.save_j = mk(0);
    s.save_t = mk(0);
    s.save_alphaSize = mk(0);
    s.save_nGroups = mk(0);
    s.save_nSelectors = mk(0);
    s.save_EOB = mk(0);
    s.save_groupNo = mk(0);
    s.save_groupPos = mk(0);
    s.save_nextSym = mk(0);
    s.save_nblockMAX = mk(0);
    s.save_nblock = mk(0);
    s.save_es = mk(0);
    s.save_N = mk(0);
    s.save_curr = mk(0);
    s.save_zt = mk(0);
    s.save_zn = mk(0);
    s.save_zvec = mk(0);
    s.save_zj = mk(0);
    s.save_gSel = mk(0);
    s.save_gMinlen = mk(0);
    s.save_gLimit = mk(core::ptr::null_mut());
    s.save_gBase = mk(core::ptr::null_mut());
    s.save_gPerm = mk(core::ptr::null_mut());
}

fn restore_save_area(sp: *mut DState, s: &DState) -> (l: Loc)
    requires
        save_ok(*s),
        sp.addr() + 64144 < usize::MAX,
    ensures
        l == saved(sp, *s),
{
    Loc {
        i: gs(&s.save_i),
        j: gs(&s.save_j),
        t: gs(&s.save_t),
        alphaSize: gs(&s.save_alphaSize),
        nGroups: gs(&s.save_nGroups),
        nSelectors: gs(&s.save_nSelectors),
        EOB: gs(&s.save_EOB),
        groupNo: gs(&s.save_groupNo),
        groupPos: gs(&s.save_groupPos),
        nextSym: gs(&s.save_nextSym),
        nblockMAX: gs(&s.save_nblockMAX),
        nblock: gs(&s.save_nblock),
        es: gs(&s.save_es),
        N: gs(&s.save_N),
        curr: gs(&s.save_curr),
        zt: gs(&s.save_zt),
        zn: gs(&s.save_zn),
        zvec: gs(&s.save_zvec),
        zj: gs(&s.save_zj),
        gSel: gs(&s.save_gSel),
        gMinlen: gs(&s.save_gMinlen),
        gLimit: row_of_exec(gs(&s.save_gLimit), sp.addr() + OFF_LIMIT),
        gBase: row_of_exec(gs(&s.save_gBase), sp.addr() + OFF_BASE),
        gPerm: row_of_exec(gs(&s.save_gPerm), sp.addr() + OFF_PERM),
    }
}

fn store_save_area(sp: *mut DState, s: &mut DState, l: &Loc)
    requires
        sp.addr() + 64144 < usize::MAX,
    ensures
        same_non_save(*old(s), *final(s)),
        save_ok(*final(s)),
        rows_ok(*l) ==> saved(sp, *final(s)) == *l,
{
    s.save_i = mk(l.i);
    s.save_j = mk(l.j);
    s.save_t = mk(l.t);
    s.save_alphaSize = mk(l.alphaSize);
    s.save_nGroups = mk(l.nGroups);
    s.save_nSelectors = mk(l.nSelectors);
    s.save_EOB = mk(l.EOB);
    s.save_groupNo = mk(l.groupNo);
    s.save_groupPos = mk(l.groupPos);
    s.save_nextSym = mk(l.nextSym);
    s.save_nblockMAX = mk(l.nblockMAX);
    s.save_nblock = mk(l.nblock);
    s.save_es = mk(l.es);
    s.save_N = mk(l.N);
    s.save_curr = mk(l.curr);
    s.save_zt = mk(l.zt);
    s.save_zn = mk(l.zn);
    s.save_zvec = mk(l.zvec);
    s.save_zj = mk(l.zj);
    s.save_gSel = mk(l.gSel);
    s.save_gMinlen = mk(l.gMinlen);
    s.save_gLimit = mk(row_ptr(sp, OFF_LIMIT, l.gLimit));
    s.save_gBase = mk(row_ptr(sp, OFF_BASE, l.gBase));
    s.save_gPerm = mk(row_ptr(sp, OFF_PERM, l.gPerm));
}

#[verifier::rlimit(30)]
proof fn lemma_save_frame(sp: *mut DState, s0: DState, s1: DState, l: Loc, h: Heap)
    requires
        same_non_save(s0, s1),
        save_ok(s1),
        ret_ok(s0, l, h),
        rows_ok(l) ==> saved(sp, s1) == l,
    ensures
        (BZ_X_MAGIC_1 <= s1.state <= BZ_X_CCRC_4 && Inv(sp, s1, h))
            || (s1.state == BZ_X_OUTPUT
                && ini(s1.save_nblock)
                && out_ready(s1, val(s1.save_nblock) as int, h)
                && forall|o: OutF| #[trigger] Inv(sp, set_out(s1, o), h)),
{
    if BZ_X_MAGIC_1 <= s0.state <= BZ_X_CCRC_4 && inv_at(s0.state, s0, l, h) {
        assert(rows_ok(l));
        assert(saved(sp, s1) == l);
        assert(dat(s1, h) == dat(s0, h));
        if mtf_list_ok(s0) {
            lemma_mtf_list_frame(s0, s1);
        }
        if forall|t: int| 0 <= t < l.nGroups ==> #[trigger] huff_ok(s0, t, l.alphaSize as int) {
            lemma_huff_frame(s0, s1, l.nGroups as int, l.alphaSize as int);
        }
        assert(inv_at(s1.state, s1, l, h));
    } else {
        assert(s0.state == BZ_X_OUTPUT && inv_at(BZ_X_BLKHDR_1, s0, l, h) && out_ready(s0, l.nblock as int, h));
        assert(rows_ok(l));
        assert(saved(sp, s1) == l);
        assert(val(s1.save_nblock) == l.nblock);
        assert(out_ready(s1, val(s1.save_nblock) as int, h));
        assert forall|o: OutF| #[trigger] Inv(sp, set_out(s1, o), h) by {
            let s2 = set_out(s1, o);
            assert(save_ok(s2));
            assert(saved(sp, s2) == l);
            assert(inv_at(BZ_X_BLKHDR_1, s2, l, h));
        }
    }
}

/// C decompress.c:106-647 (split-permission entry point for callers that hold
/// `PointsTo<DState>`, `PointsTo<BzStream>`, and `Heap` separately).
pub fn BZ2_decompress_split(
    sp: *mut DState,
    Tracked(sp_pt): Tracked<&mut PointsTo<DState>>,
    Tracked(strmp): Tracked<&mut PointsTo<BzStream>>,
    Tracked(h): Tracked<&mut Heap>,
    Tracked(inp): Tracked<&Arr<u8>>,
) -> (ret: i32)
    requires
        old(sp_pt).ptr() == sp,
        old(sp_pt).is_init(),
        sp.addr() + 64144 < usize::MAX,
        old(strmp).ptr() == old(sp_pt).value().strm,
        old(strmp).is_init(),
        Inv(sp, old(sp_pt).value(), *old(h)),
        in_ok(old(strmp).value(), *inp),
    ensures
        final(sp_pt).ptr() == sp,
        final(sp_pt).is_init(),
        final(strmp).ptr() == old(strmp).ptr(),
        final(strmp).is_init(),
        final(sp_pt).value().strm == old(sp_pt).value().strm,
        final(sp_pt).value().smallDecompress == old(sp_pt).value().smallDecompress,
        strm_in_frame(old(strmp).value(), final(strmp).value()),
        in_ok(final(strmp).value(), *inp),
        heap_own(final(sp_pt).value(), *final(h)),
        0 <= final(sp_pt).value().bsLive <= 32,
        bits(final(sp_pt).value(), final(strmp).value()) <= bits(old(sp_pt).value(), old(strmp).value()),
        ret == BZ_OK ==> {
            ||| (BZ_X_MAGIC_1 <= final(sp_pt).value().state <= BZ_X_CCRC_4
                && Inv(sp, final(sp_pt).value(), *final(h)))
            ||| (final(sp_pt).value().state == BZ_X_OUTPUT
                && ini(final(sp_pt).value().save_nblock)
                && out_ready(final(sp_pt).value(), val(final(sp_pt).value().save_nblock) as int, *final(h))
                && forall|o: OutF| #[trigger] Inv(sp, set_out(final(sp_pt).value(), o), *final(h)))
        },
        ret == BZ_OK && final(sp_pt).value().state == BZ_X_OUTPUT ==>
            bits(final(sp_pt).value(), final(strmp).value()) < bits(old(sp_pt).value(), old(strmp).value()),
        ret == BZ_STREAM_END ==>
            final(sp_pt).value().state == BZ_X_IDLE && ini(final(sp_pt).value().storedCombinedCRC),
        ret != BZ_OK && ret != BZ_STREAM_END ==> final(sp_pt).value().state != BZ_X_OUTPUT,
{
    let s: &mut DState = ptr_mut_ref(sp, Tracked(sp_pt));
    // UChar      uc;          (a local of the arms)
    // Int32      retVal;
    // Int32      minLen, maxLen;   (locals of coding_done)
    // bz_stream* strm = s->strm;
    let mut retVal: i32;
    let ghost strm_ptr = s.strm;
    let ghost small_dec = s.smallDecompress;
    let strm: &mut BzStream = ptr_mut_ref(s.strm, Tracked(strmp));
    let ghost ostrm = *strm;
    let ghost obits = bits(*s, *strm);
    // if (s->state == BZ_X_MAGIC_1) {
    //    /*initialise the save area*/
    //    s->save_i           = 0;
    //    ...
    //    s->save_gPerm       = NULL;
    // }
    if s.state == BZ_X_MAGIC_1 {
        init_save_area(s, sp);
    }
    // /*restore from the save area*/
    // i           = s->save_i;
    // ...
    // gLimit      = s->save_gLimit;   (as row indexes: NOTES.md, deviation D2)
    // gBase       = s->save_gBase;
    // gPerm       = s->save_gPerm;
    let mut l = restore_save_area(sp, s);
    // retVal = BZ_OK;
    retVal = BZ_OK;
    // switch (s->state) {
    //    ...
    //    default: AssertH ( False, 4001 );
    // }
    // AssertH ( False, 4002 );
    let mut pc: i32 = s.state;
    if pc < BZ_X_MAGIC_1 || pc > BZ_X_CCRC_4 {
        assert_h_false(4001);
    }
    loop
        invariant_except_break
            BZ_X_MAGIC_1 <= pc <= BZ_X_CCRC_4,
            inv_at(pc, *s, l, *h),
            in_ok(*strm, *inp),
            strm_in_frame(ostrm, *strm),
            0 <= s.bsLive <= 32,
            bits(*s, *strm) <= obits,
            s.strm == strm_ptr,
            s.smallDecompress == small_dec,
            heap_own(*s, *h),
        ensures
            in_ok(*strm, *inp),
            strm_in_frame(ostrm, *strm),
            0 <= s.bsLive <= 32,
            bits(*s, *strm) <= obits,
            s.strm == strm_ptr,
            s.smallDecompress == small_dec,
            heap_own(*s, *h),
            retVal == BZ_OK ==> ret_ok(*s, l, *h),
            retVal == BZ_OK && s.state == BZ_X_OUTPUT ==> bits(*s, *strm) < obits,
            retVal == BZ_STREAM_END ==> s.state == BZ_X_IDLE && ini(s.storedCombinedCRC),
            retVal != BZ_OK && retVal != BZ_STREAM_END ==> s.state != BZ_X_OUTPUT,
        decreases bits(*s, *strm),
    {
        let r = if pc <= BZ_X_ORIGPTR_3 || pc >= BZ_X_ENDHDR_2 {
            arm_hdr(pc, s, strm, &mut l, Tracked(h), Tracked(inp))
        } else if pc <= BZ_X_CODING_3 {
            arm_tab(pc, s, strm, &mut l, Tracked(h), Tracked(inp))
        } else {
            arm_mtf(pc, s, strm, &mut l, Tracked(h), Tracked(inp))
        };
        match r {
            Step::Next(n) => {
                pc = n;
            },
            Step::Ret(v) => {
                retVal = v;
                break;
            },
            Step::Exit(v) => {
                // `return True;` of BZ_GET_FAST / BZ_GET_SMALL: proved unreachable
                assert(false);
                return v;
            },
        }
    }
    // save_state_and_return:
    //
    // s->save_i           = i;
    // ...
    // s->save_gPerm       = gPerm;
    let ghost s_before_save = *s;
    store_save_area(sp, s, &l);
    proof {
        if retVal == BZ_OK {
            lemma_save_frame(sp, s_before_save, *s, l, *h);
        }
    }
    // return retVal;
    retVal
}

/// C decompress.c:106-647
pub fn BZ2_decompress(sp: *mut DState, Tracked(p): Tracked<&mut Perms>, Tracked(inp): Tracked<&Arr<u8>>) -> (ret:
    i32)
    requires
        dec_pre(sp, *old(p), *inp),
    ensures
        final(p).sp.ptr() == sp,
        final(p).sp.is_init(),
        final(p).strmp.ptr() == old(p).strmp.ptr(),
        final(p).strmp.is_init(),
        final(p).sp.value().strm == old(p).sp.value().strm,
        final(p).sp.value().smallDecompress == old(p).sp.value().smallDecompress,
        strm_in_frame(old(p).strmp.value(), final(p).strmp.value()),
        in_ok(final(p).strmp.value(), *inp),
        heap_own(final(p).sp.value(), final(p).h),
        0 <= final(p).sp.value().bsLive <= 32,
        bits(final(p).sp.value(), final(p).strmp.value()) <= bits(old(p).sp.value(), old(p).strmp.value()),
        ret == BZ_OK ==> dec_post(sp, *final(p)),
        ret == BZ_OK && final(p).sp.value().state == BZ_X_OUTPUT ==>
            bits(final(p).sp.value(), final(p).strmp.value()) < bits(old(p).sp.value(), old(p).strmp.value()),
        ret == BZ_STREAM_END ==>
            final(p).sp.value().state == BZ_X_IDLE && ini(final(p).sp.value().storedCombinedCRC),
        ret != BZ_OK && ret != BZ_STREAM_END ==> final(p).sp.value().state != BZ_X_OUTPUT,
{
    BZ2_decompress_split(sp, Tracked(&mut p.sp), Tracked(&mut p.strmp), Tracked(&mut p.h), Tracked(inp))
}

} // verus!
