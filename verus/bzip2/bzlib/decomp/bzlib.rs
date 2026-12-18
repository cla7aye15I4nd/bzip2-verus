// Verified decompression stream layer of bzip2 (bzlib.c:96-102, 493-885).
// Directly calls the already-verified `verus_decompress::decompress::BZ2_decompress`.
use crate::crctable::BZ2_crc32Table;
use core::ffi::c_void;
use core::mem::MaybeUninit;
use bzlib_sys::{bz_block, AllocFn, BzStream, FreeFn, call_bzalloc, call_bzfree};
use verus_common::arr::*;
use verus_decompress::decompress::{
    BZ2_decompress, BZ2_decompress_split, Inv, OutF, alloc_ok, bits, bz_rand_upd_mask, dec_post,
    dec_pre, heap_own, in_ok, init_state, lemma_init_inv, ll_val, out_ready, set_out,
    strm_in_frame,
};
use verus_decompress::types::*;
use vstd::layout::*;
use vstd::prelude::*;
use vstd::raw_ptr::*;

verus! {

broadcast use {
    vstd::raw_ptr::group_raw_ptr_axioms,
    vstd::layout::layout_of_primitives,
    vstd::layout::align_of_u8,
};

// Additional bzlib.h return codes not in verus_decompress::types
pub const BZ_SEQUENCE_ERROR: i32 = -1;
pub const BZ_PARAM_ERROR: i32 = -2;
pub const BZ_CONFIG_ERROR: i32 = -9;

// ------------------------------------------------------------------ specs

/// Decompression state permissions (separate from `PointsTo<BzStream>` so callers
/// such as `verus_bzlib_file` retain ownership of `PointsTo<BzStream>` across
/// Init / Decompress / End, including on error paths).
pub tracked struct DecompPerm {
    pub tracked sp: PointsTo<DState>,
    pub tracked h: Heap,
}

/// Output buffer invariant: `outp` owns the caller's output buffer, and
/// `strm.next_out` points into it with `strm.avail_out` bytes remaining.
pub open spec fn out_ok(strm: BzStream, outp: Arr<u8>) -> bool {
    &&& outp.wf()
    &&& outp.base.addr() + outp.n < usize::MAX
    &&& strm.avail_out <= outp.n
    &&& (strm.next_out as *mut u8) == elem(outp.base, outp.n - strm.avail_out)
}

/// Output buffer initialization and prefix preservation:
/// bytes written in `[out0.n - avail0 .. out1.n - avail1)` are initialized,
/// and previously written bytes `[0 .. out0.n - avail0)` are unchanged.
pub open spec fn out_written(
    out0: Arr<u8>,
    avail0: u32,
    out1: Arr<u8>,
    avail1: u32,
) -> bool {
    let pos0: int = out0.n - avail0;
    let pos1: int = out1.n - avail1;
    &&& out1.base == out0.base
    &&& out1.n == out0.n
    &&& avail1 <= avail0 <= out0.n
    &&& forall|k: int| pos0 <= k < pos1 ==> (#[trigger] out1.m[k]).is_init()
    &&& forall|k: int| 0 <= k < pos0 ==> (#[trigger] out1.m[k]) == out0.m[k]
}

/// Transitivity of `out_written`.
proof fn lemma_out_written_trans(
    out0: Arr<u8>,
    avail0: u32,
    out1: Arr<u8>,
    avail1: u32,
    out2: Arr<u8>,
    avail2: u32,
)
    requires
        out_written(out0, avail0, out1, avail1),
        out_written(out1, avail1, out2, avail2),
    ensures
        out_written(out0, avail0, out2, avail2),
{
    let pos0: int = out0.n - avail0;
    let pos1: int = out1.n - avail1;
    let pos2: int = out2.n - avail2;
    assert forall|k: int| pos0 <= k < pos2 implies (#[trigger] out2.m[k]).is_init() by {
        if k < pos1 {
            assert(out1.m[k].is_init());
            assert(out2.m[k] == out1.m[k]);
        }
    };
    assert forall|k: int| 0 <= k < pos0 implies (#[trigger] out2.m[k]) == out0.m[k] by {
        assert(out1.m[k] == out0.m[k]);
        assert(out2.m[k] == out1.m[k]);
    };
}

/// Only the output-stage fields (matching `OutF` in verus_decompress) changed.
pub open spec fn out_fields_frame(s0: DState, s1: DState) -> bool {
    s1 == (DState {
        tPos: s1.tPos,
        k0: s1.k0,
        nblock_used: s1.nblock_used,
        state_out_len: s1.state_out_len,
        state_out_ch: s1.state_out_ch,
        rNToGo: s1.rNToGo,
        rTPos: s1.rTPos,
        calculatedBlockCRC: s1.calculatedBlockCRC,
        calculatedCombinedCRC: s1.calculatedCombinedCRC,
        ..s0
    })
}

/// Combined 20-bit pointer stored in ll16[k] and ll4[k/2].
pub open spec fn ll_val_spec(h: Heap, k: int) -> u32 {
    let l16 = h.ll16.val(k) as u32;
    let b = h.ll4.val(k / 2) as u32;
    let sh: u32 = if k % 2 == 0 { 0u32 } else { 4u32 };
    let l4 = (b >> sh) & 0xFu32;
    l16 | (l4 << 16u32)
}

/// Precondition for `unRLE_obuf_to_output_FAST` on `DState` and `Heap`.
pub open spec fn fast_out_pre(s: DState, h: Heap) -> bool {
    &&& alloc_ok(s, h)
    &&& s.smallDecompress == 0
    &&& ini(s.blockRandomised)
    &&& ini(s.state_out_len) && 0 <= val(s.state_out_len) <= 259
    &&& ini(s.state_out_ch)
    &&& ini(s.nblock_used) && 0 <= val(s.nblock_used) <= 1_000_000
    &&& ini(s.save_nblock) && 0 <= val(s.save_nblock) <= h.tt.n
    &&& ini(s.k0) && 0 <= val(s.k0) < 256
    &&& ini(s.tPos)
    &&& ini(s.calculatedBlockCRC)
    &&& ini(s.storedBlockCRC)
    &&& (val(s.blockRandomised) != 0 ==> {
        &&& ini(s.rNToGo) && 0 <= val(s.rNToGo)
        &&& ini(s.rTPos) && 0 <= val(s.rTPos) < 512
    })
    &&& (val(s.tPos) < val(s.save_nblock) || val(s.tPos) >= h.tt.n)
    &&& forall|k: int| 0 <= k < val(s.save_nblock) ==> {
        &&& (#[trigger] h.tt.m[k]).is_init()
        &&& (h.tt.m[k].value() >> 8u32) < val(s.save_nblock)
    }
}

/// Precondition for `unRLE_obuf_to_output_SMALL` on `DState` and `Heap`.
pub open spec fn small_out_pre(s: DState, h: Heap) -> bool {
    &&& alloc_ok(s, h)
    &&& s.smallDecompress != 0
    &&& ini(s.blockRandomised)
    &&& ini(s.state_out_len) && 0 <= val(s.state_out_len) <= 259
    &&& ini(s.state_out_ch)
    &&& ini(s.nblock_used) && 0 <= val(s.nblock_used) <= 1_000_000
    &&& ini(s.save_nblock) && 0 <= val(s.save_nblock) <= h.ll16.n
    &&& ini(s.k0) && 0 <= val(s.k0) < 256
    &&& ini(s.tPos)
    &&& ini(s.calculatedBlockCRC)
    &&& ini(s.storedBlockCRC)
    &&& (val(s.blockRandomised) != 0 ==> {
        &&& ini(s.rNToGo) && 0 <= val(s.rNToGo)
        &&& ini(s.rTPos) && 0 <= val(s.rTPos) < 512
    })
    &&& forall|k: int| 0 <= k < 257 ==> ini(#[trigger] s.cftab[k])
    &&& (val(s.tPos) < val(s.save_nblock) || val(s.tPos) >= h.ll16.n)
    &&& forall|k: int| 0 <= k < val(s.save_nblock) ==> {
        &&& (#[trigger] h.ll16.m[k]).is_init()
        &&& ll_val_spec(h, k) < val(s.save_nblock)
    }
}

/// Combined output-state precondition (either FAST or SMALL).
pub open spec fn out_state_pre(sp: *mut DState, s: DState, h: Heap) -> bool {
    &&& (forall|o: OutF| #[trigger] Inv(sp, set_out(s, o), h))
    &&& if s.smallDecompress != 0 {
        small_out_pre(s, h)
    } else {
        fast_out_pre(s, h)
    }
}

/// Heap ownership precondition for `BZ2_bzDecompressEnd`.
pub open spec fn end_heap_ok(s: DState, h: Heap) -> bool {
    heap_own(s, h)
}

/// Ownership and structural validity of an initialized decompression stream
/// (always sufficient to call `BZ2_bzDecompressEnd`).
pub open spec fn decomp_state_ok(strm: *mut BzStream, strmp: PointsTo<BzStream>, dp: DecompPerm) -> bool {
    let sp = strmp.value().state as *mut DState;
    &&& strmp.ptr() == strm
    &&& strmp.is_init()
    &&& strmp.value().state@.addr != 0
    &&& dp.sp.ptr() == sp
    &&& dp.sp.is_init()
    &&& bz_block(sp as *mut u8, size_of::<DState>() as int)
    &&& sp.addr() + 64144 < usize::MAX
    &&& dp.sp.value().strm == strm
    &&& end_heap_ok(dp.sp.value(), dp.h)
}

/// Active decompression invariant (preserved by `BZ2_bzDecompressInit` and by
/// `BZ2_bzDecompress` on `BZ_OK` / `BZ_STREAM_END`, allowing repeated calls).
pub open spec fn decomp_inv(strm: *mut BzStream, strmp: PointsTo<BzStream>, dp: DecompPerm) -> bool {
    let sp = strmp.value().state as *mut DState;
    let s = dp.sp.value();
    &&& decomp_state_ok(strm, strmp, dp)
    &&& (s.state == BZ_X_IDLE || s.state == BZ_X_OUTPUT || (BZ_X_MAGIC_1 <= s.state <= BZ_X_CCRC_4))
    &&& (s.state == BZ_X_OUTPUT ==> out_state_pre(sp, s, dp.h))
    &&& (s.state >= BZ_X_MAGIC_1 ==> Inv(sp, s, dp.h))
}

proof fn lemma_out_ready_to_pre(s: DState, h: Heap)
    requires
        ini(s.save_nblock),
        out_ready(s, val(s.save_nblock) as int, h),
    ensures
        s.smallDecompress != 0 ==> small_out_pre(s, h),
        s.smallDecompress == 0 ==> fast_out_pre(s, h),
{
    if s.smallDecompress != 0 {
        assert forall|k: int| 0 <= k < val(s.save_nblock) implies {
            &&& (#[trigger] h.ll16.m[k]).is_init()
            &&& ll_val_spec(h, k) < val(s.save_nblock)
        } by {
            assert(0 <= ll_val(h, k) < val(s.save_nblock));
            assert(ll_val_spec(h, k) as int == ll_val(h, k));
        };
    }
}

proof fn lemma_out_state_bslive(sp: *mut DState, s: DState, h: Heap)
    requires
        out_state_pre(sp, s, h),
    ensures
        0 <= s.bsLive <= 32,
{
    let o = OutF {
        tPos: s.tPos,
        k0: s.k0,
        nblock_used: s.nblock_used,
        state_out_len: s.state_out_len,
        state_out_ch: s.state_out_ch,
        rNToGo: s.rNToGo,
        rTPos: s.rTPos,
        calculatedBlockCRC: s.calculatedBlockCRC,
        calculatedCombinedCRC: s.calculatedCombinedCRC,
    };
    assert(Inv(sp, set_out(s, o), h));
}

// ------------------------------------------------------------------ helpers

#[inline(always)]
fn crc_update(crc: u32, ch: u8) -> (r: u32) {
    let idx: u32 = (crc >> 24u32) ^ (ch as u32);
    assert(idx < 256u32) by (bit_vector)
        requires
            idx == (crc >> 24u32) ^ (ch as u32),
            (ch as u32) < 256u32,
    ;
    (crc << 8u32) ^ BZ2_crc32Table[idx as usize]
}

#[inline(always)]
fn write_out_ptr(
    next_out: &mut *mut i8,
    avail_out: &mut u32,
    ch: u8,
    Tracked(outp): Tracked<&mut Arr<u8>>,
)
    requires
        old(outp).wf(),
        old(outp).base.addr() + old(outp).n < usize::MAX,
        *old(avail_out) <= old(outp).n,
        (*old(next_out) as *mut u8) == elem(old(outp).base, old(outp).n - *old(avail_out)),
        *old(avail_out) > 0,
    ensures
        final(outp).wf(),
        final(outp).base == old(outp).base,
        final(outp).n == old(outp).n,
        *final(avail_out) == *old(avail_out) - 1,
        (*final(next_out) as *mut u8) == elem(final(outp).base, final(outp).n - *final(avail_out)),
        out_written(*old(outp), *old(avail_out), *final(outp), *final(avail_out)),
{
    let ghost idx: int = (outp.n - *avail_out) as int;
    let p: *mut u8 = *next_out as *mut u8;
    ptr_mut_write(p, Tracked(outp.m.tracked_borrow_mut(idx)), ch);
    *next_out = (*next_out).with_addr((*next_out).addr() + 1);
    *avail_out = *avail_out - 1;
}

#[inline(always)]
fn write_out_byte(strm: &mut BzStream, ch: u8, Tracked(outp): Tracked<&mut Arr<u8>>)
    requires
        out_ok(*old(strm), *old(outp)),
        old(strm).avail_out > 0,
    ensures
        out_ok(*final(strm), *final(outp)),
        final(outp).base == old(outp).base,
        final(outp).n == old(outp).n,
        final(strm).avail_out == old(strm).avail_out - 1,
        out_written(*old(outp), old(strm).avail_out, *final(outp), final(strm).avail_out),
        *final(strm) == (BzStream {
            next_out: final(strm).next_out,
            avail_out: final(strm).avail_out,
            ..*old(strm)
        }),
{
    let ghost idx: int = (outp.n - strm.avail_out) as int;
    let p: *mut u8 = strm.next_out as *mut u8;
    ptr_mut_write(p, Tracked(outp.m.tracked_borrow_mut(idx)), ch);
    strm.next_out = strm.next_out.with_addr(strm.next_out.addr() + 1);
    strm.avail_out = strm.avail_out - 1;
}

#[inline(always)]
fn get_ll_small(s: &DState, Tracked(h): Tracked<&Heap>, i: u32) -> (r: u32)
    requires
        alloc_ok(*s, *h),
        s.smallDecompress != 0,
        i < h.ll16.n,
        h.ll16.m[i as int].is_init(),
    ensures
        r == ll_val_spec(*h, i as int),
{
    let k: usize = (i >> 1u32) as usize;
    assert(k == i / 2) by (bit_vector)
        requires
            k == (i >> 1u32),
    ;
    let sh: u32 = (i << 2u32) & 0x4u32;
    assert(sh == (if (i as int) % 2 == 0 { 0u32 } else { 4u32 })) by (bit_vector)
        requires
            sh == (i << 2u32) & 0x4u32,
    ;
    let b: u32 = rd(s.ll4, k, Tracked(&h.ll4)) as u32;
    let l4: u32 = (b >> sh) & 0xFu32;
    let l16: u32 = rd(s.ll16, i as usize, Tracked(&h.ll16)) as u32;
    l16 | (l4 << 16u32)
}

#[inline(always)]
fn bz_get_fast_step(
    tPos: &mut u32,
    tt: *mut u32,
    blockSize100k: i32,
    save_nblock: i32,
    Tracked(h): Tracked<&Heap>,
) -> (res: Option<u8>)
    requires
        1 <= blockSize100k <= 9,
        h.tt.wf(),
        h.tt.base == tt,
        h.tt.n == blockSize100k * 100000,
        0 <= save_nblock <= h.tt.n,
        *old(tPos) < save_nblock || *old(tPos) >= h.tt.n,
        forall|k: int| 0 <= k < save_nblock ==> {
            &&& (#[trigger] h.tt.m[k]).is_init()
            &&& (h.tt.m[k].value() >> 8u32) < save_nblock
        },
    ensures
        match res {
            None => *final(tPos) == *old(tPos),
            Some(_) => *final(tPos) < save_nblock,
        },
{
    let limit: u32 = 100000u32 * (blockSize100k as u32);
    if *tPos >= limit {
        return None;
    }
    let v: u32 = rd(tt, *tPos as usize, Tracked(&h.tt));
    let c: u8 = (v & 0xffu32) as u8;
    *tPos = v >> 8u32;
    Some(c)
}

#[inline(always)]
fn bz_get_small_step(s: &mut DState, Tracked(h): Tracked<&Heap>) -> (res: Option<u8>)
    requires
        small_out_pre(*old(s), *h),
    ensures
        *final(s) == (DState { tPos: final(s).tPos, ..*old(s) }),
        match res {
            None => *final(s) == *old(s),
            Some(_) => {
                &&& small_out_pre(*final(s), *h)
                &&& val(final(s).tPos) < val(final(s).save_nblock)
            },
        },
{
    let limit: u32 = 100000u32 * (gs(&s.blockSize100k) as u32);
    let tp: u32 = gs(&s.tPos);
    if tp >= limit {
        return None;
    }
    let c: u8 = BZ2_indexIntoF(tp as i32, &s.cftab) as u8;
    let next_tp: u32 = get_ll_small(s, Tracked(h), tp);
    s.tPos = mk(next_tp);
    Some(c)
}

// ------------------------------------------------------------------ bz_config_ok

/// C bzlib.c:96-102
pub fn bz_config_ok() -> (r: i32)
    ensures
        r == 1,
{
    if core::mem::size_of::<i32>() != 4 {
        return 0;
    }
    if core::mem::size_of::<i16>() != 2 {
        return 0;
    }
    if core::mem::size_of::<i8>() != 1 {
        return 0;
    }
    1
}

// ------------------------------------------------------------------ BZ2_bzDecompressInit

/// C bzlib.c:493-529
pub fn BZ2_bzDecompressInit(
    strm: *mut BzStream,
    verbosity: i32,
    small: i32,
    Tracked(strmp_opt): Tracked<&mut Option<PointsTo<BzStream>>>,
) -> (r: (i32, Tracked<Option<DecompPerm>>))
    requires
        strm@.addr != 0 ==> old(strmp_opt).is_some()
            && old(strmp_opt).unwrap().ptr() == strm
            && old(strmp_opt).unwrap().is_init(),
    ensures
        strm@.addr == 0 ==> *final(strmp_opt) == *old(strmp_opt),
        strm@.addr != 0 ==> {
            &&& final(strmp_opt).is_some()
            &&& final(strmp_opt).unwrap().ptr() == strm
            &&& final(strmp_opt).unwrap().is_init()
        },
        r.0 == BZ_OK ==> {
            &&& strm@.addr != 0
            &&& r.1@.is_some()
            &&& {
                let strmp = final(strmp_opt).unwrap();
                let dp = r.1@.unwrap();
                let sp = strmp.value().state as *mut DState;
                &&& init_state(sp, dp.sp.value(), strm)
                &&& decomp_inv(strm, strmp, dp)
            }
        },
        r.0 != BZ_OK ==> r.1@.is_none(),
{
    if bz_config_ok() == 0 {
        return (BZ_CONFIG_ERROR, Tracked(None));
    }
    if strm.addr() == 0 {
        return (BZ_PARAM_ERROR, Tracked(None));
    }
    if small != 0 && small != 1 {
        return (BZ_PARAM_ERROR, Tracked(None));
    }
    if verbosity < 0 || verbosity > 4 {
        return (BZ_PARAM_ERROR, Tracked(None));
    }

    let tracked strmp: &mut PointsTo<BzStream> = strmp_opt.tracked_borrow_mut();
    let strm_ref: &mut BzStream = ptr_mut_ref(strm, Tracked(strmp));

    if strm_ref.bzalloc.is_null() {
        strm_ref.bzalloc = AllocFn::default_alloc();
    }
    if strm_ref.bzfree.is_null() {
        strm_ref.bzfree = FreeFn::default_free();
    }

    let sz: usize = core::mem::size_of::<DState>();
    let al: usize = core::mem::align_of::<DState>();
    if sz != 64144 || al != 8 {
        return (BZ_CONFIG_ERROR, Tracked(None));
    }
    let (raw_ptr, Tracked(raw)) = call_bzalloc(strm_ref, sz as i32);
    if raw_ptr.addr() == 0 {
        return (BZ_MEM_ERROR, Tracked(None));
    }

    let sp: *mut DState = raw_ptr as *mut DState;
    let tracked mut sp_pt: PointsTo<DState> = raw.into_typed::<DState>(raw_ptr.addr());
    let init_val = DState {
        strm,
        state: BZ_X_MAGIC_1,
        state_out_ch: MaybeUninit::uninit(),
        state_out_len: MaybeUninit::uninit(),
        blockRandomised: MaybeUninit::uninit(),
        rNToGo: MaybeUninit::uninit(),
        rTPos: MaybeUninit::uninit(),
        bsBuff: 0,
        bsLive: 0,
        blockSize100k: MaybeUninit::uninit(),
        smallDecompress: small as u8,
        currBlockNo: 0,
        verbosity,
        origPtr: MaybeUninit::uninit(),
        tPos: MaybeUninit::uninit(),
        k0: MaybeUninit::uninit(),
        unzftab: [MaybeUninit::uninit(); 256],
        nblock_used: MaybeUninit::uninit(),
        cftab: [MaybeUninit::uninit(); 257],
        cftabCopy: [MaybeUninit::uninit(); 257],
        tt: core::ptr::null_mut(),
        ll16: core::ptr::null_mut(),
        ll4: core::ptr::null_mut(),
        storedBlockCRC: MaybeUninit::uninit(),
        storedCombinedCRC: MaybeUninit::uninit(),
        calculatedBlockCRC: MaybeUninit::uninit(),
        calculatedCombinedCRC: 0,
        nInUse: MaybeUninit::uninit(),
        inUse: [MaybeUninit::uninit(); 256],
        inUse16: [MaybeUninit::uninit(); 16],
        seqToUnseq: [MaybeUninit::uninit(); 256],
        mtfa: [MaybeUninit::uninit(); 4096],
        mtfbase: [MaybeUninit::uninit(); 16],
        selector: [MaybeUninit::uninit(); 18002],
        selectorMtf: [MaybeUninit::uninit(); 18002],
        len: [[MaybeUninit::uninit(); 258]; 6],
        limit: [[MaybeUninit::uninit(); 258]; 6],
        base: [[MaybeUninit::uninit(); 258]; 6],
        perm: [[MaybeUninit::uninit(); 258]; 6],
        minLens: [MaybeUninit::uninit(); 6],
        save_i: MaybeUninit::uninit(),
        save_j: MaybeUninit::uninit(),
        save_t: MaybeUninit::uninit(),
        save_alphaSize: MaybeUninit::uninit(),
        save_nGroups: MaybeUninit::uninit(),
        save_nSelectors: MaybeUninit::uninit(),
        save_EOB: MaybeUninit::uninit(),
        save_groupNo: MaybeUninit::uninit(),
        save_groupPos: MaybeUninit::uninit(),
        save_nextSym: MaybeUninit::uninit(),
        save_nblockMAX: MaybeUninit::uninit(),
        save_nblock: MaybeUninit::uninit(),
        save_es: MaybeUninit::uninit(),
        save_N: MaybeUninit::uninit(),
        save_curr: MaybeUninit::uninit(),
        save_zt: MaybeUninit::uninit(),
        save_zn: MaybeUninit::uninit(),
        save_zvec: MaybeUninit::uninit(),
        save_zj: MaybeUninit::uninit(),
        save_gSel: MaybeUninit::uninit(),
        save_gMinlen: MaybeUninit::uninit(),
        save_gLimit: MaybeUninit::uninit(),
        save_gBase: MaybeUninit::uninit(),
        save_gPerm: MaybeUninit::uninit(),
    };
    ptr_mut_write(sp, Tracked(&mut sp_pt), init_val);

    strm_ref.state = sp as *mut c_void;
    strm_ref.total_in_lo32 = 0;
    strm_ref.total_in_hi32 = 0;
    strm_ref.total_out_lo32 = 0;
    strm_ref.total_out_hi32 = 0;

    let tracked h = Heap {
        tt: Arr { m: Map::tracked_empty(), base: core::ptr::null_mut(), n: 0 },
        ll16: Arr { m: Map::tracked_empty(), base: core::ptr::null_mut(), n: 0 },
        ll4: Arr { m: Map::tracked_empty(), base: core::ptr::null_mut(), n: 0 },
    };
    proof {
        lemma_init_inv(sp, sp_pt.value(), strm, h);
    }
    let tracked dp = DecompPerm { sp: sp_pt, h };
    (BZ_OK, Tracked(Some(dp)))
}

// ------------------------------------------------------------------ BZ2_indexIntoF

/// C bzlib.c:694-706
pub fn BZ2_indexIntoF(indx: i32, cftab: &[MaybeUninit<i32>; 257]) -> (r: i32)
    requires
        forall|k: int| 0 <= k < 257 ==> ini(#[trigger] cftab[k]),
    ensures
        0 <= r < 256,
{
    let mut nb: i32 = 0;
    let mut na: i32 = 256;
    loop
        invariant_except_break
            na - nb >= 2,
        invariant
            0 <= nb < na <= 256,
            forall|k: int| 0 <= k < 257 ==> ini(#[trigger] cftab[k]),
        decreases na - nb,
    {
        let sum: i32 = nb + na;
        let mid: i32 = sum >> 1;
        assert(nb < mid < na) by (bit_vector)
            requires
                0 <= nb < na <= 256,
                na - nb >= 2,
                sum == nb + na,
                mid == sum >> 1,
        ;
        if indx >= ga(cftab, mid as usize) {
            nb = mid;
        } else {
            na = mid;
        }
        if na - nb == 1 {
            break;
        }
    }
    nb
}

// ------------------------------------------------------------------ unRLE_obuf_to_output_FAST

/// C bzlib.c:537-689
#[verifier::rlimit(40)]
pub fn unRLE_obuf_to_output_FAST(
    s: &mut DState,
    strm: &mut BzStream,
    Tracked(h): Tracked<&Heap>,
    Tracked(outp): Tracked<&mut Arr<u8>>,
) -> (corrupt: u8)
    requires
        fast_out_pre(*old(s), *h),
        out_ok(*old(strm), *old(outp)),
    ensures
        out_fields_frame(*old(s), *final(s)),
        out_ok(*final(strm), *final(outp)),
        out_written(*old(outp), old(strm).avail_out, *final(outp), final(strm).avail_out),
        final(outp).base == old(outp).base,
        final(outp).n == old(outp).n,
        final(strm).next_in == old(strm).next_in,
        final(strm).avail_in == old(strm).avail_in,
        final(strm).state == old(strm).state,
        final(strm).bzalloc == old(strm).bzalloc,
        final(strm).bzfree == old(strm).bzfree,
        final(strm).opaque == old(strm).opaque,
        corrupt == False ==> fast_out_pre(*final(s), *h),
{
    let ghost s0 = *s;
    let mut k1: u8;

    if gs(&s.blockRandomised) != 0 {
        let save_nblock_pp: i32 = gs(&s.save_nblock) + 1;
        loop
            invariant
                out_fields_frame(*old(s), *s),
                fast_out_pre(*s, *h),
                val(s.blockRandomised) != 0,
                save_nblock_pp == val(s.save_nblock) + 1,
                out_ok(*strm, *outp),
                out_written(*old(outp), old(strm).avail_out, *outp, strm.avail_out),
                outp.base == old(outp).base,
                outp.n == old(outp).n,
                strm.next_in == old(strm).next_in,
                strm.avail_in == old(strm).avail_in,
                strm.state == old(strm).state,
                strm.bzalloc == old(strm).bzalloc,
                strm.bzfree == old(strm).bzfree,
                strm.opaque == old(strm).opaque,
            decreases if val(s.nblock_used) <= save_nblock_pp + 4 {
                (save_nblock_pp + 4 - val(s.nblock_used)) as int
            } else {
                0int
            },
        {
            // try to finish existing run
            loop
                invariant
                    out_fields_frame(*old(s), *s),
                    fast_out_pre(*s, *h),
                    val(s.blockRandomised) != 0,
                    save_nblock_pp == val(s.save_nblock) + 1,
                    out_ok(*strm, *outp),
                    out_written(*old(outp), old(strm).avail_out, *outp, strm.avail_out),
                    outp.base == old(outp).base,
                    outp.n == old(outp).n,
                    strm.next_in == old(strm).next_in,
                    strm.avail_in == old(strm).avail_in,
                    strm.state == old(strm).state,
                    strm.bzalloc == old(strm).bzalloc,
                    strm.bzfree == old(strm).bzfree,
                    strm.opaque == old(strm).opaque,
                decreases val(s.state_out_len) as int,
            {
                if strm.avail_out == 0 {
                    return False;
                }
                let sol = gs(&s.state_out_len);
                if sol == 0 {
                    break;
                }
                let ch = gs(&s.state_out_ch);
                let ghost out_prev = *outp;
                let ghost avail_prev = strm.avail_out;
                write_out_byte(strm, ch, Tracked(outp));
                proof {
                    lemma_out_written_trans(*old(outp), old(strm).avail_out, out_prev, avail_prev, *outp, strm.avail_out);
                }
                s.calculatedBlockCRC = mk(crc_update(gs(&s.calculatedBlockCRC), ch));
                s.state_out_len = mk(sol - 1);
                strm.total_out_lo32 = strm.total_out_lo32.wrapping_add(1);
                if strm.total_out_lo32 == 0 {
                    strm.total_out_hi32 = strm.total_out_hi32.wrapping_add(1);
                }
            }

            // can a new run be started?
            let nbu0 = gs(&s.nblock_used);
            if nbu0 == save_nblock_pp {
                return False;
            }
            // Only caused by corrupt data stream?
            if nbu0 > save_nblock_pp {
                return True;
            }

            let bs = gs(&s.blockSize100k);
            let snb = gs(&s.save_nblock);
            let tt = s.tt;

            s.state_out_len = mk(1);
            s.state_out_ch = mk(gs(&s.k0) as u8);
            let mut tp = gs(&s.tPos);
            match bz_get_fast_step(&mut tp, tt, bs, snb, Tracked(h)) {
                Some(c) => {
                    s.tPos = mk(tp);
                    k1 = c;
                },
                None => return True,
            }
            bz_rand_upd_mask(s);
            let rmask: u8 = if gs(&s.rNToGo) == 1 { 1 } else { 0 };
            k1 = k1 ^ rmask;
            s.nblock_used = mk(gs(&s.nblock_used) + 1);
            if gs(&s.nblock_used) == save_nblock_pp {
                continue;
            }
            if (k1 as i32) != gs(&s.k0) {
                s.k0 = mk(k1 as i32);
                continue;
            }

            s.state_out_len = mk(2);
            let mut tp = gs(&s.tPos);
            match bz_get_fast_step(&mut tp, tt, bs, snb, Tracked(h)) {
                Some(c) => {
                    s.tPos = mk(tp);
                    k1 = c;
                },
                None => return True,
            }
            bz_rand_upd_mask(s);
            let rmask: u8 = if gs(&s.rNToGo) == 1 { 1 } else { 0 };
            k1 = k1 ^ rmask;
            s.nblock_used = mk(gs(&s.nblock_used) + 1);
            if gs(&s.nblock_used) == save_nblock_pp {
                continue;
            }
            if (k1 as i32) != gs(&s.k0) {
                s.k0 = mk(k1 as i32);
                continue;
            }

            s.state_out_len = mk(3);
            let mut tp = gs(&s.tPos);
            match bz_get_fast_step(&mut tp, tt, bs, snb, Tracked(h)) {
                Some(c) => {
                    s.tPos = mk(tp);
                    k1 = c;
                },
                None => return True,
            }
            bz_rand_upd_mask(s);
            let rmask: u8 = if gs(&s.rNToGo) == 1 { 1 } else { 0 };
            k1 = k1 ^ rmask;
            s.nblock_used = mk(gs(&s.nblock_used) + 1);
            if gs(&s.nblock_used) == save_nblock_pp {
                continue;
            }
            if (k1 as i32) != gs(&s.k0) {
                s.k0 = mk(k1 as i32);
                continue;
            }

            let mut tp = gs(&s.tPos);
            match bz_get_fast_step(&mut tp, tt, bs, snb, Tracked(h)) {
                Some(c) => {
                    s.tPos = mk(tp);
                    k1 = c;
                },
                None => return True,
            }
            bz_rand_upd_mask(s);
            let rmask: u8 = if gs(&s.rNToGo) == 1 { 1 } else { 0 };
            k1 = k1 ^ rmask;
            s.nblock_used = mk(gs(&s.nblock_used) + 1);
            s.state_out_len = mk((k1 as i32) + 4);

            let mut tp = gs(&s.tPos);
            let k0_byte: u8 = match bz_get_fast_step(&mut tp, tt, bs, snb, Tracked(h)) {
                Some(c) => {
                    s.tPos = mk(tp);
                    c
                },
                None => return True,
            };
            bz_rand_upd_mask(s);
            let rmask: u8 = if gs(&s.rNToGo) == 1 { 1 } else { 0 };
            s.k0 = mk((k0_byte ^ rmask) as i32);
            s.nblock_used = mk(gs(&s.nblock_used) + 1);
        }
    } else {
        // restore
        let mut c_calculatedBlockCRC: u32 = gs(&s.calculatedBlockCRC);
        let mut c_state_out_ch: u8 = gs(&s.state_out_ch);
        let mut c_state_out_len: i32 = gs(&s.state_out_len);
        let mut c_nblock_used: i32 = gs(&s.nblock_used);
        let mut c_k0: i32 = gs(&s.k0);
        let c_tt: *mut u32 = s.tt;
        let mut c_tPos: u32 = gs(&s.tPos);
        let mut cs_next_out: *mut i8 = strm.next_out;
        let mut cs_avail_out: u32 = strm.avail_out;
        let ro_blockSize100k: i32 = gs(&s.blockSize100k);
        let snb: i32 = gs(&s.save_nblock);
        // end restore

        let avail_out_INIT: u32 = cs_avail_out;
        let s_save_nblockPP: i32 = snb + 1;

        loop
            invariant
                *s == *old(s),
                *strm == *old(strm),
                fast_out_pre(*s, *h),
                val(s.blockRandomised) == 0,
                c_tt == s.tt,
                ro_blockSize100k == val(s.blockSize100k),
                snb == val(s.save_nblock),
                s_save_nblockPP == snb + 1,
                0 <= c_state_out_len <= 259,
                0 <= c_nblock_used <= 1_000_000,
                0 <= c_k0 < 256,
                c_tPos < snb || c_tPos >= h.tt.n,
                outp.wf(),
                outp.base == old(outp).base,
                outp.n == old(outp).n,
                outp.base.addr() + outp.n < usize::MAX,
                cs_avail_out <= avail_out_INIT,
                avail_out_INIT == old(strm).avail_out,
                avail_out_INIT <= outp.n,
                (cs_next_out as *mut u8) == elem(outp.base, outp.n - cs_avail_out),
                out_written(*old(outp), avail_out_INIT, *outp, cs_avail_out),
                out_ok(*strm, *outp),
            decreases if c_nblock_used <= s_save_nblockPP + 4 {
                (s_save_nblockPP + 4 - c_nblock_used) as int
            } else {
                0int
            },
        {
            // try to finish existing run
            if c_state_out_len > 0 {
                let mut hit_zero_avail = false;
                loop
                    invariant
                        *s == *old(s),
                        *strm == *old(strm),
                        1 <= c_state_out_len <= 259,
                        outp.wf(),
                        outp.base == old(outp).base,
                        outp.n == old(outp).n,
                        outp.base.addr() + outp.n < usize::MAX,
                        cs_avail_out <= avail_out_INIT,
                        avail_out_INIT <= outp.n,
                        (cs_next_out as *mut u8) == elem(outp.base, outp.n - cs_avail_out),
                        out_written(*old(outp), avail_out_INIT, *outp, cs_avail_out),
                        out_ok(*strm, *outp),
                    decreases c_state_out_len as int,
                {
                    if cs_avail_out == 0 {
                        hit_zero_avail = true;
                        break;
                    }
                    if c_state_out_len == 1 {
                        break;
                    }
                    let ghost out_prev = *outp;
                    let ghost avail_prev = cs_avail_out;
                    write_out_ptr(&mut cs_next_out, &mut cs_avail_out, c_state_out_ch, Tracked(outp));
                    proof {
                        lemma_out_written_trans(*old(outp), avail_out_INIT, out_prev, avail_prev, *outp, cs_avail_out);
                    }
                    c_calculatedBlockCRC = crc_update(c_calculatedBlockCRC, c_state_out_ch);
                    c_state_out_len = c_state_out_len - 1;
                }
                if hit_zero_avail {
                    break;
                }
                // s_state_out_len_eq_one:
                if cs_avail_out == 0 {
                    c_state_out_len = 1;
                    break;
                }
                let ghost out_prev = *outp;
                let ghost avail_prev = cs_avail_out;
                write_out_ptr(&mut cs_next_out, &mut cs_avail_out, c_state_out_ch, Tracked(outp));
                proof {
                    lemma_out_written_trans(*old(outp), avail_out_INIT, out_prev, avail_prev, *outp, cs_avail_out);
                }
                c_calculatedBlockCRC = crc_update(c_calculatedBlockCRC, c_state_out_ch);
            }

            // Only caused by corrupt data stream?
            if c_nblock_used > s_save_nblockPP {
                return True;
            }

            // can a new run be started?
            if c_nblock_used == s_save_nblockPP {
                c_state_out_len = 0;
                break;
            }

            c_state_out_ch = c_k0 as u8;
            match bz_get_fast_step(&mut c_tPos, c_tt, ro_blockSize100k, snb, Tracked(h)) {
                Some(c) => k1 = c,
                None => return True,
            }
            c_nblock_used = c_nblock_used + 1;
            if (k1 as i32) != c_k0 {
                c_k0 = k1 as i32;
                c_state_out_len = 1;
                continue;
            }
            if c_nblock_used == s_save_nblockPP {
                c_state_out_len = 1;
                continue;
            }

            c_state_out_len = 2;
            match bz_get_fast_step(&mut c_tPos, c_tt, ro_blockSize100k, snb, Tracked(h)) {
                Some(c) => k1 = c,
                None => return True,
            }
            c_nblock_used = c_nblock_used + 1;
            if c_nblock_used == s_save_nblockPP {
                continue;
            }
            if (k1 as i32) != c_k0 {
                c_k0 = k1 as i32;
                continue;
            }

            c_state_out_len = 3;
            match bz_get_fast_step(&mut c_tPos, c_tt, ro_blockSize100k, snb, Tracked(h)) {
                Some(c) => k1 = c,
                None => return True,
            }
            c_nblock_used = c_nblock_used + 1;
            if c_nblock_used == s_save_nblockPP {
                continue;
            }
            if (k1 as i32) != c_k0 {
                c_k0 = k1 as i32;
                continue;
            }

            match bz_get_fast_step(&mut c_tPos, c_tt, ro_blockSize100k, snb, Tracked(h)) {
                Some(c) => k1 = c,
                None => return True,
            }
            c_nblock_used = c_nblock_used + 1;
            c_state_out_len = (k1 as i32) + 4;
            match bz_get_fast_step(&mut c_tPos, c_tt, ro_blockSize100k, snb, Tracked(h)) {
                Some(c) => c_k0 = c as i32,
                None => return True,
            }
            c_nblock_used = c_nblock_used + 1;
        }

        // return_notr:
        let total_out_lo32_old: u32 = strm.total_out_lo32;
        strm.total_out_lo32 = strm.total_out_lo32.wrapping_add(avail_out_INIT - cs_avail_out);
        if strm.total_out_lo32 < total_out_lo32_old {
            strm.total_out_hi32 = strm.total_out_hi32.wrapping_add(1);
        }

        // save
        s.calculatedBlockCRC = mk(c_calculatedBlockCRC);
        s.state_out_ch = mk(c_state_out_ch);
        s.state_out_len = mk(c_state_out_len);
        s.nblock_used = mk(c_nblock_used);
        s.k0 = mk(c_k0);
        s.tPos = mk(c_tPos);
        strm.next_out = cs_next_out;
        strm.avail_out = cs_avail_out;
        // end save
    }
    False
}

// ------------------------------------------------------------------ unRLE_obuf_to_output_SMALL

/// C bzlib.c:713-813
#[verifier::rlimit(40)]
pub fn unRLE_obuf_to_output_SMALL(
    s: &mut DState,
    strm: &mut BzStream,
    Tracked(h): Tracked<&Heap>,
    Tracked(outp): Tracked<&mut Arr<u8>>,
) -> (corrupt: u8)
    requires
        small_out_pre(*old(s), *h),
        out_ok(*old(strm), *old(outp)),
    ensures
        out_fields_frame(*old(s), *final(s)),
        out_ok(*final(strm), *final(outp)),
        out_written(*old(outp), old(strm).avail_out, *final(outp), final(strm).avail_out),
        final(outp).base == old(outp).base,
        final(outp).n == old(outp).n,
        final(strm).next_in == old(strm).next_in,
        final(strm).avail_in == old(strm).avail_in,
        final(strm).state == old(strm).state,
        final(strm).bzalloc == old(strm).bzalloc,
        final(strm).bzfree == old(strm).bzfree,
        final(strm).opaque == old(strm).opaque,
        corrupt == False ==> small_out_pre(*final(s), *h),
{
    let ghost s0 = *s;
    let mut k1: u8;
    let save_nblock_pp: i32 = gs(&s.save_nblock) + 1;

    if gs(&s.blockRandomised) != 0 {
        loop
            invariant
                out_fields_frame(*old(s), *s),
                small_out_pre(*s, *h),
                val(s.blockRandomised) != 0,
                save_nblock_pp == val(s.save_nblock) + 1,
                out_ok(*strm, *outp),
                out_written(*old(outp), old(strm).avail_out, *outp, strm.avail_out),
                outp.base == old(outp).base,
                outp.n == old(outp).n,
                strm.next_in == old(strm).next_in,
                strm.avail_in == old(strm).avail_in,
                strm.state == old(strm).state,
                strm.bzalloc == old(strm).bzalloc,
                strm.bzfree == old(strm).bzfree,
                strm.opaque == old(strm).opaque,
            decreases if val(s.nblock_used) <= save_nblock_pp + 4 {
                (save_nblock_pp + 4 - val(s.nblock_used)) as int
            } else {
                0int
            },
        {
            // try to finish existing run
            loop
                invariant
                    out_fields_frame(*old(s), *s),
                    small_out_pre(*s, *h),
                    val(s.blockRandomised) != 0,
                    save_nblock_pp == val(s.save_nblock) + 1,
                    out_ok(*strm, *outp),
                    out_written(*old(outp), old(strm).avail_out, *outp, strm.avail_out),
                    outp.base == old(outp).base,
                    outp.n == old(outp).n,
                    strm.next_in == old(strm).next_in,
                    strm.avail_in == old(strm).avail_in,
                    strm.state == old(strm).state,
                    strm.bzalloc == old(strm).bzalloc,
                    strm.bzfree == old(strm).bzfree,
                    strm.opaque == old(strm).opaque,
                decreases val(s.state_out_len) as int,
            {
                if strm.avail_out == 0 {
                    return False;
                }
                let sol = gs(&s.state_out_len);
                if sol == 0 {
                    break;
                }
                let ch = gs(&s.state_out_ch);
                let ghost out_prev = *outp;
                let ghost avail_prev = strm.avail_out;
                write_out_byte(strm, ch, Tracked(outp));
                proof {
                    lemma_out_written_trans(*old(outp), old(strm).avail_out, out_prev, avail_prev, *outp, strm.avail_out);
                }
                s.calculatedBlockCRC = mk(crc_update(gs(&s.calculatedBlockCRC), ch));
                s.state_out_len = mk(sol - 1);
                strm.total_out_lo32 = strm.total_out_lo32.wrapping_add(1);
                if strm.total_out_lo32 == 0 {
                    strm.total_out_hi32 = strm.total_out_hi32.wrapping_add(1);
                }
            }

            // can a new run be started?
            let nbu0 = gs(&s.nblock_used);
            if nbu0 == save_nblock_pp {
                return False;
            }
            // Only caused by corrupt data stream?
            if nbu0 > save_nblock_pp {
                return True;
            }

            s.state_out_len = mk(1);
            s.state_out_ch = mk(gs(&s.k0) as u8);
            match bz_get_small_step(s, Tracked(h)) {
                Some(c) => k1 = c,
                None => return True,
            }
            bz_rand_upd_mask(s);
            let rmask: u8 = if gs(&s.rNToGo) == 1 { 1 } else { 0 };
            k1 = k1 ^ rmask;
            s.nblock_used = mk(gs(&s.nblock_used) + 1);
            if gs(&s.nblock_used) == save_nblock_pp {
                continue;
            }
            if (k1 as i32) != gs(&s.k0) {
                s.k0 = mk(k1 as i32);
                continue;
            }

            s.state_out_len = mk(2);
            match bz_get_small_step(s, Tracked(h)) {
                Some(c) => k1 = c,
                None => return True,
            }
            bz_rand_upd_mask(s);
            let rmask: u8 = if gs(&s.rNToGo) == 1 { 1 } else { 0 };
            k1 = k1 ^ rmask;
            s.nblock_used = mk(gs(&s.nblock_used) + 1);
            if gs(&s.nblock_used) == save_nblock_pp {
                continue;
            }
            if (k1 as i32) != gs(&s.k0) {
                s.k0 = mk(k1 as i32);
                continue;
            }

            s.state_out_len = mk(3);
            match bz_get_small_step(s, Tracked(h)) {
                Some(c) => k1 = c,
                None => return True,
            }
            bz_rand_upd_mask(s);
            let rmask: u8 = if gs(&s.rNToGo) == 1 { 1 } else { 0 };
            k1 = k1 ^ rmask;
            s.nblock_used = mk(gs(&s.nblock_used) + 1);
            if gs(&s.nblock_used) == save_nblock_pp {
                continue;
            }
            if (k1 as i32) != gs(&s.k0) {
                s.k0 = mk(k1 as i32);
                continue;
            }

            match bz_get_small_step(s, Tracked(h)) {
                Some(c) => k1 = c,
                None => return True,
            }
            bz_rand_upd_mask(s);
            let rmask: u8 = if gs(&s.rNToGo) == 1 { 1 } else { 0 };
            k1 = k1 ^ rmask;
            s.nblock_used = mk(gs(&s.nblock_used) + 1);
            s.state_out_len = mk((k1 as i32) + 4);

            let k0_byte: u8 = match bz_get_small_step(s, Tracked(h)) {
                Some(c) => c,
                None => return True,
            };
            bz_rand_upd_mask(s);
            let rmask: u8 = if gs(&s.rNToGo) == 1 { 1 } else { 0 };
            s.k0 = mk((k0_byte ^ rmask) as i32);
            s.nblock_used = mk(gs(&s.nblock_used) + 1);
        }
    } else {
        loop
            invariant
                out_fields_frame(*old(s), *s),
                small_out_pre(*s, *h),
                val(s.blockRandomised) == 0,
                save_nblock_pp == val(s.save_nblock) + 1,
                out_ok(*strm, *outp),
                out_written(*old(outp), old(strm).avail_out, *outp, strm.avail_out),
                outp.base == old(outp).base,
                outp.n == old(outp).n,
                strm.next_in == old(strm).next_in,
                strm.avail_in == old(strm).avail_in,
                strm.state == old(strm).state,
                strm.bzalloc == old(strm).bzalloc,
                strm.bzfree == old(strm).bzfree,
                strm.opaque == old(strm).opaque,
            decreases if val(s.nblock_used) <= save_nblock_pp + 4 {
                (save_nblock_pp + 4 - val(s.nblock_used)) as int
            } else {
                0int
            },
        {
            // try to finish existing run
            loop
                invariant
                    out_fields_frame(*old(s), *s),
                    small_out_pre(*s, *h),
                    val(s.blockRandomised) == 0,
                    save_nblock_pp == val(s.save_nblock) + 1,
                    out_ok(*strm, *outp),
                    out_written(*old(outp), old(strm).avail_out, *outp, strm.avail_out),
                    outp.base == old(outp).base,
                    outp.n == old(outp).n,
                    strm.next_in == old(strm).next_in,
                    strm.avail_in == old(strm).avail_in,
                    strm.state == old(strm).state,
                    strm.bzalloc == old(strm).bzalloc,
                    strm.bzfree == old(strm).bzfree,
                    strm.opaque == old(strm).opaque,
                decreases val(s.state_out_len) as int,
            {
                if strm.avail_out == 0 {
                    return False;
                }
                let sol = gs(&s.state_out_len);
                if sol == 0 {
                    break;
                }
                let ch = gs(&s.state_out_ch);
                let ghost out_prev = *outp;
                let ghost avail_prev = strm.avail_out;
                write_out_byte(strm, ch, Tracked(outp));
                proof {
                    lemma_out_written_trans(*old(outp), old(strm).avail_out, out_prev, avail_prev, *outp, strm.avail_out);
                }
                s.calculatedBlockCRC = mk(crc_update(gs(&s.calculatedBlockCRC), ch));
                s.state_out_len = mk(sol - 1);
                strm.total_out_lo32 = strm.total_out_lo32.wrapping_add(1);
                if strm.total_out_lo32 == 0 {
                    strm.total_out_hi32 = strm.total_out_hi32.wrapping_add(1);
                }
            }

            // can a new run be started?
            let nbu0 = gs(&s.nblock_used);
            if nbu0 == save_nblock_pp {
                return False;
            }
            // Only caused by corrupt data stream?
            if nbu0 > save_nblock_pp {
                return True;
            }

            s.state_out_len = mk(1);
            s.state_out_ch = mk(gs(&s.k0) as u8);
            match bz_get_small_step(s, Tracked(h)) {
                Some(c) => k1 = c,
                None => return True,
            }
            s.nblock_used = mk(gs(&s.nblock_used) + 1);
            if gs(&s.nblock_used) == save_nblock_pp {
                continue;
            }
            if (k1 as i32) != gs(&s.k0) {
                s.k0 = mk(k1 as i32);
                continue;
            }

            s.state_out_len = mk(2);
            match bz_get_small_step(s, Tracked(h)) {
                Some(c) => k1 = c,
                None => return True,
            }
            s.nblock_used = mk(gs(&s.nblock_used) + 1);
            if gs(&s.nblock_used) == save_nblock_pp {
                continue;
            }
            if (k1 as i32) != gs(&s.k0) {
                s.k0 = mk(k1 as i32);
                continue;
            }

            s.state_out_len = mk(3);
            match bz_get_small_step(s, Tracked(h)) {
                Some(c) => k1 = c,
                None => return True,
            }
            s.nblock_used = mk(gs(&s.nblock_used) + 1);
            if gs(&s.nblock_used) == save_nblock_pp {
                continue;
            }
            if (k1 as i32) != gs(&s.k0) {
                s.k0 = mk(k1 as i32);
                continue;
            }

            match bz_get_small_step(s, Tracked(h)) {
                Some(c) => k1 = c,
                None => return True,
            }
            s.nblock_used = mk(gs(&s.nblock_used) + 1);
            s.state_out_len = mk((k1 as i32) + 4);

            let k0_byte: u8 = match bz_get_small_step(s, Tracked(h)) {
                Some(c) => c,
                None => return True,
            };
            s.k0 = mk(k0_byte as i32);
            s.nblock_used = mk(gs(&s.nblock_used) + 1);
        }
    }
}

// ------------------------------------------------------------------ BZ2_bzDecompress

/// Helper: finish a completed output block, check block CRC, update combined CRC,
/// and transition `s.state = BZ_X_BLKHDR_1`, proving `Inv(sp, *final(s), h)`.
proof fn lemma_out_to_blkhdr(sp: *mut DState, s0: DState, s1: DState, h: Heap)
    requires
        forall|o: OutF| #[trigger] Inv(sp, set_out(s0, o), h),
        s1 == (DState {
            state: BZ_X_BLKHDR_1,
            tPos: s1.tPos,
            k0: s1.k0,
            nblock_used: s1.nblock_used,
            state_out_len: s1.state_out_len,
            state_out_ch: s1.state_out_ch,
            rNToGo: s1.rNToGo,
            rTPos: s1.rTPos,
            calculatedBlockCRC: s1.calculatedBlockCRC,
            calculatedCombinedCRC: s1.calculatedCombinedCRC,
            ..s0
        }),
    ensures
        Inv(sp, s1, h),
{
    let o = OutF {
        tPos: s1.tPos,
        k0: s1.k0,
        nblock_used: s1.nblock_used,
        state_out_len: s1.state_out_len,
        state_out_ch: s1.state_out_ch,
        rNToGo: s1.rNToGo,
        rTPos: s1.rTPos,
        calculatedBlockCRC: s1.calculatedBlockCRC,
        calculatedCombinedCRC: s1.calculatedCombinedCRC,
    };
    assert(set_out(s0, o) == s1);
}

/// C bzlib.c:817-866 — complete verified `BZ2_bzDecompress` loop, directly calling
/// `verus_decompress::decompress::BZ2_decompress`.
#[verifier::rlimit(40)]
pub fn BZ2_bzDecompress(
    strm: *mut BzStream,
    Tracked(strm_pt): Tracked<&mut Option<PointsTo<BzStream>>>,
    Tracked(perm_opt): Tracked<&mut Option<DecompPerm>>,
    Tracked(inp): Tracked<&Arr<u8>>,
    Tracked(outp): Tracked<&mut Arr<u8>>,
) -> (r: i32)
    requires
        strm@.addr != 0 ==> {
            &&& old(strm_pt).is_some()
            &&& old(strm_pt).unwrap().ptr() == strm
            &&& old(strm_pt).unwrap().is_init()
            &&& (old(strm_pt).unwrap().value().state@.addr != 0 ==> {
                &&& old(perm_opt).is_some()
                &&& {
                    let strmp = old(strm_pt).unwrap();
                    let dp = old(perm_opt).unwrap();
                    let sp = strmp.value().state as *mut DState;
                    &&& dp.sp.ptr() == sp
                    &&& dp.sp.is_init()
                    &&& sp.addr() + 64144 < usize::MAX
                    &&& (dp.sp.value().strm@.addr == strm@.addr ==> {
                        &&& decomp_inv(strm, strmp, dp)
                        &&& in_ok(strmp.value(), *inp)
                        &&& out_ok(strmp.value(), *old(outp))
                    })
                }
            })
        },
    ensures
        strm@.addr == 0 ==> {
            &&& r == BZ_PARAM_ERROR
            &&& *final(strm_pt) == *old(strm_pt)
            &&& *final(perm_opt) == *old(perm_opt)
            &&& *final(outp) == *old(outp)
        },
        strm@.addr != 0 ==> {
            &&& final(strm_pt).is_some()
            &&& final(strm_pt).unwrap().ptr() == strm
            &&& final(strm_pt).unwrap().is_init()
            &&& final(strm_pt).unwrap().value().state == old(strm_pt).unwrap().value().state
            &&& (old(strm_pt).unwrap().value().state@.addr == 0 ==> {
                &&& r == BZ_PARAM_ERROR
                &&& *final(strm_pt) == *old(strm_pt)
                &&& *final(perm_opt) == *old(perm_opt)
                &&& *final(outp) == *old(outp)
            })
            &&& (old(strm_pt).unwrap().value().state@.addr != 0 ==> {
                &&& final(perm_opt).is_some()
                &&& {
                    let ostrmp = old(strm_pt).unwrap();
                    let fstrmp = final(strm_pt).unwrap();
                    let odp = old(perm_opt).unwrap();
                    let fdp = final(perm_opt).unwrap();
                    let sp = ostrmp.value().state as *mut DState;
                    &&& fdp.sp.ptr() == sp
                    &&& fdp.sp.is_init()
                    &&& fdp.sp.value().strm == odp.sp.value().strm
                    &&& (odp.sp.value().strm@.addr != strm@.addr ==> {
                        &&& r == BZ_PARAM_ERROR
                        &&& *final(strm_pt) == *old(strm_pt)
                        &&& *final(perm_opt) == *old(perm_opt)
                        &&& *final(outp) == *old(outp)
                    })
                    &&& (odp.sp.value().strm@.addr == strm@.addr ==> {
                        &&& decomp_state_ok(strm, fstrmp, fdp)
                        &&& in_ok(fstrmp.value(), *inp)
                        &&& out_ok(fstrmp.value(), *final(outp))
                        &&& fstrmp.value().avail_in <= ostrmp.value().avail_in
                        &&& fstrmp.value().avail_out <= ostrmp.value().avail_out
                        &&& fstrmp.value().bzalloc == ostrmp.value().bzalloc
                        &&& fstrmp.value().bzfree == ostrmp.value().bzfree
                        &&& fstrmp.value().opaque == ostrmp.value().opaque
                        &&& out_written(*old(outp), ostrmp.value().avail_out, *final(outp), fstrmp.value().avail_out)
                        &&& (r == BZ_OK ==> decomp_inv(strm, fstrmp, fdp))
                        &&& (r == BZ_STREAM_END ==> decomp_inv(strm, fstrmp, fdp) && fdp.sp.value().state == BZ_X_IDLE)
                    })
                }
            })
        },
{
    if strm.addr() == 0 {
        return BZ_PARAM_ERROR;
    }
    let state_ptr = ptr_ref(strm, Tracked(strm_pt.tracked_borrow())).state;
    if state_ptr.addr() == 0 {
        return BZ_PARAM_ERROR;
    }
    let sp: *mut DState = state_ptr as *mut DState;
    if ptr_ref(sp, Tracked(&perm_opt.tracked_borrow().sp)).strm != strm {
        return BZ_PARAM_ERROR;
    }

    let tracked strmp: &mut PointsTo<BzStream> = strm_pt.tracked_borrow_mut();
    let tracked dp: &mut DecompPerm = perm_opt.tracked_borrow_mut();
    let ghost ostrm: BzStream = strmp.value();

    proof {
        if dp.sp.value().state == BZ_X_OUTPUT {
            lemma_out_state_bslive(sp, dp.sp.value(), dp.h);
        }
    }

    let mut ret_val: i32;
    loop
        invariant_except_break
            dp.sp.value().state == BZ_X_IDLE
                || dp.sp.value().state == BZ_X_OUTPUT
                || (BZ_X_MAGIC_1 <= dp.sp.value().state <= BZ_X_CCRC_4),
            dp.sp.value().state == BZ_X_OUTPUT ==> out_state_pre(sp, dp.sp.value(), dp.h),
            dp.sp.value().state >= BZ_X_MAGIC_1 ==> Inv(sp, dp.sp.value(), dp.h),
            dp.sp.value().state != BZ_X_IDLE ==> 0 <= dp.sp.value().bsLive <= 32,
        invariant
            dp.sp.ptr() == sp,
            dp.sp.is_init(),
            strmp.ptr() == strm,
            strmp.is_init(),
            strmp.value().state == sp as *mut c_void,
            sp.addr() + 64144 < usize::MAX,
            dp.sp.value().strm == strm,
            in_ok(strmp.value(), *inp),
            out_ok(strmp.value(), *outp),
            strmp.value().avail_in <= ostrm.avail_in,
            strmp.value().avail_out <= ostrm.avail_out,
            strmp.value().bzalloc == ostrm.bzalloc,
            strmp.value().bzfree == ostrm.bzfree,
            strmp.value().opaque == ostrm.opaque,
            out_written(*old(outp), ostrm.avail_out, *outp, strmp.value().avail_out),
            heap_own(dp.sp.value(), dp.h),
        ensures
            dp.sp.ptr() == sp,
            dp.sp.is_init(),
            strmp.ptr() == strm,
            strmp.is_init(),
            strmp.value().state == sp as *mut c_void,
            sp.addr() + 64144 < usize::MAX,
            dp.sp.value().strm == strm,
            in_ok(strmp.value(), *inp),
            out_ok(strmp.value(), *outp),
            strmp.value().avail_in <= ostrm.avail_in,
            strmp.value().avail_out <= ostrm.avail_out,
            strmp.value().bzalloc == ostrm.bzalloc,
            strmp.value().bzfree == ostrm.bzfree,
            strmp.value().opaque == ostrm.opaque,
            out_written(*old(outp), ostrm.avail_out, *outp, strmp.value().avail_out),
            heap_own(dp.sp.value(), dp.h),
            ret_val == BZ_OK ==> {
                &&& (dp.sp.value().state == BZ_X_IDLE
                    || dp.sp.value().state == BZ_X_OUTPUT
                    || (BZ_X_MAGIC_1 <= dp.sp.value().state <= BZ_X_CCRC_4))
                &&& (dp.sp.value().state == BZ_X_OUTPUT ==> out_state_pre(sp, dp.sp.value(), dp.h))
                &&& (dp.sp.value().state >= BZ_X_MAGIC_1 ==> Inv(sp, dp.sp.value(), dp.h))
            },
            ret_val == BZ_STREAM_END ==> dp.sp.value().state == BZ_X_IDLE,
        decreases
            if dp.sp.value().state != BZ_X_IDLE {
                bits(dp.sp.value(), strmp.value())
            } else {
                0int
            },
    {
        let st = ptr_ref(sp, Tracked(&dp.sp)).state;
        if st == BZ_X_IDLE {
            ret_val = BZ_SEQUENCE_ERROR;
            break;
        }
        if st == BZ_X_OUTPUT {
            let s_ref: &mut DState = ptr_mut_ref(sp, Tracked(&mut dp.sp));
            let strm_ref: &mut BzStream = ptr_mut_ref(strm, Tracked(strmp));
            let ghost s0 = *s_ref;
            let ghost out_before = *outp;
            let ghost avail_before = strm_ref.avail_out;
            let corrupt: u8 = if s_ref.smallDecompress != 0 {
                unRLE_obuf_to_output_SMALL(s_ref, strm_ref, Tracked(&dp.h), Tracked(outp))
            } else {
                unRLE_obuf_to_output_FAST(s_ref, strm_ref, Tracked(&dp.h), Tracked(outp))
            };
            proof {
                lemma_out_written_trans(*old(outp), ostrm.avail_out, out_before, avail_before, *outp, strm_ref.avail_out);
            }
            if corrupt != False {
                ret_val = BZ_DATA_ERROR;
                break;
            }
            if gs(&s_ref.nblock_used) == gs(&s_ref.save_nblock) + 1 && gs(&s_ref.state_out_len) == 0 {
                // BZ_FINALISE_CRC ( s->calculatedBlockCRC );
                let calc_crc: u32 = !gs(&s_ref.calculatedBlockCRC);
                s_ref.calculatedBlockCRC = mk(calc_crc);
                if calc_crc != gs(&s_ref.storedBlockCRC) {
                    ret_val = BZ_DATA_ERROR;
                    break;
                }
                s_ref.calculatedCombinedCRC =
                    (s_ref.calculatedCombinedCRC << 1u32) | (s_ref.calculatedCombinedCRC >> 31u32);
                s_ref.calculatedCombinedCRC = s_ref.calculatedCombinedCRC ^ calc_crc;
                s_ref.state = BZ_X_BLKHDR_1;
                proof {
                    lemma_out_to_blkhdr(sp, s0, *s_ref, dp.h);
                }
            } else {
                proof {
                    assert forall|o: OutF| #[trigger] Inv(sp, set_out(*s_ref, o), dp.h) by {
                        assert(set_out(*s_ref, o) == set_out(s0, o));
                    };
                }
                ret_val = BZ_OK;
                break;
            }
        }
        let st2 = ptr_ref(sp, Tracked(&dp.sp)).state;
        if st2 >= BZ_X_MAGIC_1 {
            let r: i32 = BZ2_decompress_split(
                sp,
                Tracked(&mut dp.sp),
                Tracked(strmp),
                Tracked(&mut dp.h),
                Tracked(inp),
            );
            if r == BZ_STREAM_END {
                let s_after: &DState = ptr_ref(sp, Tracked(&dp.sp));
                if s_after.calculatedCombinedCRC != gs(&s_after.storedCombinedCRC) {
                    ret_val = BZ_DATA_ERROR;
                } else {
                    ret_val = BZ_STREAM_END;
                }
                break;
            }
            let st3 = ptr_ref(sp, Tracked(&dp.sp)).state;
            if st3 != BZ_X_OUTPUT {
                ret_val = r;
                break;
            }
            proof {
                assert(r == BZ_OK);
                lemma_out_ready_to_pre(dp.sp.value(), dp.h);
                assert(out_state_pre(sp, dp.sp.value(), dp.h));
                lemma_out_state_bslive(sp, dp.sp.value(), dp.h);
            }
        }
    }

    ret_val
}

// ------------------------------------------------------------------ BZ2_bzDecompressEnd

/// C bzlib.c:870-885
pub fn BZ2_bzDecompressEnd(
    strm: *mut BzStream,
    Tracked(strm_pt): Tracked<&mut Option<PointsTo<BzStream>>>,
    Tracked(perm_opt): Tracked<&mut Option<DecompPerm>>,
) -> (r: i32)
    requires
        strm@.addr != 0 ==> {
            &&& old(strm_pt).is_some()
            &&& old(strm_pt).unwrap().ptr() == strm
            &&& old(strm_pt).unwrap().is_init()
            &&& (old(strm_pt).unwrap().value().state@.addr != 0 ==> {
                &&& old(perm_opt).is_some()
                &&& {
                    let sp = old(strm_pt).unwrap().value().state as *mut DState;
                    let dp = old(perm_opt).unwrap();
                    &&& dp.sp.ptr() == sp
                    &&& dp.sp.is_init()
                    &&& (dp.sp.value().strm@.addr == strm@.addr ==> end_heap_ok(dp.sp.value(), dp.h)
                        && bz_block(sp as *mut u8, size_of::<DState>() as int))
                }
            })
        },
    ensures
        r == BZ_OK || r == BZ_PARAM_ERROR,
        strm@.addr == 0 ==> *final(strm_pt) == *old(strm_pt) && *final(perm_opt) == *old(perm_opt),
        strm@.addr != 0 ==> {
            &&& final(strm_pt).is_some()
            &&& final(strm_pt).unwrap().ptr() == strm
            &&& final(strm_pt).unwrap().is_init()
        },
        r == BZ_OK ==> {
            &&& strm@.addr != 0
            &&& final(strm_pt).unwrap().value().state@.addr == 0
            &&& final(perm_opt).is_none()
        },
{
    if strm.addr() == 0 {
        return BZ_PARAM_ERROR;
    }
    let tracked strmp: &mut PointsTo<BzStream> = strm_pt.tracked_borrow_mut();
    let strm_ref: &mut BzStream = ptr_mut_ref(strm, Tracked(strmp));
    if strm_ref.state.addr() == 0 {
        return BZ_PARAM_ERROR;
    }
    let s_ptr: *mut DState = strm_ref.state as *mut DState;
    if ptr_ref(s_ptr, Tracked(&perm_opt.tracked_borrow().sp)).strm != strm {
        return BZ_PARAM_ERROR;
    }

    let tracked DecompPerm { mut sp, h } = perm_opt.tracked_take();
    let s_ref: &DState = ptr_ref(s_ptr, Tracked(&sp));

    let tt = s_ref.tt;
    let ll16 = s_ref.ll16;
    let ll4 = s_ref.ll4;

    let tracked Heap { tt: h_tt, ll16: h_ll16, ll4: h_ll4 } = h;

    if tt.addr() != 0 {
        let tracked raw_tt = uncarve(h_tt);
        call_bzfree(strm_ref, tt as *mut u8, Tracked(raw_tt));
    }
    if ll16.addr() != 0 {
        let tracked raw_ll16 = uncarve(h_ll16);
        call_bzfree(strm_ref, ll16 as *mut u8, Tracked(raw_ll16));
    }
    if ll4.addr() != 0 {
        let tracked raw_ll4 = uncarve(h_ll4);
        call_bzfree(strm_ref, ll4 as *mut u8, Tracked(raw_ll4));
    }

    proof {
        sp.leak_contents();
    }
    let tracked raw_s = sp.into_raw();
    call_bzfree(strm_ref, s_ptr as *mut u8, Tracked(raw_s));
    strm_ref.state = core::ptr::null_mut();

    BZ_OK
}

} // verus!
