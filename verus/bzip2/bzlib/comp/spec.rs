// Specifications, constants, tracked permissions, and invariants for the
// bzip2 compression stream layer (bzlib.c:90-492).
use crate::arr::{elem, Arr};
use crate::estate::*;
use core::mem::MaybeUninit;
use bzlib_sys::{bz_block, BzStream};
use verus_compress::bits::out_ok;
use verus_compress::mem::alias_ok;
use vstd::layout::*;
use vstd::prelude::*;
use vstd::raw_ptr::*;
use vstd::std_specs::maybe_uninit::MaybeUninitAdditionalSpecFns;

verus! {

broadcast use {vstd::raw_ptr::group_raw_ptr_axioms, vstd::layout::layout_of_primitives};

// ---------------------------------------------------------------------------
// Constants from bzlib.h and bzlib_private.h
// ---------------------------------------------------------------------------

pub const BZ_RUN: i32 = 0;

pub const BZ_FLUSH: i32 = 1;

pub const BZ_FINISH: i32 = 2;

pub const BZ_OK: i32 = 0;

pub const BZ_RUN_OK: i32 = 1;

pub const BZ_FLUSH_OK: i32 = 2;

pub const BZ_FINISH_OK: i32 = 3;

pub const BZ_STREAM_END: i32 = 4;

pub const BZ_SEQUENCE_ERROR: i32 = -1;

pub const BZ_PARAM_ERROR: i32 = -2;

pub const BZ_MEM_ERROR: i32 = -3;

pub const BZ_CONFIG_ERROR: i32 = -9;

pub const BZ_M_IDLE: i32 = 1;

pub const BZ_M_RUNNING: i32 = 2;

pub const BZ_M_FLUSHING: i32 = 3;

pub const BZ_M_FINISHING: i32 = 4;

pub const BZ_S_OUTPUT: i32 = 1;

pub const BZ_S_INPUT: i32 = 2;

pub const BZ_N_OVERSHOOT: i32 = 34;

pub const BZ_FALSE: u8 = 0;

pub const BZ_TRUE: u8 = 1;

// ---------------------------------------------------------------------------
// Helpers for MaybeUninit fields
// ---------------------------------------------------------------------------

#[inline(always)]
pub fn fld<T: Copy>(a: &MaybeUninit<T>) -> (r: T)
    requires
        ini(*a),
    ensures
        r == val(*a),
{
    unsafe { a.assume_init() }
}

#[inline(always)]
pub fn mk<T>(v: T) -> (r: MaybeUninit<T>)
    ensures
        ini(r),
        val(r) == v,
{
    MaybeUninit::new(v)
}

// ---------------------------------------------------------------------------
// Alignment lemmas
// ---------------------------------------------------------------------------

pub proof fn lemma_align_u32(x: int)
    requires
        x % 4 == 0,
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
            x % 4 == 0,
            a == 1 || a == 2 || a == 4,
    ;
}

pub proof fn lemma_align_u8(x: int)
    ensures
        align_of::<u8>() == 1,
        size_of::<u8>() == 1,
        size_of::<u8>() % align_of::<u8>() == 0,
        x % (align_of::<u8>() as int) == 0,
{
    broadcast use vstd::layout::align_of_u8;
}

// ---------------------------------------------------------------------------
// Tracked ownership of a compression stream's heap allocations
// ---------------------------------------------------------------------------

pub tracked struct CompPerm {
    pub tracked sp: PointsTo<EState>,
    pub tracked a1: Arr<u32>,
    pub tracked a2: Arr<u8>,
    pub tracked ft: Arr<u32>,
}

// ---------------------------------------------------------------------------
// Caller input/output buffer invariants
// ---------------------------------------------------------------------------

/// The caller's input buffer: `inp` holds the chunk bytes, `next_in` points
/// into it with `avail_in` bytes remaining, all initialized.
pub open spec fn in_ok(strm: BzStream, inp: Arr<u8>) -> bool {
    &&& inp.wf()
    &&& inp.base.addr() + inp.n < usize::MAX
    &&& strm.avail_in <= inp.n
    &&& (strm.next_in as *mut u8) == elem(inp.base, inp.n - strm.avail_in)
    &&& forall|k: int| 0 <= k < inp.n ==> (#[trigger] inp.m[k]).is_init()
}

/// The caller's output buffer: `out` holds the writable chunk bytes,
/// `next_out` points into it with `avail_out` bytes remaining.
pub open spec fn out_buf_ok(strm: BzStream, out: Arr<u8>) -> bool {
    &&& out.wf()
    &&& out.base.addr() + out.n < usize::MAX
    &&& strm.avail_out <= out.n
    &&& (strm.next_out as *mut u8) == elem(out.base, out.n - strm.avail_out)
}

// ---------------------------------------------------------------------------
// Stream state invariants
// ---------------------------------------------------------------------------

/// Run-length encoding buffer invariant:
/// either empty (`state_in_ch == 256, state_in_len == 0`) or holding
/// 1..=255 copies of a byte `state_in_ch < 256`.
pub open spec fn rl_ok(e: EState) -> bool {
    &&& ini(e.state_in_ch)
    &&& ini(e.state_in_len)
    &&& (val(e.state_in_ch) == 256 && val(e.state_in_len) == 0) || (val(e.state_in_ch) < 256 && 1
        <= val(e.state_in_len) <= 255)
}

/// Core structural invariant of an initialized `EState` and its three
/// allocations (`arr1`, `arr2`, `ftab`), independent of input/output phase.
pub open spec fn base_inv(e: EState, a1: Arr<u32>, a2: Arr<u8>, ft: Arr<u32>) -> bool {
    let n = 100000 * e.blockSize100k;
    &&& 1 <= e.blockSize100k <= 9
    &&& ini(e.nblockMAX)
    &&& val(e.nblockMAX) == n - 19
    &&& ini(e.workFactor)
    &&& 1 <= val(e.workFactor) <= 250
    &&& ini(e.verbosity)
    &&& ini(e.arr1)
    &&& val(e.arr1) == e.ptr
    &&& val(e.arr1).addr() != 0
    &&& a1.wf()
    &&& a1.base == e.ptr
    &&& a1.n == n
    &&& alias_ok(e.ptr, e.mtfv, n)
    &&& ini(e.arr2)
    &&& (val(e.arr2) as *mut u8) == e.block
    &&& val(e.arr2)@.metadata == ()
    &&& val(e.arr2).addr() as int % 4 == 0
    &&& val(e.arr2).addr() != 0
    &&& a2.wf()
    &&& a2.base == e.block
    &&& a2.n == 4 * (n + 34)
    &&& ini(e.ftab)
    &&& val(e.ftab).addr() != 0
    &&& ft.wf()
    &&& ft.base == val(e.ftab)
    &&& ft.n == 65537
    &&& ini(e.blockNo)
    &&& ini(e.blockCRC)
    &&& ini(e.combinedCRC)
    &&& ini(e.firstBlock)
    &&& rl_ok(e)
    &&& ini(e.mode)
    &&& (val(e.mode) == BZ_M_IDLE || val(e.mode) == BZ_M_RUNNING || val(e.mode) == BZ_M_FLUSHING
        || val(e.mode) == BZ_M_FINISHING)
    &&& ini(e.state)
    &&& (val(e.state) == BZ_S_INPUT || val(e.state) == BZ_S_OUTPUT)
    &&& (val(e.mode) == BZ_M_FLUSHING || val(e.mode) == BZ_M_FINISHING) ==> ini(e.avail_in_expect)
}

/// Full compression stream invariant between API calls.
pub open spec fn comp_inv(strm_ptr: *mut BzStream, perm: CompPerm) -> bool {
    let e = perm.sp.value();
    let n = 100000 * e.blockSize100k;
    &&& bz_block(perm.sp.ptr() as *mut u8, size_of::<EState>() as int)
    &&& bz_block(perm.a1.base as *mut u8, 4 * perm.a1.n as int)
    &&& bz_block(perm.a2.base, perm.a2.n as int)
    &&& bz_block(perm.ft.base as *mut u8, 4 * perm.ft.n as int)
    &&& perm.sp.is_init()
    &&& perm.sp.ptr().addr() != 0
    &&& ini(e.strm)
    &&& val(e.strm) == strm_ptr as *mut bz_stream
    &&& base_inv(e, perm.a1, perm.a2, perm.ft)
    &&& val(e.state) == BZ_S_INPUT ==> {
        &&& 0 <= e.nblock <= n - 15
        &&& e.nblock >= val(e.nblockMAX) ==> (val(e.state_in_ch) < 256 && val(e.state_in_len) == 1)
        &&& forall|k: int|
            #![trigger perm.a2.m[k]]
            0 <= k < e.nblock ==> perm.a2.init(k) && e.inUse[perm.a2.val(k) as int] != 0
        &&& ini(e.numZ)
        &&& val(e.numZ) == 0
        &&& ini(e.state_out_pos)
        &&& val(e.state_out_pos) == 0
        &&& val(e.firstBlock) == 0 ==> ini(e.bsLive) && ini(e.bsBuff) && 0 <= val(e.bsLive) <= 31
    }
    &&& val(e.state) == BZ_S_OUTPUT ==> {
        &&& 0 <= e.nblock <= n - 14
        &&& out_ok(e, perm.a2, e.nblock as int)
        &&& ini(e.state_out_pos)
        &&& 0 <= val(e.state_out_pos) <= val(e.numZ)
        &&& (val(e.mode) != BZ_M_IDLE && !(val(e.mode) == BZ_M_FINISHING && val(e.avail_in_expect)
            == 0 && val(e.state_in_ch) == 256)) ==> (val(e.firstBlock) == 0 ==> ini(e.bsLive)
            && ini(e.bsBuff) && 0 <= val(e.bsLive) <= 31)
    }
}

/// Only the fields written by `prepare_new_block` change.
pub open spec fn prep_frame(a: EState, b: EState) -> bool {
    b == EState {
        nblock: b.nblock,
        numZ: b.numZ,
        state_out_pos: b.state_out_pos,
        blockCRC: b.blockCRC,
        inUse: b.inUse,
        blockNo: b.blockNo,
        ..a
    }
}

/// Only the fields written by `add_pair_to_block` change.
pub open spec fn add_pair_frame(a: EState, b: EState) -> bool {
    b == EState { blockCRC: b.blockCRC, inUse: b.inUse, nblock: b.nblock, ..a }
}

/// Only the fields written by `add_char_to_block` / `flush_RL` change.
pub open spec fn rl_write_frame(a: EState, b: EState) -> bool {
    b == EState {
        blockCRC: b.blockCRC,
        inUse: b.inUse,
        nblock: b.nblock,
        state_in_ch: b.state_in_ch,
        state_in_len: b.state_in_len,
        ..a
    }
}

} // verus!
