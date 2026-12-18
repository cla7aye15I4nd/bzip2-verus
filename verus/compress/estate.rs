// The compression state `EState` of bzlib_private.h:196-267 (build/src, the
// patched tree), with the field order and the C types. A field is wrapped in
// `MaybeUninit` (same layout, `repr(transparent)`) when its memory may be
// uninitialized when generateMTFValues is called: BZ2_bzCompressInit and
// prepare_new_block (bzlib.c) do not write it, or write it only on some paths.
// The fields read before they are written are plain: the pointers `ptr`,
// `block`, `mtfv`, and `nblock`, `inUse`, `blockSize100k`.
use core::mem::MaybeUninit;
use vstd::prelude::*;
use vstd::std_specs::maybe_uninit::MaybeUninitAdditionalSpecFns;

verus! {

// bzlib_private.h:115-125
pub const BZ_MAX_ALPHA_SIZE: usize = 258;

pub const BZ_N_GROUPS: usize = 6;

pub const BZ_MAX_SELECTORS: usize = 18002;

pub const BZ_RUNA: i32 = 0;

pub const BZ_RUNB: i32 = 1;

/// bzlib.h `bz_stream`; only pointed to.
#[repr(C)]
pub struct bz_stream {
    pub opaque: [u8; 0],
}

#[repr(C)]
pub struct EState {
    pub strm: MaybeUninit<*mut bz_stream>,
    pub mode: MaybeUninit<i32>,
    pub state: MaybeUninit<i32>,
    pub avail_in_expect: MaybeUninit<u32>,
    pub arr1: MaybeUninit<*mut u32>,
    pub arr2: MaybeUninit<*mut u32>,
    pub ftab: MaybeUninit<*mut u32>,
    pub origPtr: MaybeUninit<i32>,
    pub ptr: *mut u32,
    pub block: *mut u8,
    pub mtfv: *mut u16,
    pub zbits: MaybeUninit<*mut u8>,
    pub workFactor: MaybeUninit<i32>,
    pub state_in_ch: MaybeUninit<u32>,
    pub state_in_len: MaybeUninit<i32>,
    pub rNToGo: MaybeUninit<i32>,
    pub rTPos: MaybeUninit<i32>,
    pub nblock: i32,
    pub nblockMAX: MaybeUninit<i32>,
    pub numZ: MaybeUninit<i32>,
    pub state_out_pos: MaybeUninit<i32>,
    pub nInUse: MaybeUninit<i32>,
    pub inUse: [u8; 256],
    pub unseqToSeq: [MaybeUninit<u8>; 256],
    pub bsBuff: MaybeUninit<u32>,
    pub bsLive: MaybeUninit<i32>,
    pub blockCRC: MaybeUninit<u32>,
    pub combinedCRC: MaybeUninit<u32>,
    pub verbosity: MaybeUninit<i32>,
    pub blockNo: MaybeUninit<u32>,
    pub blockSize100k: i32,
    pub firstBlock: MaybeUninit<u8>,
    pub nMTF: MaybeUninit<i32>,
    pub mtfFreq: [MaybeUninit<i32>; BZ_MAX_ALPHA_SIZE],
    pub selector: [MaybeUninit<u8>; BZ_MAX_SELECTORS],
    pub selectorMtf: [MaybeUninit<u8>; BZ_MAX_SELECTORS],
    pub len: [[MaybeUninit<u8>; BZ_MAX_ALPHA_SIZE]; BZ_N_GROUPS],
    pub code: [[MaybeUninit<i32>; BZ_MAX_ALPHA_SIZE]; BZ_N_GROUPS],
    pub rfreq: [[MaybeUninit<i32>; BZ_MAX_ALPHA_SIZE]; BZ_N_GROUPS],
    pub len_pack: [[MaybeUninit<u32>; 4]; BZ_MAX_ALPHA_SIZE],
}

/// The cell was written.
pub open spec fn ini<T>(m: MaybeUninit<T>) -> bool {
    m.mem_contents().is_init()
}

/// The value last written to the cell.
pub open spec fn val<T>(m: MaybeUninit<T>) -> T {
    m.mem_contents().value()
}

} // verus!

// sizeof(EState) and _Alignof(EState) of gcc on x86_64, checked by rustc.
const _: () = assert!(core::mem::size_of::<EState>() == 55776);
const _: () = assert!(core::mem::align_of::<EState>() == 8);
