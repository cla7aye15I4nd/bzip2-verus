// The C types of bzlib.h and bzlib_private.h that BZ2_decompress uses, the
// constants, the permission bundle and the trusted BZALLOC call wrapper.
use crate::arr::*;
use core::mem::MaybeUninit;
pub use libc_spec::{AllocFn, BzStream, FreeFn, call_bzalloc};
use vstd::prelude::*;
use vstd::raw_ptr::*;
use vstd::std_specs::maybe_uninit::MaybeUninitAdditionalSpecFns;

verus! {

// bzlib.h
pub const BZ_OK: i32 = 0;
pub const BZ_STREAM_END: i32 = 4;
pub const BZ_MEM_ERROR: i32 = -3;
pub const BZ_DATA_ERROR: i32 = -4;
pub const BZ_DATA_ERROR_MAGIC: i32 = -5;

// bzlib_private.h:49-50 (Bool True / False)
pub const True: u8 = 1;
pub const False: u8 = 0;

// bzlib_private.h:108-125
pub const BZ_HDR_B: u8 = 0x42;
pub const BZ_HDR_Z: u8 = 0x5a;
pub const BZ_HDR_h: u8 = 0x68;
pub const BZ_HDR_0: i32 = 0x30;
pub const BZ_MAX_ALPHA_SIZE: i32 = 258;
pub const BZ_MAX_CODE_LEN: i32 = 23;
pub const BZ_RUNA: i32 = 0;
pub const BZ_RUNB: i32 = 1;
pub const BZ_N_GROUPS: i32 = 6;
pub const BZ_G_SIZE: i32 = 50;
pub const BZ_MAX_SELECTORS: i32 = 18002;

// bzlib_private.h:292-335
pub const BZ_X_IDLE: i32 = 1;
pub const BZ_X_OUTPUT: i32 = 2;
pub const BZ_X_MAGIC_1: i32 = 10;
pub const BZ_X_MAGIC_2: i32 = 11;
pub const BZ_X_MAGIC_3: i32 = 12;
pub const BZ_X_MAGIC_4: i32 = 13;
pub const BZ_X_BLKHDR_1: i32 = 14;
pub const BZ_X_BLKHDR_2: i32 = 15;
pub const BZ_X_BLKHDR_3: i32 = 16;
pub const BZ_X_BLKHDR_4: i32 = 17;
pub const BZ_X_BLKHDR_5: i32 = 18;
pub const BZ_X_BLKHDR_6: i32 = 19;
pub const BZ_X_BCRC_1: i32 = 20;
pub const BZ_X_BCRC_2: i32 = 21;
pub const BZ_X_BCRC_3: i32 = 22;
pub const BZ_X_BCRC_4: i32 = 23;
pub const BZ_X_RANDBIT: i32 = 24;
pub const BZ_X_ORIGPTR_1: i32 = 25;
pub const BZ_X_ORIGPTR_2: i32 = 26;
pub const BZ_X_ORIGPTR_3: i32 = 27;
pub const BZ_X_MAPPING_1: i32 = 28;
pub const BZ_X_MAPPING_2: i32 = 29;
pub const BZ_X_SELECTOR_1: i32 = 30;
pub const BZ_X_SELECTOR_2: i32 = 31;
pub const BZ_X_SELECTOR_3: i32 = 32;
pub const BZ_X_CODING_1: i32 = 33;
pub const BZ_X_CODING_2: i32 = 34;
pub const BZ_X_CODING_3: i32 = 35;
pub const BZ_X_MTF_1: i32 = 36;
pub const BZ_X_MTF_2: i32 = 37;
pub const BZ_X_MTF_3: i32 = 38;
pub const BZ_X_MTF_4: i32 = 39;
pub const BZ_X_MTF_5: i32 = 40;
pub const BZ_X_MTF_6: i32 = 41;
pub const BZ_X_ENDHDR_2: i32 = 42;
pub const BZ_X_ENDHDR_3: i32 = 43;
pub const BZ_X_ENDHDR_4: i32 = 44;
pub const BZ_X_ENDHDR_5: i32 = 45;
pub const BZ_X_ENDHDR_6: i32 = 46;
pub const BZ_X_CCRC_1: i32 = 47;
pub const BZ_X_CCRC_2: i32 = 48;
pub const BZ_X_CCRC_3: i32 = 49;
pub const BZ_X_CCRC_4: i32 = 50;

// bzlib_private.h:341-342
pub const MTFA_SIZE: i32 = 4096;
pub const MTFL_SIZE: i32 = 16;

// Byte offsets of limit, base and perm in DState and the size of one row
// (checked against offset_of! in lib.rs when compiled; the C layout gives the
// same numbers).
pub const OFF_LIMIT: usize = 45436;
pub const OFF_BASE: usize = 51628;
pub const OFF_PERM: usize = 57820;
pub const ROW: usize = 1032;

// randtable.c:24-76
pub const BZ2_rNums: [i32; 512] = [
    619, 720, 127, 481, 931, 816, 813, 233, 566, 247, 985, 724, 205, 454, 863, 491, 741, 242, 949,
    214, 733, 859, 335, 708, 621, 574, 73, 654, 730, 472, 419, 436, 278, 496, 867, 210, 399, 680,
    480, 51, 878, 465, 811, 169, 869, 675, 611, 697, 867, 561, 862, 687, 507, 283, 482, 129, 807,
    591, 733, 623, 150, 238, 59, 379, 684, 877, 625, 169, 643, 105, 170, 607, 520, 932, 727, 476,
    693, 425, 174, 647, 73, 122, 335, 530, 442, 853, 695, 249, 445, 515, 909, 545, 703, 919, 874,
    474, 882, 500, 594, 612, 641, 801, 220, 162, 819, 984, 589, 513, 495, 799, 161, 604, 958, 533,
    221, 400, 386, 867, 600, 782, 382, 596, 414, 171, 516, 375, 682, 485, 911, 276, 98, 553, 163,
    354, 666, 933, 424, 341, 533, 870, 227, 730, 475, 186, 263, 647, 537, 686, 600, 224, 469, 68,
    770, 919, 190, 373, 294, 822, 808, 206, 184, 943, 795, 384, 383, 461, 404, 758, 839, 887, 715,
    67, 618, 276, 204, 918, 873, 777, 604, 560, 951, 160, 578, 722, 79, 804, 96, 409, 713, 940,
    652, 934, 970, 447, 318, 353, 859, 672, 112, 785, 645, 863, 803, 350, 139, 93, 354, 99, 820,
    908, 609, 772, 154, 274, 580, 184, 79, 626, 630, 742, 653, 282, 762, 623, 680, 81, 927, 626,
    789, 125, 411, 521, 938, 300, 821, 78, 343, 175, 128, 250, 170, 774, 972, 275, 999, 639, 495,
    78, 352, 126, 857, 956, 358, 619, 580, 124, 737, 594, 701, 612, 669, 112, 134, 694, 363, 992,
    809, 743, 168, 974, 944, 375, 748, 52, 600, 747, 642, 182, 862, 81, 344, 805, 988, 739, 511,
    655, 814, 334, 249, 515, 897, 955, 664, 981, 649, 113, 974, 459, 893, 228, 433, 837, 553, 268,
    926, 240, 102, 654, 459, 51, 686, 754, 806, 760, 493, 403, 415, 394, 687, 700, 946, 670, 656,
    610, 738, 392, 760, 799, 887, 653, 978, 321, 576, 617, 626, 502, 894, 679, 243, 440, 680, 879,
    194, 572, 640, 724, 926, 56, 204, 700, 707, 151, 457, 449, 797, 195, 791, 558, 945, 679, 297,
    59, 87, 824, 713, 663, 412, 693, 342, 606, 134, 108, 571, 364, 631, 212, 174, 643, 304, 329,
    343, 97, 430, 751, 497, 314, 983, 374, 822, 928, 140, 206, 73, 263, 980, 736, 876, 478, 430,
    305, 170, 514, 364, 692, 829, 82, 855, 953, 676, 246, 369, 970, 294, 750, 807, 827, 150, 790,
    288, 923, 804, 378, 215, 828, 592, 281, 565, 555, 710, 82, 896, 831, 547, 261, 524, 462, 293,
    465, 502, 56, 661, 821, 976, 991, 658, 869, 905, 758, 745, 193, 768, 550, 608, 933, 378, 286,
    215, 979, 792, 961, 61, 688, 793, 644, 986, 403, 106, 366, 905, 644, 372, 567, 466, 434, 645,
    210, 389, 550, 919, 135, 780, 773, 635, 389, 707, 100, 626, 958, 165, 504, 920, 176, 193, 713,
    857, 265, 203, 50, 668, 108, 645, 990, 626, 197, 510, 357, 358, 850, 858, 364, 936, 638,
];

// bzlib_private.h:348-439. A field that BZ2_bzDecompressInit does not set is
// MaybeUninit (per element for arrays), so that reading it before a write is
// rejected.
#[repr(C)]
pub struct DState {
    pub strm: *mut BzStream,
    pub state: i32,
    pub state_out_ch: MaybeUninit<u8>,
    pub state_out_len: MaybeUninit<i32>,
    pub blockRandomised: MaybeUninit<u8>,
    pub rNToGo: MaybeUninit<i32>,
    pub rTPos: MaybeUninit<i32>,
    pub bsBuff: u32,
    pub bsLive: i32,
    pub blockSize100k: MaybeUninit<i32>,
    pub smallDecompress: u8,
    pub currBlockNo: u32,
    pub verbosity: i32,
    pub origPtr: MaybeUninit<i32>,
    pub tPos: MaybeUninit<u32>,
    pub k0: MaybeUninit<i32>,
    pub unzftab: [MaybeUninit<i32>; 256],
    pub nblock_used: MaybeUninit<i32>,
    pub cftab: [MaybeUninit<i32>; 257],
    pub cftabCopy: [MaybeUninit<i32>; 257],
    pub tt: *mut u32,
    pub ll16: *mut u16,
    pub ll4: *mut u8,
    pub storedBlockCRC: MaybeUninit<u32>,
    pub storedCombinedCRC: MaybeUninit<u32>,
    pub calculatedBlockCRC: MaybeUninit<u32>,
    pub calculatedCombinedCRC: u32,
    pub nInUse: MaybeUninit<i32>,
    pub inUse: [MaybeUninit<u8>; 256],
    pub inUse16: [MaybeUninit<u8>; 16],
    pub seqToUnseq: [MaybeUninit<u8>; 256],
    pub mtfa: [MaybeUninit<u8>; 4096],
    pub mtfbase: [MaybeUninit<i32>; 16],
    pub selector: [MaybeUninit<u8>; 18002],
    pub selectorMtf: [MaybeUninit<u8>; 18002],
    pub len: [[MaybeUninit<u8>; 258]; 6],
    pub limit: [[MaybeUninit<i32>; 258]; 6],
    pub base: [[MaybeUninit<i32>; 258]; 6],
    pub perm: [[MaybeUninit<i32>; 258]; 6],
    pub minLens: [MaybeUninit<i32>; 6],
    pub save_i: MaybeUninit<i32>,
    pub save_j: MaybeUninit<i32>,
    pub save_t: MaybeUninit<i32>,
    pub save_alphaSize: MaybeUninit<i32>,
    pub save_nGroups: MaybeUninit<i32>,
    pub save_nSelectors: MaybeUninit<i32>,
    pub save_EOB: MaybeUninit<i32>,
    pub save_groupNo: MaybeUninit<i32>,
    pub save_groupPos: MaybeUninit<i32>,
    pub save_nextSym: MaybeUninit<i32>,
    pub save_nblockMAX: MaybeUninit<i32>,
    pub save_nblock: MaybeUninit<i32>,
    pub save_es: MaybeUninit<i32>,
    pub save_N: MaybeUninit<i32>,
    pub save_curr: MaybeUninit<i32>,
    pub save_zt: MaybeUninit<i32>,
    pub save_zn: MaybeUninit<i32>,
    pub save_zvec: MaybeUninit<i32>,
    pub save_zj: MaybeUninit<i32>,
    pub save_gSel: MaybeUninit<i32>,
    pub save_gMinlen: MaybeUninit<i32>,
    pub save_gLimit: MaybeUninit<*mut i32>,
    pub save_gBase: MaybeUninit<*mut i32>,
    pub save_gPerm: MaybeUninit<*mut i32>,
}

// ---- MaybeUninit access: a read requires a write before it ----
pub open spec fn ini<T>(m: MaybeUninit<T>) -> bool {
    m.mem_contents().is_init()
}

pub open spec fn val<T>(m: MaybeUninit<T>) -> T {
    m.mem_contents().value()
}

/// C: `a[i]` for an array field that may be uninitialized.
#[inline(always)]
pub fn ga<T: Copy, const N: usize>(a: &[MaybeUninit<T>; N], i: usize) -> (r: T)
    requires
        i < N,
        ini(a[i as int]),
    ensures
        r == val(a[i as int]),
{
    unsafe { a[i].assume_init() }
}

/// C: reading a scalar field that may be uninitialized.
#[inline(always)]
pub fn gs<T: Copy>(a: &MaybeUninit<T>) -> (r: T)
    requires
        ini(*a),
    ensures
        r == val(*a),
{
    unsafe { a.assume_init() }
}

/// C: `x = v;` on a field that may be uninitialized.
#[inline(always)]
pub fn mk<T>(v: T) -> (r: MaybeUninit<T>)
    ensures
        ini(r),
        val(r) == v,
{
    MaybeUninit::new(v)
}

/// The heap arrays that BZ2_decompress allocates: tt, ll16, ll4.
pub tracked struct Heap {
    pub tracked tt: Arr<u32>,
    pub tracked ll16: Arr<u16>,
    pub tracked ll4: Arr<u8>,
}

/// Everything BZ2_decompress may touch, apart from the input bytes.
pub tracked struct Perms {
    pub tracked sp: PointsTo<DState>,
    pub tracked strmp: PointsTo<BzStream>,
    pub tracked h: Heap,
}

} // verus!
