// The Verus translation of bzip2's BZ2_decompress (decompress.c) with the
// helpers it uses. Verify: see NOTES.md. Compiled as a staticlib whose
// extern "C" BZ2_decompress replaces decompress.c's in the C library.
#![allow(non_snake_case, non_upper_case_globals, unused_parens, unused_variables, unused_mut)]
#![allow(unused_assignments, unused_imports, dead_code, unused_unsafe)]

pub use verus_common::arr;
pub mod decompress;
pub mod entry;
pub mod huffman;
pub mod lemmas;
pub mod types;

// Layout checks against the C (bzlib_private.h, bzlib.h on x86-64; the C
// numbers are what offsetof/sizeof give, see NOTES.md).
const _: () = {
    use core::mem::{align_of, offset_of, size_of};
    use types::*;
    assert!(size_of::<BzStream>() == 80);
    assert!(offset_of!(BzStream, bzalloc) == 56);
    assert!(offset_of!(BzStream, opaque) == 72);
    assert!(size_of::<DState>() == 64144);
    assert!(align_of::<DState>() == 8);
    assert!(offset_of!(DState, state) == 8);
    assert!(offset_of!(DState, state_out_ch) == 12);
    assert!(offset_of!(DState, state_out_len) == 16);
    assert!(offset_of!(DState, blockRandomised) == 20);
    assert!(offset_of!(DState, rNToGo) == 24);
    assert!(offset_of!(DState, rTPos) == 28);
    assert!(offset_of!(DState, bsBuff) == 32);
    assert!(offset_of!(DState, bsLive) == 36);
    assert!(offset_of!(DState, blockSize100k) == 40);
    assert!(offset_of!(DState, smallDecompress) == 44);
    assert!(offset_of!(DState, currBlockNo) == 48);
    assert!(offset_of!(DState, verbosity) == 52);
    assert!(offset_of!(DState, origPtr) == 56);
    assert!(offset_of!(DState, tPos) == 60);
    assert!(offset_of!(DState, k0) == 64);
    assert!(offset_of!(DState, unzftab) == 68);
    assert!(offset_of!(DState, nblock_used) == 1092);
    assert!(offset_of!(DState, cftab) == 1096);
    assert!(offset_of!(DState, cftabCopy) == 2124);
    assert!(offset_of!(DState, tt) == 3152);
    assert!(offset_of!(DState, ll16) == 3160);
    assert!(offset_of!(DState, ll4) == 3168);
    assert!(offset_of!(DState, storedBlockCRC) == 3176);
    assert!(offset_of!(DState, storedCombinedCRC) == 3180);
    assert!(offset_of!(DState, calculatedBlockCRC) == 3184);
    assert!(offset_of!(DState, calculatedCombinedCRC) == 3188);
    assert!(offset_of!(DState, nInUse) == 3192);
    assert!(offset_of!(DState, inUse) == 3196);
    assert!(offset_of!(DState, inUse16) == 3452);
    assert!(offset_of!(DState, seqToUnseq) == 3468);
    assert!(offset_of!(DState, mtfa) == 3724);
    assert!(offset_of!(DState, mtfbase) == 7820);
    assert!(offset_of!(DState, selector) == 7884);
    assert!(offset_of!(DState, selectorMtf) == 25886);
    assert!(offset_of!(DState, len) == 43888);
    assert!(offset_of!(DState, limit) == OFF_LIMIT);
    assert!(offset_of!(DState, base) == OFF_BASE);
    assert!(offset_of!(DState, perm) == OFF_PERM);
    assert!(offset_of!(DState, minLens) == 64012);
    assert!(offset_of!(DState, save_i) == 64036);
    assert!(offset_of!(DState, save_gMinlen) == 64116);
    assert!(offset_of!(DState, save_gLimit) == 64120);
    assert!(offset_of!(DState, save_gBase) == 64128);
    assert!(offset_of!(DState, save_gPerm) == 64136);
};
