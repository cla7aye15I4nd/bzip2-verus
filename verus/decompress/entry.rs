// TRUSTED (NOTES.md): the C entry point. Not verified: it asserts that the C
// caller passes what BZ2_decompress requires (dec_pre).
use crate::arr::Arr;
use crate::decompress;
use crate::types::{DState, Perms};
use vstd::prelude::*;

/// Int32 BZ2_decompress ( DState* s ), called by BZ2_bzDecompress (bzlib.c).
#[unsafe(no_mangle)]
pub extern "C" fn BZ2_decompress(s: *mut DState) -> i32 {
    decompress::BZ2_decompress(s, Tracked::assume_new(), Tracked::assume_new())
}
