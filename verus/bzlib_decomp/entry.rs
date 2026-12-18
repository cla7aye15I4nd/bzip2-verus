// Thin extern "C" FFI wrappers for differential testing and C integration.
// Mirrors verus/decompress/entry.rs: bridges raw C pointers to Verus tracked permissions.
use crate::bzlib;
use libc_spec::BzStream;
use vstd::prelude::*;

#[unsafe(no_mangle)]
pub extern "C" fn verus_bzDecompressInit(
    strm: *mut BzStream,
    verbosity: i32,
    small: i32,
) -> i32 {
    let mut strm_pt = Tracked::assume_new();
    let (r, _) = bzlib::BZ2_bzDecompressInit(strm, verbosity, small, strm_pt);
    r
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_bzDecompress(strm: *mut BzStream) -> i32 {
    let mut strm_pt = Tracked::assume_new();
    let mut perm_opt = Tracked::assume_new();
    let inp = Tracked::assume_new();
    let mut outp = Tracked::assume_new();
    bzlib::BZ2_bzDecompress(strm, strm_pt, perm_opt, inp, outp)
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_bzDecompressEnd(strm: *mut BzStream) -> i32 {
    let mut strm_pt = Tracked::assume_new();
    let mut perm_opt = Tracked::assume_new();
    bzlib::BZ2_bzDecompressEnd(strm, strm_pt, perm_opt)
}
