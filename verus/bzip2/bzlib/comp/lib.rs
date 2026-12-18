// Compression stream layer of bzip2 bzlib.c (lines 90-492) in Verus:
// crate root and extern "C" wrappers.
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

pub use verus_common::arr;
pub use verus_common::estate;
pub use verus_common::crctable;
pub mod spec;
pub mod stream;

pub use crctable::*;
pub use spec::*;
pub use stream::*;

use bzlib_sys::BzStream;
use vstd::prelude::*;

/// TRUSTED (the C FFI boundary, not verified): C-callable wrapper for
/// `BZ2_bzCompressInit`.
#[unsafe(no_mangle)]
pub extern "C" fn verus_bzCompressInit(
    strm: *mut BzStream,
    blockSize100k: i32,
    verbosity: i32,
    workFactor: i32,
) -> i32 {
    BZ2_bzCompressInit(
        strm,
        blockSize100k,
        verbosity,
        workFactor,
        Tracked::assume_new(),
    ).0
}

/// TRUSTED (the C FFI boundary, not verified): C-callable wrapper for
/// `BZ2_bzCompress`.
#[unsafe(no_mangle)]
pub extern "C" fn verus_bzCompress(strm: *mut BzStream, action: i32) -> i32 {
    BZ2_bzCompress(
        strm,
        action,
        Tracked::assume_new(),
        Tracked::assume_new(),
        Tracked::assume_new(),
        Tracked::assume_new(),
    )
}

/// TRUSTED (the C FFI boundary, not verified): C-callable wrapper for
/// `BZ2_bzCompressEnd`.
#[unsafe(no_mangle)]
pub extern "C" fn verus_bzCompressEnd(strm: *mut BzStream) -> i32 {
    BZ2_bzCompressEnd(strm, Tracked::assume_new(), Tracked::assume_new())
}
