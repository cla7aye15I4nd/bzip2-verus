// Verified high-level FILE* API of bzip2 (bzlib.c lines 885-1380):
// crate root and thin extern "C" FFI wrappers.
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

pub mod file_api;
pub use file_api::*;

use core::ffi::c_void;
use libc_io::CFile;
use vstd::prelude::*;

/// TRUSTED (C FFI boundary): C-callable wrapper for `BZ2_bzWriteOpen`.
#[unsafe(no_mangle)]
pub extern "C" fn verus_bzWriteOpen(
    bzerror: *mut i32,
    f: *mut CFile,
    blockSize100k: i32,
    verbosity: i32,
    workFactor: i32,
) -> *mut c_void {
    let mut bzerr_pt = Tracked::assume_new();
    let fp = Tracked::assume_new();
    let (p, _) = BZ2_bzWriteOpen(
        bzerror,
        f,
        blockSize100k,
        verbosity,
        workFactor,
        bzerr_pt,
        fp,
    );
    p as *mut c_void
}

/// TRUSTED (C FFI boundary): C-callable wrapper for `BZ2_bzWrite`.
#[unsafe(no_mangle)]
pub extern "C" fn verus_bzWrite(
    bzerror: *mut i32,
    b: *mut c_void,
    buf: *mut c_void,
    len: i32,
) {
    let mut bzerr_pt = Tracked::assume_new();
    let mut bzf_perm = Tracked::assume_new();
    let fp = Tracked::assume_new();
    let in_arr = Tracked::assume_new();
    BZ2_bzWrite(
        bzerror,
        b as *mut u8,
        buf as *mut u8,
        len,
        bzerr_pt,
        bzf_perm,
        fp,
        in_arr,
    );
}

/// TRUSTED (C FFI boundary): C-callable wrapper for `BZ2_bzWriteClose64`.
#[unsafe(no_mangle)]
pub extern "C" fn verus_bzWriteClose64(
    bzerror: *mut i32,
    b: *mut c_void,
    abandon: i32,
    nbytes_in_lo32: *mut u32,
    nbytes_in_hi32: *mut u32,
    nbytes_out_lo32: *mut u32,
    nbytes_out_hi32: *mut u32,
) {
    let mut bzerr_pt = Tracked::assume_new();
    let mut bzf_perm = Tracked::assume_new();
    let fp = Tracked::assume_new();
    let mut in_lo = Tracked::assume_new();
    let mut in_hi = Tracked::assume_new();
    let mut out_lo = Tracked::assume_new();
    let mut out_hi = Tracked::assume_new();
    BZ2_bzWriteClose64(
        bzerror,
        b as *mut u8,
        abandon,
        nbytes_in_lo32,
        nbytes_in_hi32,
        nbytes_out_lo32,
        nbytes_out_hi32,
        bzerr_pt,
        bzf_perm,
        fp,
        in_lo,
        in_hi,
        out_lo,
        out_hi,
    );
}

/// TRUSTED (C FFI boundary): C-callable wrapper for `BZ2_bzReadOpen`.
#[unsafe(no_mangle)]
pub extern "C" fn verus_bzReadOpen(
    bzerror: *mut i32,
    f: *mut CFile,
    verbosity: i32,
    small: i32,
    unused: *mut c_void,
    nUnused: i32,
) -> *mut c_void {
    let mut bzerr_pt = Tracked::assume_new();
    let fp = Tracked::assume_new();
    let unused_arr = Tracked::assume_new();
    let (p, _) = BZ2_bzReadOpen(
        bzerror,
        f,
        verbosity,
        small,
        unused as *mut u8,
        nUnused,
        bzerr_pt,
        fp,
        unused_arr,
    );
    p as *mut c_void
}

/// TRUSTED (C FFI boundary): C-callable wrapper for `BZ2_bzReadClose`.
#[unsafe(no_mangle)]
pub extern "C" fn verus_bzReadClose(bzerror: *mut i32, b: *mut c_void) {
    let mut bzerr_pt = Tracked::assume_new();
    let mut bzf_perm = Tracked::assume_new();
    BZ2_bzReadClose(bzerror, b as *mut u8, bzerr_pt, bzf_perm);
}

/// TRUSTED (C FFI boundary): C-callable wrapper for `BZ2_bzRead`.
#[unsafe(no_mangle)]
pub extern "C" fn verus_bzRead(
    bzerror: *mut i32,
    b: *mut c_void,
    buf: *mut c_void,
    len: i32,
) -> i32 {
    let mut bzerr_pt = Tracked::assume_new();
    let mut bzf_perm = Tracked::assume_new();
    let fp = Tracked::assume_new();
    let mut out_arr = Tracked::assume_new();
    BZ2_bzRead(
        bzerror,
        b as *mut u8,
        buf as *mut u8,
        len,
        bzerr_pt,
        bzf_perm,
        fp,
        out_arr,
    )
}

/// TRUSTED (C FFI boundary): C-callable wrapper for `BZ2_bzReadGetUnused`.
#[unsafe(no_mangle)]
pub extern "C" fn verus_bzReadGetUnused(
    bzerror: *mut i32,
    b: *mut c_void,
    unused: *mut *mut c_void,
    nUnused: *mut i32,
) {
    let mut bzerr_pt = Tracked::assume_new();
    let mut bzf_perm = Tracked::assume_new();
    let mut unused_pt = Tracked::assume_new();
    let mut nunused_pt = Tracked::assume_new();
    BZ2_bzReadGetUnused(
        bzerror,
        b as *mut u8,
        unused,
        nUnused,
        bzerr_pt,
        bzf_perm,
        unused_pt,
        nunused_pt,
    );
}

/// TRUSTED (C FFI boundary): C-callable wrapper for `BZ2_bzlibVersion`.
#[unsafe(no_mangle)]
pub extern "C" fn verus_bzlibVersion() -> *const i8 {
    BZ2_bzlibVersion().as_ptr() as *const i8
}
