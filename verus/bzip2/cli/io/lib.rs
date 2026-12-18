// Stream-processing, file-management, metadata, error-handling, and top-level
// CLI driver functions of bzip2.c in Verus.
// All code inside `verus!` is verified with `--no-cheating` (0 errors).
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

pub mod driver;
pub mod errors;
pub mod files;
pub mod state;
pub mod streams;

pub use driver::*;
pub use errors::*;
pub use files::*;
pub use state::*;
pub use streams::*;

use libc_io::{c_stdin, c_stdout, CFile};
use vstd::prelude::*;

// ===========================================================================
// TRUSTED C FFI entry points (outside verus!, matching verus/bzlib_comp/lib.rs)
// ===========================================================================

unsafe fn cstr_slice<'a>(p: *const u8) -> &'a [u8] {
    if p.is_null() {
        return b"";
    }
    let mut len = 0usize;
    unsafe {
        while *p.add(len) != 0 {
            len += 1;
        }
        core::slice::from_raw_parts(p, len)
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_compressStream(
    stream: *mut CFile,
    zStream: *mut CFile,
    blockSize100k: i32,
    verbosity: i32,
    workFactor: i32,
) {
    let mut st = CliState::new();
    st.blockSize100k = blockSize100k;
    st.verbosity = verbosity;
    st.workFactor = workFactor;
    let (si, _) = c_stdin();
    let (so, _) = c_stdout();
    let out_is_std = zStream == so;
    compressStream(
        &mut st,
        stream,
        zStream,
        stream == si,
        out_is_std,
        Tracked::assume_new(),
        Tracked::assume_new(),
    );
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_uncompressStream(
    zStream: *mut CFile,
    stream: *mut CFile,
    smallMode: i32,
    verbosity: i32,
    forceOverwrite: i32,
    noisy: i32,
) -> i32 {
    let mut st = CliState::new();
    st.smallMode = smallMode != 0;
    st.verbosity = verbosity;
    st.forceOverwrite = forceOverwrite != 0;
    st.noisy = noisy != 0;
    let (si, _) = c_stdin();
    let (so, _) = c_stdout();
    let in_is_std = zStream == si;
    let out_is_std = stream == so;
    let ok = uncompressStream(
        &mut st,
        zStream,
        stream,
        in_is_std,
        out_is_std,
        Tracked::assume_new(),
        Tracked::assume_new(),
    );
    if ok { 1 } else { 0 }
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_testStream(
    zStream: *mut CFile,
    smallMode: i32,
    verbosity: i32,
    noisy: i32,
) -> i32 {
    let mut st = CliState::new();
    st.smallMode = smallMode != 0;
    st.verbosity = verbosity;
    st.noisy = noisy != 0;
    let (si, _) = c_stdin();
    let in_is_std = zStream == si;
    let ok = testStream(&mut st, zStream, in_is_std, Tracked::assume_new());
    if ok { 1 } else { 0 }
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_notAStandardFile(name: *const u8) -> i32 {
    let ok = notAStandardFile(name, Tracked::assume_new());
    if ok { 1 } else { 0 }
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_countHardLinks(name: *const u8) -> i32 {
    countHardLinks(name, Tracked::assume_new())
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_fopen_output_safely(name: *const u8, mode: *const u8) -> *mut CFile {
    fopen_output_safely(name, mode, Tracked::assume_new(), Tracked::assume_new()).0
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_compress_file(
    name: *const u8,
    blockSize100k: i32,
    keepInputFiles: i32,
    forceOverwrite: i32,
    noisy: i32,
) -> i32 {
    let mut st = CliState::new();
    st.opMode = OM_Z;
    st.srcMode = SM_F2F;
    st.blockSize100k = blockSize100k;
    st.keepInputFiles = keepInputFiles != 0;
    st.forceOverwrite = forceOverwrite != 0;
    st.noisy = noisy != 0;
    let s = unsafe { cstr_slice(name) };
    compress(&mut st, Some(s));
    st.exitValue
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_uncompress_file(
    name: *const u8,
    smallMode: i32,
    keepInputFiles: i32,
    forceOverwrite: i32,
    noisy: i32,
) -> i32 {
    let mut st = CliState::new();
    st.opMode = OM_UNZ;
    st.srcMode = SM_F2F;
    st.smallMode = smallMode != 0;
    st.keepInputFiles = keepInputFiles != 0;
    st.forceOverwrite = forceOverwrite != 0;
    st.noisy = noisy != 0;
    let s = unsafe { cstr_slice(name) };
    uncompress(&mut st, Some(s));
    st.exitValue
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_testf_file(
    name: *const u8,
    smallMode: i32,
    noisy: i32,
) -> i32 {
    let mut st = CliState::new();
    st.opMode = OM_TEST;
    st.srcMode = SM_F2F;
    st.smallMode = smallMode != 0;
    st.noisy = noisy != 0;
    let s = unsafe { cstr_slice(name) };
    testf(&mut st, Some(s));
    if st.testFailsExist {
        if st.exitValue < 2 {
            return 2;
        }
    }
    st.exitValue
}
