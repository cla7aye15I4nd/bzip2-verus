// Top-level file operations (compress, uncompress, testf) translated from
// build/src/bzip2.c, with static verification of patches/cli-0002 (checking
// stat() == 0 before reading st_mode).
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

use crate::errors::*;
use crate::files::*;
use crate::state::*;
use crate::streams::*;
use core::mem::MaybeUninit;
use libc_io::{
    c_errno, c_fclose, c_fflush, c_fileno, c_fopen, c_isatty, c_remove, c_stat, c_stderr, c_stdin,
    c_stdout, c_write_stderr_bytes, stat_mode, CFile, CStatBuf, FilePerm,
};
use libc_spec::malloc_block;
use vstd::prelude::*;
use vstd::std_specs::maybe_uninit::MaybeUninitAdditionalSpecFns;

verus! {

/// Helper: allocate a C string from `st.inName` (or call `outOfMemory`).
fn alloc_in_cstr(st: &mut CliState) -> (r: (*mut u8, Tracked<libc_io::arr::Arr<u8>>))
    requires
        old(st).wf(),
    ensures
        malloc_block(r.0, r.1@.n as int),
        final(st).wf(),
        final(st).has_file_meta == old(st).has_file_meta,
        final(st).fileMetaInfo == old(st).fileMetaInfo,
        final(st).srcMode == old(st).srcMode,
        final(st).opMode == old(st).opMode,
        final(st).inName_len == old(st).inName_len,
        final(st).outName_len == old(st).outName_len,
        r.0@.addr != 0,
        libc_io::cstr_valid(r.1@),
        r.1@.base == r.0,
{
    let (p, Tracked(opt)) = try_alloc_cstr(&st.inName, st.inName_len);
    if p.addr() == 0 {
        outOfMemory(st);
    }
    (p, Tracked(opt.tracked_unwrap()))
}

/// Helper: allocate a C string from `st.outName` (or call `outOfMemory`).
fn alloc_out_cstr(st: &mut CliState) -> (r: (*mut u8, Tracked<libc_io::arr::Arr<u8>>))
    requires
        old(st).wf(),
    ensures
        malloc_block(r.0, r.1@.n as int),
        final(st).wf(),
        final(st).has_file_meta == old(st).has_file_meta,
        final(st).fileMetaInfo == old(st).fileMetaInfo,
        final(st).srcMode == old(st).srcMode,
        final(st).opMode == old(st).opMode,
        final(st).inName_len == old(st).inName_len,
        final(st).outName_len == old(st).outName_len,
        r.0@.addr != 0,
        libc_io::cstr_valid(r.1@),
        r.1@.base == r.0,
{
    let (p, Tracked(opt)) = try_alloc_cstr(&st.outName, st.outName_len);
    if p.addr() == 0 {
        outOfMemory(st);
    }
    (p, Tracked(opt.tracked_unwrap()))
}

/// Helper: allocate a 2-char C string mode (or call `outOfMemory`).
fn alloc_mode2(st: &mut CliState, b0: u8, b1: u8) -> (r: (*mut u8, Tracked<libc_io::arr::Arr<u8>>))
    requires
        old(st).wf(),
    ensures
        malloc_block(r.0, r.1@.n as int),
        final(st).wf(),
        final(st).has_file_meta == old(st).has_file_meta,
        final(st).fileMetaInfo == old(st).fileMetaInfo,
        final(st).srcMode == old(st).srcMode,
        final(st).opMode == old(st).opMode,
        final(st).inName_len == old(st).inName_len,
        final(st).outName_len == old(st).outName_len,
        r.0@.addr != 0,
        libc_io::cstr_valid(r.1@),
        r.1@.base == r.0,
{
    let (p, Tracked(opt)) = try_alloc_cstr2(b0, b1);
    if p.addr() == 0 {
        outOfMemory(st);
    }
    (p, Tracked(opt.tracked_unwrap()))
}

fn copy_in_name(st: &mut CliState, from: &[u8])
    requires
        old(st).wf(),
    ensures
        final(st).wf(),
        final(st).inName_len <= MAX_FILE_NAME_COPY,
        final(st).srcMode == old(st).srcMode,
        final(st).opMode == old(st).opMode,
        final(st).outName_len == old(st).outName_len,
{
    let mut buf = st.inName;
    let mut len = st.inName_len;
    copyFileName(st, &mut buf, &mut len, from);
    st.inName = buf;
    st.inName_len = len;
}

fn copy_out_name(st: &mut CliState, from: &[u8])
    requires
        old(st).wf(),
    ensures
        final(st).wf(),
        final(st).outName_len <= MAX_FILE_NAME_COPY,
        final(st).srcMode == old(st).srcMode,
        final(st).opMode == old(st).opMode,
        final(st).inName_len == old(st).inName_len,
{
    let mut buf = st.outName;
    let mut len = st.outName_len;
    copyFileName(st, &mut buf, &mut len, from);
    st.outName = buf;
    st.outName_len = len;
}

/// Shared helper for patches/cli-0002: stat(inName) == 0 before reading st_mode,
/// and check not a directory. Returns `true` if ok to proceed, `false` if error reported.
fn check_input_stat_not_dir(st: &mut CliState) -> (ok: bool)
    requires
        old(st).wf(),
    ensures
        final(st).wf(),
        final(st).srcMode == old(st).srcMode,
        final(st).opMode == old(st).opMode,
        final(st).has_file_meta == old(st).has_file_meta,
        final(st).fileMetaInfo == old(st).fileMetaInfo,
{
    let (in_p, Tracked(in_a)) = alloc_in_cstr(st);
    let mut stat_buf: MaybeUninit<CStatBuf> = MaybeUninit::uninit();
    let sr = c_stat(in_p as *const u8, &mut stat_buf, Tracked(&in_a));
    free_buf(in_p, Tracked(in_a));
    if sr != 0 {
        write_stderr_slice(&st.progName, st.progName_len);
        c_write_stderr_bytes(b": Can't stat input file ");
        write_stderr_slice(&st.inName, st.inName_len);
        c_write_stderr_bytes(b": errno=");
        write_stderr_i32(c_errno());
        c_write_stderr_bytes(b".\n");
        setExit(st, 1);
        return false;
    }
    let sb = unsafe { stat_buf.assume_init() };
    if (stat_mode(&sb) & S_IFMT) == S_IFDIR {
        write_stderr_slice(&st.progName, st.progName_len);
        c_write_stderr_bytes(b": Input file ");
        write_stderr_slice(&st.inName, st.inName_len);
        c_write_stderr_bytes(b" is a directory.\n");
        setExit(st, 1);
        return false;
    }
    true
}

/// Shared helper for F2F checks: notAStandardFile, output file exists, countHardLinks,
/// and saveInputFileMetaInfo. Returns `true` if ok to proceed.
fn check_f2f_and_save_meta(st: &mut CliState, cant_guess: bool) -> (ok: bool)
    requires
        old(st).wf(),
    ensures
        final(st).wf(),
        final(st).srcMode == old(st).srcMode,
        final(st).opMode == old(st).opMode,
{
    if st.srcMode == SM_F2F && !st.forceOverwrite {
        let (in_p, Tracked(in_a)) = alloc_in_cstr(st);
        let non_std = notAStandardFile(in_p as *const u8, Tracked(&in_a));
        free_buf(in_p, Tracked(in_a));
        if non_std {
            if st.noisy {
                write_stderr_slice(&st.progName, st.progName_len);
                c_write_stderr_bytes(b": Input file ");
                write_stderr_slice(&st.inName, st.inName_len);
                c_write_stderr_bytes(b" is not a normal file.\n");
            }
            setExit(st, 1);
            return false;
        }
    }

    if cant_guess && st.noisy {
        write_stderr_slice(&st.progName, st.progName_len);
        c_write_stderr_bytes(b": Can't guess original name for ");
        write_stderr_slice(&st.inName, st.inName_len);
        c_write_stderr_bytes(b" -- using ");
        write_stderr_slice(&st.outName, st.outName_len);
        c_write_stderr_bytes(b"\n");
    }

    if st.srcMode == SM_F2F {
        let (out_p, Tracked(out_a)) = alloc_out_cstr(st);
        let out_exists = fileExists(out_p as *const u8, Tracked(&out_a));
        if out_exists {
            if st.forceOverwrite {
                let _ = c_remove(out_p as *const u8, Tracked(&out_a));
                free_buf(out_p, Tracked(out_a));
            } else {
                free_buf(out_p, Tracked(out_a));
                write_stderr_slice(&st.progName, st.progName_len);
                c_write_stderr_bytes(b": Output file ");
                write_stderr_slice(&st.outName, st.outName_len);
                c_write_stderr_bytes(b" already exists.\n");
                setExit(st, 1);
                return false;
            }
        } else {
            free_buf(out_p, Tracked(out_a));
        }
    }

    if st.srcMode == SM_F2F && !st.forceOverwrite {
        let (in_p, Tracked(in_a)) = alloc_in_cstr(st);
        let n = countHardLinks(in_p as *const u8, Tracked(&in_a));
        free_buf(in_p, Tracked(in_a));
        if n > 0 {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": Input file ");
            write_stderr_slice(&st.inName, st.inName_len);
            c_write_stderr_bytes(b" has ");
            write_stderr_i32(n);
            if n > 1 {
                c_write_stderr_bytes(b" other links.\n");
            } else {
                c_write_stderr_bytes(b" other link.\n");
            }
            setExit(st, 1);
            return false;
        }
    }

    if st.srcMode == SM_F2F {
        let (in_p, Tracked(in_a)) = alloc_in_cstr(st);
        saveInputFileMetaInfo(st, in_p as *const u8, Tracked(&in_a));
        free_buf(in_p, Tracked(in_a));
    }
    true
}

/// Helper: open input/output streams for `compress` according to `st.srcMode`.
fn open_compress_streams(st: &mut CliState) -> (r: (
    bool,
    *mut CFile,
    *mut CFile,
    bool,
    Tracked<Option<FilePerm>>,
    Tracked<Option<FilePerm>>,
))
    requires
        old(st).wf(),
    ensures
        final(st).wf(),
        final(st).srcMode == old(st).srcMode,
        final(st).opMode == old(st).opMode,
        final(st).has_file_meta == old(st).has_file_meta,
        final(st).fileMetaInfo == old(st).fileMetaInfo,
        r.0 ==> {
            &&& r.1@.addr != 0
            &&& r.2@.addr != 0
            &&& r.4@.is_some()
            &&& r.5@.is_some()
            &&& r.4@.unwrap().ptr() == r.1
            &&& r.5@.unwrap().ptr() == r.2
            &&& r.4@.unwrap().is_std() == (old(st).srcMode == SM_I2O)
            &&& r.3 == r.5@.unwrap().is_std()
        },
{
    if st.srcMode == SM_I2O {
        let (si, Tracked(si_fp)) = c_stdin();
        let (so, Tracked(so_fp)) = c_stdout();
        if c_isatty(c_fileno(so, Tracked(&so_fp))) != 0 {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": I won't write compressed data to a terminal.\n");
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": For help, type: `");
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b" --help'.\n");
            setExit(st, 1);
            return (false, core::ptr::null_mut(), core::ptr::null_mut(), false, Tracked(None), Tracked(None));
        }
        (true, si, so, true, Tracked(Some(si_fp)), Tracked(Some(so_fp)))
    } else if st.srcMode == SM_F2O {
        let (in_p, Tracked(in_a)) = alloc_in_cstr(st);
        let (rb_p, Tracked(rb_a)) = alloc_mode2(st, b'r', b'b');
        let (f_in, Tracked(f_in_fp)) =
            c_fopen(in_p as *const u8, rb_p as *const u8, Tracked(&in_a), Tracked(&rb_a));
        free_buf(rb_p, Tracked(rb_a));
        free_buf(in_p, Tracked(in_a));
        let (so, Tracked(so_fp)) = c_stdout();
        if c_isatty(c_fileno(so, Tracked(&so_fp))) != 0 {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": I won't write compressed data to a terminal.\n");
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": For help, type: `");
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b" --help'.\n");
            if f_in.addr() != 0 {
                let _ = c_fclose(f_in, Tracked(f_in_fp));
            }
            setExit(st, 1);
            return (false, core::ptr::null_mut(), core::ptr::null_mut(), false, Tracked(None), Tracked(None));
        }
        if f_in.addr() == 0 {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": Can't open input file ");
            write_stderr_slice(&st.inName, st.inName_len);
            c_write_stderr_bytes(b": errno=");
            write_stderr_i32(c_errno());
            c_write_stderr_bytes(b".\n");
            setExit(st, 1);
            return (false, core::ptr::null_mut(), core::ptr::null_mut(), false, Tracked(None), Tracked(None));
        }
        (true, f_in, so, true, Tracked(Some(f_in_fp)), Tracked(Some(so_fp)))
    } else if st.srcMode == SM_F2F {
        let (in_p, Tracked(in_a)) = alloc_in_cstr(st);
        let (rb_p, Tracked(rb_a)) = alloc_mode2(st, b'r', b'b');
        let (f_in, Tracked(f_in_fp)) =
            c_fopen(in_p as *const u8, rb_p as *const u8, Tracked(&in_a), Tracked(&rb_a));
        free_buf(rb_p, Tracked(rb_a));
        free_buf(in_p, Tracked(in_a));

        let (out_p, Tracked(out_a)) = alloc_out_cstr(st);
        let (wb_p, Tracked(wb_a)) = alloc_mode2(st, b'w', b'b');
        let (f_out, Tracked(f_out_opt)) = fopen_output_safely(
            out_p as *const u8,
            wb_p as *const u8,
            Tracked(&out_a),
            Tracked(&wb_a),
        );
        free_buf(wb_p, Tracked(wb_a));
        free_buf(out_p, Tracked(out_a));

        if f_out.addr() == 0 {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": Can't create output file ");
            write_stderr_slice(&st.outName, st.outName_len);
            c_write_stderr_bytes(b": errno=");
            write_stderr_i32(c_errno());
            c_write_stderr_bytes(b".\n");
            if f_in.addr() != 0 {
                let _ = c_fclose(f_in, Tracked(f_in_fp));
            }
            setExit(st, 1);
            return (false, core::ptr::null_mut(), core::ptr::null_mut(), false, Tracked(None), Tracked(None));
        }
        let tracked f_out_fp = f_out_opt.tracked_unwrap();
        if f_in.addr() == 0 {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": Can't open input file ");
            write_stderr_slice(&st.inName, st.inName_len);
            c_write_stderr_bytes(b": errno=");
            write_stderr_i32(c_errno());
            c_write_stderr_bytes(b".\n");
            let _ = c_fclose(f_out, Tracked(f_out_fp));
            setExit(st, 1);
            return (false, core::ptr::null_mut(), core::ptr::null_mut(), false, Tracked(None), Tracked(None));
        }
        (true, f_in, f_out, false, Tracked(Some(f_in_fp)), Tracked(Some(f_out_fp)))
    } else {
        panic(st, b"compress: bad srcMode");
    }
}

/// Helper: open input/output streams for `uncompress` according to `st.srcMode`.
fn open_uncompress_streams(st: &mut CliState) -> (r: (
    bool,
    *mut CFile,
    *mut CFile,
    bool,
    bool,
    Tracked<Option<FilePerm>>,
    Tracked<Option<FilePerm>>,
))
    requires
        old(st).wf(),
    ensures
        final(st).wf(),
        final(st).srcMode == old(st).srcMode,
        final(st).opMode == old(st).opMode,
        final(st).has_file_meta == old(st).has_file_meta,
        final(st).fileMetaInfo == old(st).fileMetaInfo,
        r.0 ==> {
            &&& r.1@.addr != 0
            &&& r.2@.addr != 0
            &&& r.5@.is_some()
            &&& r.6@.is_some()
            &&& r.5@.unwrap().ptr() == r.1
            &&& r.6@.unwrap().ptr() == r.2
            &&& r.3 == r.5@.unwrap().is_std()
            &&& r.4 == r.6@.unwrap().is_std()
        },
{
    if st.srcMode == SM_I2O {
        let (si, Tracked(si_fp)) = c_stdin();
        let (so, Tracked(so_fp)) = c_stdout();
        if c_isatty(c_fileno(si, Tracked(&si_fp))) != 0 {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": I won't read compressed data from a terminal.\n");
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": For help, type: `");
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b" --help'.\n");
            setExit(st, 1);
            return (false, core::ptr::null_mut(), core::ptr::null_mut(), false, false, Tracked(None), Tracked(None));
        }
        (true, si, so, true, true, Tracked(Some(si_fp)), Tracked(Some(so_fp)))
    } else if st.srcMode == SM_F2O {
        let (in_p, Tracked(in_a)) = alloc_in_cstr(st);
        let (rb_p, Tracked(rb_a)) = alloc_mode2(st, b'r', b'b');
        let (f_in, Tracked(f_in_fp)) =
            c_fopen(in_p as *const u8, rb_p as *const u8, Tracked(&in_a), Tracked(&rb_a));
        free_buf(rb_p, Tracked(rb_a));
        free_buf(in_p, Tracked(in_a));
        let (so, Tracked(so_fp)) = c_stdout();
        if f_in.addr() == 0 {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": Can't open input file ");
            write_stderr_slice(&st.inName, st.inName_len);
            c_write_stderr_bytes(b": errno=");
            write_stderr_i32(c_errno());
            c_write_stderr_bytes(b".\n");
            setExit(st, 1);
            return (false, core::ptr::null_mut(), core::ptr::null_mut(), false, false, Tracked(None), Tracked(None));
        }
        (true, f_in, so, false, true, Tracked(Some(f_in_fp)), Tracked(Some(so_fp)))
    } else if st.srcMode == SM_F2F {
        let (in_p, Tracked(in_a)) = alloc_in_cstr(st);
        let (rb_p, Tracked(rb_a)) = alloc_mode2(st, b'r', b'b');
        let (f_in, Tracked(f_in_fp)) =
            c_fopen(in_p as *const u8, rb_p as *const u8, Tracked(&in_a), Tracked(&rb_a));
        free_buf(rb_p, Tracked(rb_a));
        free_buf(in_p, Tracked(in_a));

        let (out_p, Tracked(out_a)) = alloc_out_cstr(st);
        let (wb_p, Tracked(wb_a)) = alloc_mode2(st, b'w', b'b');
        let (f_out, Tracked(f_out_opt)) = fopen_output_safely(
            out_p as *const u8,
            wb_p as *const u8,
            Tracked(&out_a),
            Tracked(&wb_a),
        );
        free_buf(wb_p, Tracked(wb_a));
        free_buf(out_p, Tracked(out_a));

        if f_out.addr() == 0 {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": Can't create output file ");
            write_stderr_slice(&st.outName, st.outName_len);
            c_write_stderr_bytes(b": errno=");
            write_stderr_i32(c_errno());
            c_write_stderr_bytes(b".\n");
            if f_in.addr() != 0 {
                let _ = c_fclose(f_in, Tracked(f_in_fp));
            }
            setExit(st, 1);
            return (false, core::ptr::null_mut(), core::ptr::null_mut(), false, false, Tracked(None), Tracked(None));
        }
        let tracked f_out_fp = f_out_opt.tracked_unwrap();
        if f_in.addr() == 0 {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": Can't open input file ");
            write_stderr_slice(&st.inName, st.inName_len);
            c_write_stderr_bytes(b": errno=");
            write_stderr_i32(c_errno());
            c_write_stderr_bytes(b".\n");
            let _ = c_fclose(f_out, Tracked(f_out_fp));
            setExit(st, 1);
            return (false, core::ptr::null_mut(), core::ptr::null_mut(), false, false, Tracked(None), Tracked(None));
        }
        (true, f_in, f_out, false, false, Tracked(Some(f_in_fp)), Tracked(Some(f_out_fp)))
    } else {
        panic(st, b"uncompress: bad srcMode");
    }
}

/// Helper: check if `st.inName` exists.
fn in_file_exists(st: &mut CliState) -> (r: bool)
    requires
        old(st).wf(),
    ensures
        final(st).wf(),
        final(st).srcMode == old(st).srcMode,
        final(st).opMode == old(st).opMode,
        final(st).has_file_meta == old(st).has_file_meta,
        final(st).fileMetaInfo == old(st).fileMetaInfo,
{
    let (in_p, Tracked(in_a)) = alloc_in_cstr(st);
    let exists = fileExists(in_p as *const u8, Tracked(&in_a));
    free_buf(in_p, Tracked(in_a));
    exists
}

/// Helper: remove `st.inName`, calling `ioError` on failure.
fn remove_in_file_or_err(st: &mut CliState)
    requires
        old(st).wf(),
    ensures
        final(st).wf(),
{
    let (in_p, Tracked(in_a)) = alloc_in_cstr(st);
    let ret_val = c_remove(in_p as *const u8, Tracked(&in_a));
    free_buf(in_p, Tracked(in_a));
    if ret_val != 0 {
        ioError(st);
    }
}

/// Helper: remove `st.outName`, calling `ioError` on failure.
fn remove_out_file_or_err(st: &mut CliState)
    requires
        old(st).wf(),
    ensures
        final(st).wf(),
{
    let (out_p, Tracked(out_a)) = alloc_out_cstr(st);
    let ret_val = c_remove(out_p as *const u8, Tracked(&out_a));
    free_buf(out_p, Tracked(out_a));
    if ret_val != 0 {
        ioError(st);
    }
}

/// Helper: apply saved time info to `st.outName`.
fn apply_saved_time_out(st: &mut CliState)
    requires
        old(st).wf(),
        old(st).has_file_meta,
    ensures
        final(st).wf(),
{
    let (out_p, Tracked(out_a)) = alloc_out_cstr(st);
    applySavedTimeInfoToOutputFile(st, out_p as *const u8, Tracked(&out_a));
    free_buf(out_p, Tracked(out_a));
}

fn setup_compress_names(st: &mut CliState, name: Option<&[u8]>)
    requires
        old(st).wf(),
        !(name.is_none() && old(st).srcMode != SM_I2O),
    ensures
        final(st).wf(),
        final(st).srcMode == old(st).srcMode,
        final(st).opMode == old(st).opMode,
{
    if st.srcMode == SM_I2O {
        copy_in_name(st, b"(stdin)");
        copy_out_name(st, b"(stdout)");
    } else if st.srcMode == SM_F2F {
        let nm = name.unwrap();
        copy_in_name(st, nm);
        copy_out_name(st, nm);
        append_suffix(&mut st.outName, &mut st.outName_len, b".bz2");
    } else if st.srcMode == SM_F2O {
        let nm = name.unwrap();
        copy_in_name(st, nm);
        copy_out_name(st, b"(stdout)");
    }
}

fn has_compressed_suffix(st: &CliState) -> (r: bool)
    requires
        st.wf(),
{
    has_suffix(&st.inName, st.inName_len, b".bz2")
        || has_suffix(&st.inName, st.inName_len, b".bz")
        || has_suffix(&st.inName, st.inName_len, b".tbz2")
        || has_suffix(&st.inName, st.inName_len, b".tbz")
}

fn setup_uncompress_names(st: &mut CliState, name: Option<&[u8]>) -> (cant_guess: bool)
    requires
        old(st).wf(),
        !(name.is_none() && old(st).srcMode != SM_I2O),
    ensures
        final(st).wf(),
        final(st).srcMode == old(st).srcMode,
        final(st).opMode == old(st).opMode,
{
    let mut cantGuess: bool = false;
    if st.srcMode == SM_I2O {
        copy_in_name(st, b"(stdin)");
        copy_out_name(st, b"(stdout)");
    } else if st.srcMode == SM_F2F {
        let nm = name.unwrap();
        copy_in_name(st, nm);
        copy_out_name(st, nm);
        let mapped = map_suffix(&mut st.outName, &mut st.outName_len, b".bz2", b"")
            || map_suffix(&mut st.outName, &mut st.outName_len, b".bz", b"")
            || map_suffix(&mut st.outName, &mut st.outName_len, b".tbz2", b".tar")
            || map_suffix(&mut st.outName, &mut st.outName_len, b".tbz", b".tar");
        if !mapped {
            cantGuess = true;
            if st.outName_len + 4 < FILE_NAME_LEN {
                append_suffix(&mut st.outName, &mut st.outName_len, b".out");
            }
        }
    } else if st.srcMode == SM_F2O {
        let nm = name.unwrap();
        copy_in_name(st, nm);
        copy_out_name(st, b"(stdout)");
    }
    cantGuess
}

fn report_cant_open_in(st: &mut CliState)
    requires
        old(st).wf(),
    ensures
        final(st).wf(),
{
    write_stderr_slice(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": Can't open input file ");
    write_stderr_slice(&st.inName, st.inName_len);
    c_write_stderr_bytes(b": errno=");
    write_stderr_i32(c_errno());
    c_write_stderr_bytes(b".\n");
    setExit(st, 1);
}

fn report_has_suffix(st: &mut CliState)
    requires
        old(st).wf(),
    ensures
        final(st).wf(),
{
    if st.noisy {
        write_stderr_slice(&st.progName, st.progName_len);
        c_write_stderr_bytes(b": Input file ");
        write_stderr_slice(&st.inName, st.inName_len);
        c_write_stderr_bytes(b" already has compressed suffix.\n");
    }
    setExit(st, 1);
}

/// C: `compress(name)`
#[verifier::spinoff_prover]
#[verifier::rlimit(50)]
pub fn compress(st: &mut CliState, name: Option<&[u8]>)
    requires
        old(st).wf(),
    ensures
        final(st).wf(),
{
    st.deleteOutputOnInterrupt = false;
    st.has_file_meta = false;

    if name.is_none() && st.srcMode != SM_I2O {
        panic(st, b"compress: bad modes\n");
    }

    setup_compress_names(st, name);

    if st.srcMode != SM_I2O {
        let exists = in_file_exists(st);
        if !exists {
            report_cant_open_in(st);
            return;
        }
    }

    if has_compressed_suffix(st) {
        report_has_suffix(st);
        return;
    }

    // patches/cli-0002: check c_stat() == 0 before reading stat_mode!
    if st.srcMode == SM_F2F || st.srcMode == SM_F2O {
        if !check_input_stat_not_dir(st) {
            return;
        }
    }

    if !check_f2f_and_save_meta(st, false) {
        return;
    }

    compress_file(st);
}

fn compress_file(st: &mut CliState)
    requires
        old(st).wf(),
    ensures
        final(st).wf(),
{
    let (ok, inStr, outStr, out_is_std, Tracked(in_opt), Tracked(out_opt)) =
        open_compress_streams(st);
    if !ok {
        return;
    }
    let tracked in_fp = in_opt.tracked_unwrap();
    let tracked out_fp = out_opt.tracked_unwrap();

    if st.verbosity >= 1 {
        c_write_stderr_bytes(b"  ");
        write_stderr_slice(&st.inName, st.inName_len);
        c_write_stderr_bytes(b": ");
        pad(st, st.inName_len);
        let (se, Tracked(se_fp)) = c_stderr();
        let _ = c_fflush(se, Tracked(&se_fp));
    }

    st.outputHandleJustInCase = outStr;
    st.deleteOutputOnInterrupt = true;
    let in_is_std = st.srcMode == SM_I2O;
    compressStream(st, inStr, outStr, in_is_std, out_is_std, Tracked(in_fp), Tracked(out_fp));
    st.outputHandleJustInCase = core::ptr::null_mut();

    if st.srcMode == SM_F2F {
        if st.has_file_meta {
            apply_saved_time_out(st);
        }
        st.deleteOutputOnInterrupt = false;
        if !st.keepInputFiles {
            remove_in_file_or_err(st);
        }
    }

    st.deleteOutputOnInterrupt = false;
}

/// C: `uncompress(name)`
pub fn uncompress(st: &mut CliState, name: Option<&[u8]>)
    requires
        old(st).wf(),
    ensures
        final(st).wf(),
{
    st.deleteOutputOnInterrupt = false;
    st.has_file_meta = false;

    if name.is_none() && st.srcMode != SM_I2O {
        panic(st, b"uncompress: bad modes\n");
    }

    let cantGuess = setup_uncompress_names(st, name);

    if st.srcMode != SM_I2O {
        let exists = in_file_exists(st);
        if !exists {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": Can't open input file ");
            write_stderr_slice(&st.inName, st.inName_len);
            c_write_stderr_bytes(b": errno=");
            write_stderr_i32(c_errno());
            c_write_stderr_bytes(b".\n");
            setExit(st, 1);
            return;
        }
    }

    // patches/cli-0002: check c_stat() == 0 before reading stat_mode!
    if st.srcMode == SM_F2F || st.srcMode == SM_F2O {
        if !check_input_stat_not_dir(st) {
            return;
        }
    }

    if !check_f2f_and_save_meta(st, cantGuess) {
        return;
    }

    let (ok, inStr, outStr, in_is_std, out_is_std, Tracked(in_opt), Tracked(out_opt)) =
        open_uncompress_streams(st);
    if !ok {
        return;
    }
    let tracked in_fp = in_opt.tracked_unwrap();
    let tracked out_fp = out_opt.tracked_unwrap();

    if st.verbosity >= 1 {
        c_write_stderr_bytes(b"  ");
        write_stderr_slice(&st.inName, st.inName_len);
        c_write_stderr_bytes(b": ");
        pad(st, st.inName_len);
        let (se, Tracked(se_fp)) = c_stderr();
        let _ = c_fflush(se, Tracked(&se_fp));
    }

    st.outputHandleJustInCase = outStr;
    st.deleteOutputOnInterrupt = true;
    let magicNumberOK = uncompressStream(
        st,
        inStr,
        outStr,
        in_is_std,
        out_is_std,
        Tracked(in_fp),
        Tracked(out_fp),
    );
    st.outputHandleJustInCase = core::ptr::null_mut();

    if magicNumberOK {
        if st.srcMode == SM_F2F {
            if st.has_file_meta {
                apply_saved_time_out(st);
            }
            st.deleteOutputOnInterrupt = false;
            if !st.keepInputFiles {
                remove_in_file_or_err(st);
            }
        }
    } else {
        st.unzFailsExist = true;
        st.deleteOutputOnInterrupt = false;
        if st.srcMode == SM_F2F {
            remove_out_file_or_err(st);
        }
    }
    st.deleteOutputOnInterrupt = false;

    if magicNumberOK {
        if st.verbosity >= 1 {
            c_write_stderr_bytes(b"done\n");
        }
    } else {
        setExit(st, 2);
        if st.verbosity >= 1 {
            c_write_stderr_bytes(b"not a bzip2 file.\n");
        } else {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": ");
            write_stderr_slice(&st.inName, st.inName_len);
            c_write_stderr_bytes(b" is not a bzip2 file.\n");
        }
    }
}

/// C: `testf(name)`
pub fn testf(st: &mut CliState, name: Option<&[u8]>)
    requires
        old(st).wf(),
    ensures
        final(st).wf(),
{
    st.deleteOutputOnInterrupt = false;

    if name.is_none() && st.srcMode != SM_I2O {
        panic(st, b"testf: bad modes\n");
    }

    copy_out_name(st, b"(none)");
    if st.srcMode == SM_I2O {
        copy_in_name(st, b"(stdin)");
    } else {
        let nm = name.unwrap();
        copy_in_name(st, nm);
    }

    if st.srcMode != SM_I2O {
        let (in_p, Tracked(in_a)) = alloc_in_cstr(st);
        let exists = fileExists(in_p as *const u8, Tracked(&in_a));
        free_buf(in_p, Tracked(in_a));
        if !exists {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": Can't open input ");
            write_stderr_slice(&st.inName, st.inName_len);
            c_write_stderr_bytes(b": errno=");
            write_stderr_i32(c_errno());
            c_write_stderr_bytes(b".\n");
            setExit(st, 1);
            return;
        }
    }

    // patches/cli-0002: check c_stat() == 0 before reading stat_mode!
    if st.srcMode != SM_I2O {
        let (in_p, Tracked(in_a)) = alloc_in_cstr(st);
        let mut stat_buf: MaybeUninit<CStatBuf> = MaybeUninit::uninit();
        let sr = c_stat(in_p as *const u8, &mut stat_buf, Tracked(&in_a));
        free_buf(in_p, Tracked(in_a));
        if sr != 0 {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": Can't stat input file ");
            write_stderr_slice(&st.inName, st.inName_len);
            c_write_stderr_bytes(b": errno=");
            write_stderr_i32(c_errno());
            c_write_stderr_bytes(b".\n");
            setExit(st, 1);
            return;
        }
        let sb = unsafe { stat_buf.assume_init() };
        if (stat_mode(&sb) & S_IFMT) == S_IFDIR {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": Input file ");
            write_stderr_slice(&st.inName, st.inName_len);
            c_write_stderr_bytes(b" is a directory.\n");
            setExit(st, 1);
            return;
        }
    }

    let inStr: *mut CFile;
    let in_is_std: bool;
    let tracked in_fp: FilePerm;

    if st.srcMode == SM_I2O {
        let (si, Tracked(si_fp)) = c_stdin();
        if c_isatty(c_fileno(si, Tracked(&si_fp))) != 0 {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": I won't read compressed data from a terminal.\n");
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": For help, type: `");
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b" --help'.\n");
            setExit(st, 1);
            return;
        }
        inStr = si;
        in_is_std = true;
        proof { in_fp = si_fp; }
    } else if st.srcMode == SM_F2O || st.srcMode == SM_F2F {
        let (in_p, Tracked(in_a)) = alloc_in_cstr(st);
        let (rb_p, Tracked(rb_a)) = alloc_mode2(st, b'r', b'b');
        let (f_in, Tracked(f_in_fp)) =
            c_fopen(in_p as *const u8, rb_p as *const u8, Tracked(&in_a), Tracked(&rb_a));
        free_buf(rb_p, Tracked(rb_a));
        free_buf(in_p, Tracked(in_a));
        if f_in.addr() == 0 {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": Can't open input file ");
            write_stderr_slice(&st.inName, st.inName_len);
            c_write_stderr_bytes(b": errno=");
            write_stderr_i32(c_errno());
            c_write_stderr_bytes(b".\n");
            setExit(st, 1);
            return;
        }
        inStr = f_in;
        in_is_std = false;
        proof { in_fp = f_in_fp; }
    } else {
        panic(st, b"testf: bad srcMode");
    }

    if st.verbosity >= 1 {
        c_write_stderr_bytes(b"  ");
        write_stderr_slice(&st.inName, st.inName_len);
        c_write_stderr_bytes(b": ");
        pad(st, st.inName_len);
        let (se, Tracked(se_fp)) = c_stderr();
        let _ = c_fflush(se, Tracked(&se_fp));
    }

    st.outputHandleJustInCase = core::ptr::null_mut();
    let allOK = testStream(st, inStr, in_is_std, Tracked(in_fp));

    if allOK && st.verbosity >= 1 {
        c_write_stderr_bytes(b"ok\n");
    }
    if !allOK {
        st.testFailsExist = true;
    }
}

} // verus!
