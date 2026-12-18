// Stream processing functions (myfeof, compressStream, uncompressStream, testStream)
// translated from build/src/bzip2.c, directly calling verified verus_bzlib_file::file_api
// and libc_io::c_rewind, with static verification of:
//   - patches/cli-0001 (BZ2_bzReadClose before forced copy in uncompressStream)
//   - patches/cli-0003 (closing input FILE* on every error path in testStream)
//   - patches/counters-0003 (firstStream bool instead of Int32 streamNo)
//   - buffer bounds (5000 bytes for ibuf/obuf/unused) and memory/fd cleanup.
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

use crate::errors::*;
use crate::files::applySavedFileAttrToOutputFile;
use crate::state::*;
use core::ffi::c_void;
use libc_io::arr::{rd, wr, Arr};
use libc_io::{
    c_fclose, c_ferror, c_fflush, c_fgetc, c_fileno, c_fread, c_fwrite, c_rewind, c_ungetc,
    c_write_stderr_bytes, CFile, FilePerm,
};
use libc_spec::{c_free, c_malloc, BzStream};
use verus_bzlib_file::file_api::{
    bzfile_buf_ptr, bzfile_inv, bzfile_meta_ptr, bzfile_strm_ptr, join_arr, split_arr,
    BZ2_bzRead, BZ2_bzReadClose, BZ2_bzReadGetUnused, BZ2_bzReadOpen, BZ2_bzWrite,
    BZ2_bzWriteClose64, BZ2_bzWriteOpen, BzFileMeta, BzFilePerm, BZFILE_BUF_OFF,
    BZFILE_STRM_OFF, BZ_CONFIG_ERROR, BZ_DATA_ERROR, BZ_DATA_ERROR_MAGIC, BZ_IO_ERROR,
    BZ_MAX_UNUSED, BZ_MEM_ERROR, BZ_OK, BZ_STREAM_END, BZ_UNEXPECTED_EOF,
};
use vstd::layout::{align_of, size_of};
use vstd::prelude::*;
use vstd::raw_ptr::{ptr_mut_read, ptr_mut_write, ptr_ref, PointsTo};

verus! {

broadcast use {
    vstd::raw_ptr::group_raw_ptr_axioms,
    vstd::layout::layout_of_primitives,
};

/// Allocate a single `i32` via `c_malloc` for passing `bzerror: *mut i32`.
fn alloc_i32() -> (r: (*mut i32, Tracked<Option<PointsTo<i32>>>))
    ensures
        r.0.addr() != 0 ==> {
            &&& r.1@.is_some()
            &&& r.1@.unwrap().ptr() == r.0
            &&& r.1@.unwrap().is_init()
        },
        r.0.addr() == 0 ==> r.1@.is_none(),
{
    let sz: usize = core::mem::size_of::<i32>();
    let al: usize = core::mem::align_of::<i32>();
    if sz != 4 || al != 4 {
        return (core::ptr::null_mut(), Tracked(None));
    }
    let (raw_p, Tracked(raw)) = c_malloc(4);
    if raw_p.addr() == 0 {
        (core::ptr::null_mut(), Tracked(None))
    } else {
        let p: *mut i32 = raw_p as *mut i32;
        let tracked mut pt: PointsTo<i32> = raw.into_typed::<i32>(p.addr());
        ptr_mut_write(p, Tracked(&mut pt), 0i32);
        (p, Tracked(Some(pt)))
    }
}

/// Free a single `i32` allocated by `alloc_i32`.
fn free_i32(p: *mut i32, Tracked(pt): Tracked<PointsTo<i32>>)
    requires
        p.addr() != 0,
        pt.ptr() == p,
        pt.is_init(),
{
    assert(size_of::<i32>() == 4);
    let tracked mut pt = pt;
    let _ = ptr_mut_read(p, Tracked(&mut pt));
    let tracked raw = pt.into_raw();
    c_free(p as *mut u8, Tracked(raw));
}

/// Allocate a single `*mut c_void` via `c_malloc` for `BZ2_bzReadGetUnused`.
fn alloc_cvoid_ptr() -> (r: (*mut *mut c_void, Tracked<Option<PointsTo<*mut c_void>>>))
    ensures
        r.0.addr() != 0 ==> {
            &&& r.1@.is_some()
            &&& r.1@.unwrap().ptr() == r.0
            &&& r.1@.unwrap().is_init()
        },
        r.0.addr() == 0 ==> r.1@.is_none(),
{
    let sz: usize = core::mem::size_of::<*mut c_void>();
    let al: usize = core::mem::align_of::<*mut c_void>();
    if sz == 0 || sz > isize::MAX as usize || al != 8 {
        return (core::ptr::null_mut(), Tracked(None));
    }
    let (raw_p, Tracked(raw)) = c_malloc(sz);
    if raw_p.addr() == 0 {
        (core::ptr::null_mut(), Tracked(None))
    } else {
        let p: *mut *mut c_void = raw_p as *mut *mut c_void;
        let tracked mut pt: PointsTo<*mut c_void> = raw.into_typed::<*mut c_void>(p.addr());
        ptr_mut_write(p, Tracked(&mut pt), core::ptr::null_mut());
        (p, Tracked(Some(pt)))
    }
}

/// C: `myfeof(f)`
pub fn myfeof(f: *mut CFile, Tracked(fp): Tracked<&FilePerm>) -> (r: bool)
    requires
        f@.addr != 0,
        fp.ptr == f,
{
    let c = c_fgetc(f, Tracked(fp));
    if c == EOF {
        return true;
    }
    let _ = c_ungetc(c, f, Tracked(fp));
    false
}

/// Dispatch fatal compressStream errors (always diverges).
fn compress_err_dispatch(st: &mut CliState, bzerr: i32) -> !
    requires
        old(st).wf(),
{
    if bzerr == BZ_CONFIG_ERROR {
        configError(st);
    } else if bzerr == BZ_MEM_ERROR {
        outOfMemory(st);
    } else if bzerr == BZ_IO_ERROR {
        ioError(st);
    } else {
        panic(st, b"compress:unexpected error");
    }
}

/// C: `compressStream(stream, zStream)`
#[verifier::exec_allows_no_decreases_clause]
pub fn compressStream(
    st: &mut CliState,
    stream: *mut CFile,
    zStream: *mut CFile,
    out_is_std: bool,
    Tracked(in_fp): Tracked<FilePerm>,
    Tracked(out_fp): Tracked<FilePerm>,
)
    requires
        old(st).wf(),
        stream@.addr != 0,
        zStream@.addr != 0,
        in_fp.ptr == stream,
        out_fp.ptr == zStream,
        out_is_std == out_fp.is_std,
    ensures
        final(st).wf(),
{
    if c_ferror(stream, Tracked(&in_fp)) != 0 {
        ioError(st);
    }
    if c_ferror(zStream, Tracked(&out_fp)) != 0 {
        ioError(st);
    }

    let (ibuf, Tracked(ibuf_opt)) = try_alloc_buf(5000);
    if ibuf.addr() == 0 {
        outOfMemory(st);
    }
    let tracked mut ibuf_a = ibuf_opt.tracked_unwrap();

    let (bzerr_p, Tracked(mut bzerr_pt)) = alloc_i32();
    if bzerr_p.addr() == 0 {
        free_buf(ibuf, Tracked(ibuf_a));
        outOfMemory(st);
    }

    let (bzf, Tracked(mut bzf_perm)) = BZ2_bzWriteOpen(
        bzerr_p,
        zStream,
        st.blockSize100k,
        st.verbosity,
        st.workFactor,
        Tracked(&mut bzerr_pt),
        Tracked(Some(&out_fp)),
    );
    let bzerr_open: i32 = *ptr_ref(bzerr_p, Tracked(bzerr_pt.tracked_borrow()));
    if bzf.addr() == 0 || bzerr_open != BZ_OK {
        if bzf.addr() != 0 {
            let tracked mut no_u32_1: Option<PointsTo<u32>> = None;
            let tracked mut no_u32_2: Option<PointsTo<u32>> = None;
            let tracked mut no_u32_3: Option<PointsTo<u32>> = None;
            let tracked mut no_u32_4: Option<PointsTo<u32>> = None;
            BZ2_bzWriteClose64(
                bzerr_p,
                bzf,
                1,
                core::ptr::null_mut(),
                core::ptr::null_mut(),
                core::ptr::null_mut(),
                core::ptr::null_mut(),
                Tracked(&mut bzerr_pt),
                Tracked(&mut bzf_perm),
                Tracked(Some(&out_fp)),
                Tracked(&mut no_u32_1),
                Tracked(&mut no_u32_2),
                Tracked(&mut no_u32_3),
                Tracked(&mut no_u32_4),
            );
        }
        free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
        free_buf(ibuf, Tracked(ibuf_a));
        compress_err_dispatch(st, bzerr_open);
    }

    if st.verbosity >= 2 {
        c_write_stderr_bytes(b"\n");
    }

    let mut total_in: u64 = 0;

    loop
        invariant
            st.wf(),
            stream@.addr != 0,
            zStream@.addr != 0,
            in_fp.ptr == stream,
            out_fp.ptr == zStream,
            out_fp.is_std == out_is_std,
            bzf.addr() != 0,
            bzf_perm.is_some(),
            bzfile_inv(bzf, bzf_perm.unwrap()),
            bzf_perm.unwrap().meta.value().handle == zStream,
            bzerr_p.addr() != 0,
            bzerr_pt.is_some(),
            bzerr_pt.unwrap().ptr() == bzerr_p,
            ibuf.addr() != 0,
            ibuf.addr() + 5000 < usize::MAX,
            ibuf_a.wf(),
            ibuf_a.base == ibuf,
            ibuf_a.n == 5000,
    {
        if myfeof(stream, Tracked(&in_fp)) {
            break;
        }
        let nIbuf = c_fread(ibuf, 5000, stream, Tracked(&mut ibuf_a), Tracked(&in_fp));
        if c_ferror(stream, Tracked(&in_fp)) != 0 {
            let tracked mut no_u32_1: Option<PointsTo<u32>> = None;
            let tracked mut no_u32_2: Option<PointsTo<u32>> = None;
            let tracked mut no_u32_3: Option<PointsTo<u32>> = None;
            let tracked mut no_u32_4: Option<PointsTo<u32>> = None;
            BZ2_bzWriteClose64(
                bzerr_p,
                bzf,
                1,
                core::ptr::null_mut(),
                core::ptr::null_mut(),
                core::ptr::null_mut(),
                core::ptr::null_mut(),
                Tracked(&mut bzerr_pt),
                Tracked(&mut bzf_perm),
                Tracked(Some(&out_fp)),
                Tracked(&mut no_u32_1),
                Tracked(&mut no_u32_2),
                Tracked(&mut no_u32_3),
                Tracked(&mut no_u32_4),
            );
            free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
            free_buf(ibuf, Tracked(ibuf_a));
            ioError(st);
        }
        if nIbuf > 0 {
            if total_in <= u64::MAX - (nIbuf as u64) {
                total_in = total_in + (nIbuf as u64);
            }
            let tracked (head_a, tail_a) = split_arr(ibuf_a, nIbuf as nat);
            BZ2_bzWrite(
                bzerr_p,
                bzf,
                ibuf,
                nIbuf as i32,
                Tracked(&mut bzerr_pt),
                Tracked(&mut bzf_perm),
                Tracked(Some(&out_fp)),
                Tracked(Some(&head_a)),
            );
            proof {
                ibuf_a = join_arr(head_a, tail_a);
            }
            let bzerr: i32 = *ptr_ref(bzerr_p, Tracked(bzerr_pt.tracked_borrow()));
            if bzerr != BZ_OK {
                let tracked mut no_u32_1: Option<PointsTo<u32>> = None;
                let tracked mut no_u32_2: Option<PointsTo<u32>> = None;
                let tracked mut no_u32_3: Option<PointsTo<u32>> = None;
                let tracked mut no_u32_4: Option<PointsTo<u32>> = None;
                BZ2_bzWriteClose64(
                    bzerr_p,
                    bzf,
                    1,
                    core::ptr::null_mut(),
                    core::ptr::null_mut(),
                    core::ptr::null_mut(),
                    core::ptr::null_mut(),
                    Tracked(&mut bzerr_pt),
                    Tracked(&mut bzf_perm),
                    Tracked(Some(&out_fp)),
                    Tracked(&mut no_u32_1),
                    Tracked(&mut no_u32_2),
                    Tracked(&mut no_u32_3),
                    Tracked(&mut no_u32_4),
                );
                free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
                free_buf(ibuf, Tracked(ibuf_a));
                compress_err_dispatch(st, bzerr);
            }
        }
    }

    free_buf(ibuf, Tracked(ibuf_a));

    let tracked mut no_u32_1: Option<PointsTo<u32>> = None;
    let tracked mut no_u32_2: Option<PointsTo<u32>> = None;
    let tracked mut no_u32_3: Option<PointsTo<u32>> = None;
    let tracked mut no_u32_4: Option<PointsTo<u32>> = None;
    BZ2_bzWriteClose64(
        bzerr_p,
        bzf,
        0,
        core::ptr::null_mut(),
        core::ptr::null_mut(),
        core::ptr::null_mut(),
        core::ptr::null_mut(),
        Tracked(&mut bzerr_pt),
        Tracked(&mut bzf_perm),
        Tracked(Some(&out_fp)),
        Tracked(&mut no_u32_1),
        Tracked(&mut no_u32_2),
        Tracked(&mut no_u32_3),
        Tracked(&mut no_u32_4),
    );
    let bzerr: i32 = *ptr_ref(bzerr_p, Tracked(bzerr_pt.tracked_borrow()));
    free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
    if bzerr != BZ_OK {
        compress_err_dispatch(st, bzerr);
    }

    if c_ferror(zStream, Tracked(&out_fp)) != 0 {
        ioError(st);
    }
    let ret = c_fflush(zStream, Tracked(&out_fp));
    if ret == EOF {
        ioError(st);
    }
    if !out_is_std {
        let fd = c_fileno(zStream, Tracked(&out_fp));
        if fd < 0 {
            ioError(st);
        }
        if st.has_file_meta {
            applySavedFileAttrToOutputFile(st, fd);
        }
        let ret_cl = c_fclose(zStream, Tracked(out_fp));
        st.outputHandleJustInCase = core::ptr::null_mut();
        if ret_cl == EOF {
            ioError(st);
        }
    }
    st.outputHandleJustInCase = core::ptr::null_mut();
    if c_ferror(stream, Tracked(&in_fp)) != 0 {
        ioError(st);
    }
    let ret_in = c_fclose(stream, Tracked(in_fp));
    if ret_in == EOF {
        ioError(st);
    }

    if st.verbosity >= 1 {
        if total_in == 0 {
            c_write_stderr_bytes(b" no data compressed.\n");
        } else {
            write_stderr_u64(total_in);
            c_write_stderr_bytes(b" in.\n");
        }
    }
}

/// Handle non-OK / non-STREAM_END error in uncompressStream after `BZ2_bzReadClose`.
fn uncompress_err_handler(
    st: &mut CliState,
    bzerr: i32,
    firstStream: bool,
    zStream: *mut CFile,
    stream: *mut CFile,
    in_is_std: bool,
    out_is_std: bool,
    Tracked(in_fp): Tracked<FilePerm>,
    Tracked(out_fp): Tracked<FilePerm>,
) -> (r: bool)
    requires
        old(st).wf(),
        zStream@.addr != 0,
        stream@.addr != 0,
        in_fp.ptr == zStream,
        out_fp.ptr == stream,
        in_is_std == in_fp.is_std,
        out_is_std == out_fp.is_std,
    ensures
        final(st).wf(),
{
    if bzerr == BZ_CONFIG_ERROR {
        configError(st);
    } else if bzerr == BZ_IO_ERROR {
        ioError(st);
    } else if bzerr == BZ_DATA_ERROR {
        crcError(st);
    } else if bzerr == BZ_MEM_ERROR {
        outOfMemory(st);
    } else if bzerr == BZ_UNEXPECTED_EOF {
        compressedStreamEOF(st);
    } else if bzerr == BZ_DATA_ERROR_MAGIC {
        if !in_is_std {
            let _ = c_fclose(zStream, Tracked(in_fp));
        }
        if !out_is_std {
            let _ = c_fclose(stream, Tracked(out_fp));
        }
        if firstStream {
            false
        } else {
            if st.noisy {
                c_write_stderr_bytes(b"\n");
                write_stderr_slice(&st.progName, st.progName_len);
                c_write_stderr_bytes(b": ");
                write_stderr_slice(&st.inName, st.inName_len);
                c_write_stderr_bytes(b": trailing garbage after EOF ignored\n");
            }
            true
        }
    } else {
        panic(st, b"decompress:unexpected error");
    }
}

/// C: `uncompressStream(zStream, stream)`
/// Statically enforces:
/// - patches/cli-0001: `BZ2_bzReadClose` is called before `c_rewind` and forced copy.
/// - patches/counters-0003: uses `firstStream: bool` instead of `Int32 streamNo`.
#[verifier::exec_allows_no_decreases_clause]
pub fn uncompressStream(
    st: &mut CliState,
    zStream: *mut CFile,
    stream: *mut CFile,
    in_is_std: bool,
    out_is_std: bool,
    Tracked(in_fp): Tracked<FilePerm>,
    Tracked(out_fp): Tracked<FilePerm>,
) -> (r: bool)
    requires
        old(st).wf(),
        zStream@.addr != 0,
        stream@.addr != 0,
        in_fp.ptr == zStream,
        out_fp.ptr == stream,
        in_is_std == in_fp.is_std,
        out_is_std == out_fp.is_std,
    ensures
        final(st).wf(),
{
    if c_ferror(stream, Tracked(&out_fp)) != 0 {
        ioError(st);
    }
    if c_ferror(zStream, Tracked(&in_fp)) != 0 {
        ioError(st);
    }

    let (obuf, Tracked(obuf_opt)) = try_alloc_buf(5000);
    if obuf.addr() == 0 {
        outOfMemory(st);
    }
    let tracked mut obuf_a = obuf_opt.tracked_unwrap();

    let (unused, Tracked(unused_opt)) = try_alloc_buf(BZ_MAX_UNUSED as usize);
    if unused.addr() == 0 {
        free_buf(obuf, Tracked(obuf_a));
        outOfMemory(st);
    }
    let tracked mut unused_a = unused_opt.tracked_unwrap();

    let (bzerr_p, Tracked(mut bzerr_pt)) = alloc_i32();
    if bzerr_p.addr() == 0 {
        free_buf(unused, Tracked(unused_a));
        free_buf(obuf, Tracked(obuf_a));
        outOfMemory(st);
    }

    let mut firstStream: bool = true;
    let mut nUnused: i32 = 0;

    loop
        invariant
            st.wf(),
            zStream@.addr != 0,
            stream@.addr != 0,
            in_fp.ptr == zStream,
            in_fp.is_std == in_is_std,
            out_fp.ptr == stream,
            out_fp.is_std == out_is_std,
            bzerr_p.addr() != 0,
            bzerr_pt.is_some(),
            bzerr_pt.unwrap().ptr() == bzerr_p,
            bzerr_pt.unwrap().is_init(),
            obuf.addr() != 0,
            obuf.addr() + 5000 < usize::MAX,
            obuf_a.wf(),
            obuf_a.base == obuf,
            obuf_a.n == 5000,
            unused.addr() != 0,
            unused_a.wf(),
            unused_a.base == unused,
            unused_a.n == BZ_MAX_UNUSED as nat,
            0 <= nUnused <= BZ_MAX_UNUSED,
            forall|k: int| 0 <= k < nUnused ==> #[trigger] unused_a.init(k),
    {
        let small_i: i32 = if st.smallMode { 1 } else { 0 };
        let (bzf, Tracked(mut bzf_perm)) = BZ2_bzReadOpen(
            bzerr_p,
            zStream,
            st.verbosity,
            small_i,
            unused,
            nUnused,
            Tracked(&mut bzerr_pt),
            Tracked(Some(&in_fp)),
            Tracked(Some(&unused_a)),
        );
        let mut bzerr: i32 = *ptr_ref(bzerr_p, Tracked(bzerr_pt.tracked_borrow()));
        if bzf.addr() == 0 || bzerr != BZ_OK {
            BZ2_bzReadClose(
                bzerr_p,
                bzf,
                Tracked(&mut bzerr_pt),
                Tracked(&mut bzf_perm),
            );
            free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
            free_buf(unused, Tracked(unused_a));
            free_buf(obuf, Tracked(obuf_a));
            return uncompress_err_handler(
                st,
                bzerr,
                firstStream,
                zStream,
                stream,
                in_is_std,
                out_is_std,
                Tracked(in_fp),
                Tracked(out_fp),
            );
        }

        let mut hit_magic: bool = false;
        while bzerr == BZ_OK
            invariant
                st.wf(),
                zStream@.addr != 0,
                stream@.addr != 0,
                in_fp.ptr == zStream,
                in_fp.is_std == in_is_std,
                out_fp.ptr == stream,
                out_fp.is_std == out_is_std,
                bzf.addr() != 0,
                bzf_perm.is_some(),
                bzfile_inv(bzf, bzf_perm.unwrap()),
                bzf_perm.unwrap().meta.value().handle == zStream,
                bzerr_p.addr() != 0,
                bzerr_pt.is_some(),
                bzerr_pt.unwrap().ptr() == bzerr_p,
                bzerr_pt.unwrap().is_init(),
                obuf.addr() != 0,
                obuf.addr() + 5000 < usize::MAX,
                obuf_a.wf(),
                obuf_a.base == obuf,
                obuf_a.n == 5000,
                unused.addr() != 0,
                unused_a.wf(),
                unused_a.base == unused,
                unused_a.n == BZ_MAX_UNUSED as nat,
        {
            let meta_ptr: *mut BzFileMeta = bzf as *mut BzFileMeta;
            let cur_last_err: i32 = ptr_ref(
                meta_ptr,
                Tracked(&bzf_perm.tracked_borrow().meta),
            ).lastErr;
            if cur_last_err != BZ_OK && cur_last_err != BZ_STREAM_END {
                bzerr = cur_last_err;
                break;
            }
            let tracked mut obuf_wrap: Option<Arr<u8>> = Some(obuf_a);
            let nread: i32 = BZ2_bzRead(
                bzerr_p,
                bzf,
                obuf,
                5000,
                Tracked(&mut bzerr_pt),
                Tracked(&mut bzf_perm),
                Tracked(Some(&in_fp)),
                Tracked(&mut obuf_wrap),
            );
            proof {
                obuf_a = obuf_wrap.tracked_unwrap();
            }
            bzerr = *ptr_ref(bzerr_p, Tracked(bzerr_pt.tracked_borrow()));
            if bzerr == BZ_DATA_ERROR_MAGIC {
                hit_magic = true;
                break;
            }
            if (bzerr == BZ_OK || bzerr == BZ_STREAM_END) && nread > 0 {
                let _ = c_fwrite(
                    obuf as *const u8,
                    nread as usize,
                    stream,
                    Tracked(&obuf_a),
                    Tracked(&out_fp),
                );
            }
            if c_ferror(stream, Tracked(&out_fp)) != 0 {
                BZ2_bzReadClose(
                    bzerr_p,
                    bzf,
                    Tracked(&mut bzerr_pt),
                    Tracked(&mut bzf_perm),
                );
                free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
                free_buf(unused, Tracked(unused_a));
                free_buf(obuf, Tracked(obuf_a));
                ioError(st);
            }
        }

        if hit_magic {
            if st.forceOverwrite {
                // patches/cli-0001: MUST close bzf before rewinding and copying zStream.
                BZ2_bzReadClose(
                    bzerr_p,
                    bzf,
                    Tracked(&mut bzerr_pt),
                    Tracked(&mut bzf_perm),
                );
                c_rewind(zStream, Tracked(&in_fp));
                loop
                    invariant
                        st.wf(),
                        zStream@.addr != 0,
                        stream@.addr != 0,
                        in_fp.ptr == zStream,
                        in_fp.is_std == in_is_std,
                        out_fp.ptr == stream,
                        out_fp.is_std == out_is_std,
                        bzerr_p.addr() != 0,
                        bzerr_pt.is_some(),
                        bzerr_pt.unwrap().ptr() == bzerr_p,
                        bzerr_pt.unwrap().is_init(),
                        obuf.addr() != 0,
                        obuf_a.wf(),
                        obuf_a.base == obuf,
                        obuf_a.n == 5000,
                        unused.addr() != 0,
                        unused_a.wf(),
                        unused_a.base == unused,
                        unused_a.n == BZ_MAX_UNUSED as nat,
                {
                    if myfeof(zStream, Tracked(&in_fp)) {
                        break;
                    }
                    let nread =
                        c_fread(obuf, 5000, zStream, Tracked(&mut obuf_a), Tracked(&in_fp));
                    if c_ferror(zStream, Tracked(&in_fp)) != 0 {
                        free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
                        free_buf(unused, Tracked(unused_a));
                        free_buf(obuf, Tracked(obuf_a));
                        ioError(st);
                    }
                    if nread > 0 {
                        let _ = c_fwrite(
                            obuf as *const u8,
                            nread,
                            stream,
                            Tracked(&obuf_a),
                            Tracked(&out_fp),
                        );
                    }
                    if c_ferror(stream, Tracked(&out_fp)) != 0 {
                        free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
                        free_buf(unused, Tracked(unused_a));
                        free_buf(obuf, Tracked(obuf_a));
                        ioError(st);
                    }
                }
                break;
            } else {
                BZ2_bzReadClose(
                    bzerr_p,
                    bzf,
                    Tracked(&mut bzerr_pt),
                    Tracked(&mut bzf_perm),
                );
                free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
                free_buf(unused, Tracked(unused_a));
                free_buf(obuf, Tracked(obuf_a));
                return uncompress_err_handler(
                    st,
                    bzerr,
                    firstStream,
                    zStream,
                    stream,
                    in_is_std,
                    out_is_std,
                    Tracked(in_fp),
                    Tracked(out_fp),
                );
            }
        }

        if bzerr != BZ_STREAM_END {
            BZ2_bzReadClose(
                bzerr_p,
                bzf,
                Tracked(&mut bzerr_pt),
                Tracked(&mut bzf_perm),
            );
            free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
            free_buf(unused, Tracked(unused_a));
            free_buf(obuf, Tracked(obuf_a));
            return uncompress_err_handler(
                st,
                bzerr,
                firstStream,
                zStream,
                stream,
                in_is_std,
                out_is_std,
                Tracked(in_fp),
                Tracked(out_fp),
            );
        }

        let (unused_tmp_p, Tracked(mut unused_tmp_pt)) = alloc_cvoid_ptr();
        let (nunused_p, Tracked(mut nunused_pt)) = alloc_i32();
        if unused_tmp_p.addr() == 0 || nunused_p.addr() == 0 {
            BZ2_bzReadClose(
                bzerr_p,
                bzf,
                Tracked(&mut bzerr_pt),
                Tracked(&mut bzf_perm),
            );
            free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
            free_buf(unused, Tracked(unused_a));
            free_buf(obuf, Tracked(obuf_a));
            outOfMemory(st);
        }

        BZ2_bzReadGetUnused(
            bzerr_p,
            bzf,
            unused_tmp_p,
            nunused_p,
            Tracked(&mut bzerr_pt),
            Tracked(&mut bzf_perm),
            Tracked(&mut unused_tmp_pt),
            Tracked(&mut nunused_pt),
        );
        let gu_err: i32 = *ptr_ref(bzerr_p, Tracked(bzerr_pt.tracked_borrow()));
        if gu_err != BZ_OK {
            BZ2_bzReadClose(
                bzerr_p,
                bzf,
                Tracked(&mut bzerr_pt),
                Tracked(&mut bzf_perm),
            );
            free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
            free_buf(unused, Tracked(unused_a));
            free_buf(obuf, Tracked(obuf_a));
            panic(st, b"decompress:bzReadGetUnused");
        }

        let meta_ptr: *mut BzFileMeta = bzf as *mut BzFileMeta;
        let strm_ptr: *mut BzStream = bzf.with_addr(bzf.addr() + BZFILE_STRM_OFF) as *mut BzStream;
        let buf_ptr: *mut u8 = bzf.with_addr(bzf.addr() + BZFILE_BUF_OFF);
        let is_writing: u8 = ptr_ref(meta_ptr, Tracked(&bzf_perm.tracked_borrow().meta)).writing;
        if is_writing != 0 {
            BZ2_bzReadClose(
                bzerr_p,
                bzf,
                Tracked(&mut bzerr_pt),
                Tracked(&mut bzf_perm),
            );
            free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
            free_buf(unused, Tracked(unused_a));
            free_buf(obuf, Tracked(obuf_a));
            panic(st, b"decompress:bzReadGetUnused");
        }

        let buf_n: i32 = ptr_ref(meta_ptr, Tracked(&bzf_perm.tracked_borrow().meta)).bufN;
        let avail_in: u32 = ptr_ref(
            strm_ptr,
            Tracked(bzf_perm.tracked_borrow().strm.tracked_borrow()),
        ).avail_in;
        let next_n_unused: i32 = avail_in as i32;
        let start_idx: usize = (buf_n - next_n_unused) as usize;

        let mut i: i32 = 0;
        while i < next_n_unused
            invariant
                0 <= i <= next_n_unused <= buf_n <= BZ_MAX_UNUSED,
                start_idx == (buf_n - next_n_unused) as usize,
                bzf_perm.is_some(),
                bzfile_inv(bzf, bzf_perm.unwrap()),
                bzf_perm.unwrap().meta.value().writing == 0,
                bzf_perm.unwrap().meta.value().bufN == buf_n,
                buf_ptr == bzfile_buf_ptr(bzf),
                unused_a.wf(),
                unused_a.base == unused,
                unused_a.n == BZ_MAX_UNUSED as nat,
                forall|k: int| 0 <= k < i ==> #[trigger] unused_a.init(k),
            decreases next_n_unused - i,
        {
            let b = rd(
                buf_ptr,
                start_idx + (i as usize),
                Tracked(bzf_perm.tracked_borrow().buf.tracked_borrow()),
            );
            wr(unused, i as usize, b, Tracked(&mut unused_a));
            i += 1;
        }
        nUnused = next_n_unused;

        BZ2_bzReadClose(
            bzerr_p,
            bzf,
            Tracked(&mut bzerr_pt),
            Tracked(&mut bzf_perm),
        );
        let cl_err: i32 = *ptr_ref(bzerr_p, Tracked(bzerr_pt.tracked_borrow()));
        if cl_err != BZ_OK {
            free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
            free_buf(unused, Tracked(unused_a));
            free_buf(obuf, Tracked(obuf_a));
            panic(st, b"decompress:bzReadGetUnused");
        }

        if nUnused == 0 && myfeof(zStream, Tracked(&in_fp)) {
            break;
        }
        firstStream = false;
    }

    // closeok:
    free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
    free_buf(unused, Tracked(unused_a));
    free_buf(obuf, Tracked(obuf_a));

    if c_ferror(zStream, Tracked(&in_fp)) != 0 {
        ioError(st);
    }
    if !out_is_std {
        let fd = c_fileno(stream, Tracked(&out_fp));
        if fd < 0 {
            ioError(st);
        }
        if st.has_file_meta {
            applySavedFileAttrToOutputFile(st, fd);
        }
    }
    let ret_in = c_fclose(zStream, Tracked(in_fp));
    if ret_in == EOF {
        ioError(st);
    }

    if c_ferror(stream, Tracked(&out_fp)) != 0 {
        ioError(st);
    }
    let ret_fl = c_fflush(stream, Tracked(&out_fp));
    if ret_fl != 0 {
        ioError(st);
    }
    if !out_is_std {
        let ret_out = c_fclose(stream, Tracked(out_fp));
        st.outputHandleJustInCase = core::ptr::null_mut();
        if ret_out == EOF {
            ioError(st);
        }
    }
    st.outputHandleJustInCase = core::ptr::null_mut();
    if st.verbosity >= 2 {
        c_write_stderr_bytes(b"\n    ");
    }
    true
}

/// Handle error path in testStream after `BZ2_bzReadClose`.
/// Statically enforces patches/cli-0003: closes `zStream` when `!in_is_std` on
/// BZ_DATA_ERROR, BZ_UNEXPECTED_EOF, and BZ_DATA_ERROR_MAGIC.
fn test_err_handler(
    st: &mut CliState,
    bzerr: i32,
    firstStream: bool,
    zStream: *mut CFile,
    in_is_std: bool,
    Tracked(in_fp): Tracked<FilePerm>,
) -> (r: bool)
    requires
        old(st).wf(),
        zStream@.addr != 0,
        in_fp.ptr == zStream,
        in_is_std == in_fp.is_std,
    ensures
        final(st).wf(),
{
    if st.verbosity == 0 {
        write_stderr_slice(&st.progName, st.progName_len);
        c_write_stderr_bytes(b": ");
        write_stderr_slice(&st.inName, st.inName_len);
        c_write_stderr_bytes(b": ");
    }
    if bzerr == BZ_CONFIG_ERROR {
        configError(st);
    } else if bzerr == BZ_IO_ERROR {
        ioError(st);
    } else if bzerr == BZ_DATA_ERROR {
        c_write_stderr_bytes(b"data integrity (CRC) error in data\n");
        if !in_is_std {
            let _ = c_fclose(zStream, Tracked(in_fp));
        }
        false
    } else if bzerr == BZ_MEM_ERROR {
        outOfMemory(st);
    } else if bzerr == BZ_UNEXPECTED_EOF {
        c_write_stderr_bytes(b"file ends unexpectedly\n");
        if !in_is_std {
            let _ = c_fclose(zStream, Tracked(in_fp));
        }
        false
    } else if bzerr == BZ_DATA_ERROR_MAGIC {
        if !in_is_std {
            let _ = c_fclose(zStream, Tracked(in_fp));
        }
        if firstStream {
            c_write_stderr_bytes(b"bad magic number (file not created by bzip2)\n");
            false
        } else {
            if st.noisy {
                c_write_stderr_bytes(b"trailing garbage after EOF ignored\n");
            }
            true
        }
    } else {
        panic(st, b"test:unexpected error");
    }
}

/// C: `testStream(zStream)`
/// Statically enforces patches/cli-0003 and patches/counters-0003.
#[verifier::exec_allows_no_decreases_clause]
pub fn testStream(
    st: &mut CliState,
    zStream: *mut CFile,
    in_is_std: bool,
    Tracked(in_fp): Tracked<FilePerm>,
) -> (r: bool)
    requires
        old(st).wf(),
        zStream@.addr != 0,
        in_fp.ptr == zStream,
        in_is_std == in_fp.is_std,
    ensures
        final(st).wf(),
{
    if c_ferror(zStream, Tracked(&in_fp)) != 0 {
        ioError(st);
    }

    let (obuf, Tracked(obuf_opt)) = try_alloc_buf(5000);
    if obuf.addr() == 0 {
        outOfMemory(st);
    }
    let tracked mut obuf_a = obuf_opt.tracked_unwrap();

    let (unused, Tracked(unused_opt)) = try_alloc_buf(BZ_MAX_UNUSED as usize);
    if unused.addr() == 0 {
        free_buf(obuf, Tracked(obuf_a));
        outOfMemory(st);
    }
    let tracked mut unused_a = unused_opt.tracked_unwrap();

    let (bzerr_p, Tracked(mut bzerr_pt)) = alloc_i32();
    if bzerr_p.addr() == 0 {
        free_buf(unused, Tracked(unused_a));
        free_buf(obuf, Tracked(obuf_a));
        outOfMemory(st);
    }

    let mut firstStream: bool = true;
    let mut nUnused: i32 = 0;

    loop
        invariant
            st.wf(),
            zStream@.addr != 0,
            in_fp.ptr == zStream,
            in_fp.is_std == in_is_std,
            bzerr_p.addr() != 0,
            bzerr_pt.is_some(),
            bzerr_pt.unwrap().ptr() == bzerr_p,
            bzerr_pt.unwrap().is_init(),
            obuf.addr() != 0,
            obuf.addr() + 5000 < usize::MAX,
            obuf_a.wf(),
            obuf_a.base == obuf,
            obuf_a.n == 5000,
            unused.addr() != 0,
            unused_a.wf(),
            unused_a.base == unused,
            unused_a.n == BZ_MAX_UNUSED as nat,
            0 <= nUnused <= BZ_MAX_UNUSED,
            forall|k: int| 0 <= k < nUnused ==> #[trigger] unused_a.init(k),
    {
        let small_i: i32 = if st.smallMode { 1 } else { 0 };
        let (bzf, Tracked(mut bzf_perm)) = BZ2_bzReadOpen(
            bzerr_p,
            zStream,
            st.verbosity,
            small_i,
            unused,
            nUnused,
            Tracked(&mut bzerr_pt),
            Tracked(Some(&in_fp)),
            Tracked(Some(&unused_a)),
        );
        let mut bzerr: i32 = *ptr_ref(bzerr_p, Tracked(bzerr_pt.tracked_borrow()));
        if bzf.addr() == 0 || bzerr != BZ_OK {
            BZ2_bzReadClose(
                bzerr_p,
                bzf,
                Tracked(&mut bzerr_pt),
                Tracked(&mut bzf_perm),
            );
            free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
            free_buf(unused, Tracked(unused_a));
            free_buf(obuf, Tracked(obuf_a));
            return test_err_handler(st, bzerr, firstStream, zStream, in_is_std, Tracked(in_fp));
        }

        while bzerr == BZ_OK
            invariant
                st.wf(),
                zStream@.addr != 0,
                in_fp.ptr == zStream,
                in_fp.is_std == in_is_std,
                bzf.addr() != 0,
                bzf_perm.is_some(),
                bzfile_inv(bzf, bzf_perm.unwrap()),
                bzf_perm.unwrap().meta.value().handle == zStream,
                bzerr_p.addr() != 0,
                bzerr_pt.is_some(),
                bzerr_pt.unwrap().ptr() == bzerr_p,
                bzerr_pt.unwrap().is_init(),
                obuf.addr() != 0,
                obuf.addr() + 5000 < usize::MAX,
                obuf_a.wf(),
                obuf_a.base == obuf,
                obuf_a.n == 5000,
                unused.addr() != 0,
                unused_a.wf(),
                unused_a.base == unused,
                unused_a.n == BZ_MAX_UNUSED as nat,
        {
            let meta_ptr: *mut BzFileMeta = bzf as *mut BzFileMeta;
            let cur_last_err: i32 = ptr_ref(
                meta_ptr,
                Tracked(&bzf_perm.tracked_borrow().meta),
            ).lastErr;
            if cur_last_err != BZ_OK && cur_last_err != BZ_STREAM_END {
                bzerr = cur_last_err;
                break;
            }
            let tracked mut obuf_wrap: Option<Arr<u8>> = Some(obuf_a);
            let _ = BZ2_bzRead(
                bzerr_p,
                bzf,
                obuf,
                5000,
                Tracked(&mut bzerr_pt),
                Tracked(&mut bzf_perm),
                Tracked(Some(&in_fp)),
                Tracked(&mut obuf_wrap),
            );
            proof {
                obuf_a = obuf_wrap.tracked_unwrap();
            }
            bzerr = *ptr_ref(bzerr_p, Tracked(bzerr_pt.tracked_borrow()));
            if bzerr == BZ_DATA_ERROR_MAGIC {
                break;
            }
        }

        if bzerr != BZ_STREAM_END {
            BZ2_bzReadClose(
                bzerr_p,
                bzf,
                Tracked(&mut bzerr_pt),
                Tracked(&mut bzf_perm),
            );
            free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
            free_buf(unused, Tracked(unused_a));
            free_buf(obuf, Tracked(obuf_a));
            return test_err_handler(st, bzerr, firstStream, zStream, in_is_std, Tracked(in_fp));
        }

        let (unused_tmp_p, Tracked(mut unused_tmp_pt)) = alloc_cvoid_ptr();
        let (nunused_p, Tracked(mut nunused_pt)) = alloc_i32();
        if unused_tmp_p.addr() == 0 || nunused_p.addr() == 0 {
            BZ2_bzReadClose(
                bzerr_p,
                bzf,
                Tracked(&mut bzerr_pt),
                Tracked(&mut bzf_perm),
            );
            free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
            free_buf(unused, Tracked(unused_a));
            free_buf(obuf, Tracked(obuf_a));
            outOfMemory(st);
        }

        BZ2_bzReadGetUnused(
            bzerr_p,
            bzf,
            unused_tmp_p,
            nunused_p,
            Tracked(&mut bzerr_pt),
            Tracked(&mut bzf_perm),
            Tracked(&mut unused_tmp_pt),
            Tracked(&mut nunused_pt),
        );
        let gu_err: i32 = *ptr_ref(bzerr_p, Tracked(bzerr_pt.tracked_borrow()));
        if gu_err != BZ_OK {
            BZ2_bzReadClose(
                bzerr_p,
                bzf,
                Tracked(&mut bzerr_pt),
                Tracked(&mut bzf_perm),
            );
            free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
            free_buf(unused, Tracked(unused_a));
            free_buf(obuf, Tracked(obuf_a));
            panic(st, b"test:bzReadGetUnused");
        }

        let meta_ptr: *mut BzFileMeta = bzf as *mut BzFileMeta;
        let strm_ptr: *mut BzStream = bzf.with_addr(bzf.addr() + BZFILE_STRM_OFF) as *mut BzStream;
        let buf_ptr: *mut u8 = bzf.with_addr(bzf.addr() + BZFILE_BUF_OFF);
        let is_writing: u8 = ptr_ref(meta_ptr, Tracked(&bzf_perm.tracked_borrow().meta)).writing;
        if is_writing != 0 {
            BZ2_bzReadClose(
                bzerr_p,
                bzf,
                Tracked(&mut bzerr_pt),
                Tracked(&mut bzf_perm),
            );
            free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
            free_buf(unused, Tracked(unused_a));
            free_buf(obuf, Tracked(obuf_a));
            panic(st, b"test:bzReadGetUnused");
        }

        let buf_n: i32 = ptr_ref(meta_ptr, Tracked(&bzf_perm.tracked_borrow().meta)).bufN;
        let avail_in: u32 = ptr_ref(
            strm_ptr,
            Tracked(bzf_perm.tracked_borrow().strm.tracked_borrow()),
        ).avail_in;
        let next_n_unused: i32 = avail_in as i32;
        let start_idx: usize = (buf_n - next_n_unused) as usize;

        let mut i: i32 = 0;
        while i < next_n_unused
            invariant
                0 <= i <= next_n_unused <= buf_n <= BZ_MAX_UNUSED,
                start_idx == (buf_n - next_n_unused) as usize,
                bzf_perm.is_some(),
                bzfile_inv(bzf, bzf_perm.unwrap()),
                bzf_perm.unwrap().meta.value().writing == 0,
                bzf_perm.unwrap().meta.value().bufN == buf_n,
                buf_ptr == bzfile_buf_ptr(bzf),
                unused_a.wf(),
                unused_a.base == unused,
                unused_a.n == BZ_MAX_UNUSED as nat,
                forall|k: int| 0 <= k < i ==> #[trigger] unused_a.init(k),
            decreases next_n_unused - i,
        {
            let b = rd(
                buf_ptr,
                start_idx + (i as usize),
                Tracked(bzf_perm.tracked_borrow().buf.tracked_borrow()),
            );
            wr(unused, i as usize, b, Tracked(&mut unused_a));
            i += 1;
        }
        nUnused = next_n_unused;

        BZ2_bzReadClose(
            bzerr_p,
            bzf,
            Tracked(&mut bzerr_pt),
            Tracked(&mut bzf_perm),
        );
        let cl_err: i32 = *ptr_ref(bzerr_p, Tracked(bzerr_pt.tracked_borrow()));
        if cl_err != BZ_OK {
            free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
            free_buf(unused, Tracked(unused_a));
            free_buf(obuf, Tracked(obuf_a));
            panic(st, b"test:bzReadGetUnused");
        }

        if nUnused == 0 && myfeof(zStream, Tracked(&in_fp)) {
            break;
        }
        firstStream = false;
    }

    free_i32(bzerr_p, Tracked(bzerr_pt.tracked_unwrap()));
    free_buf(unused, Tracked(unused_a));
    free_buf(obuf, Tracked(obuf_a));

    if c_ferror(zStream, Tracked(&in_fp)) != 0 {
        ioError(st);
    }
    let ret = c_fclose(zStream, Tracked(in_fp));
    if ret == EOF {
        ioError(st);
    }

    if st.verbosity >= 2 {
        c_write_stderr_bytes(b"\n    ");
    }
    true
}

} // verus!
