// File existence, safe output creation, stat/lstat, and metadata helpers
// translated from build/src/bzip2.c.
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

use crate::errors::ioError;
use crate::state::*;
use core::mem::MaybeUninit;
use libc_io::arr::Arr;
use libc_io::{
    c_fchmod, c_fchown, c_fclose, c_fdopen_owned, c_fopen, c_lstat, c_open_excl, c_stat, c_utime,
    cstr_valid, stat_atime, stat_gid, stat_mode, stat_mtime, stat_nlink, stat_uid, CFile,
    CStatBuf, FilePerm,
};
use vstd::prelude::*;
use vstd::std_specs::maybe_uninit::MaybeUninitAdditionalSpecFns;

verus! {

/// C: `fileExists(name)`
pub fn fileExists(name: *const u8, Tracked(pa): Tracked<&Arr<u8>>) -> (r: bool)
    requires
        cstr_valid(*pa),
        pa.base as *const u8 == name,
{
    let (mode_p, Tracked(mode_opt)) = try_alloc_cstr2(b'r', b'b');
    if mode_p.addr() == 0 {
        return false;
    }
    let tracked mode_a = mode_opt.tracked_unwrap();
    let (tmp, Tracked(fp)) = c_fopen(name, mode_p as *const u8, Tracked(pa), Tracked(&mode_a));
    free_buf(mode_p, Tracked(mode_a));
    if tmp.addr() != 0 {
        let _ = c_fclose(tmp, Tracked(fp));
        true
    } else {
        false
    }
}

/// C: `fopen_output_safely(name, mode)`
/// Uses `O_WRONLY | O_CREAT | O_EXCL` with mode `0600`, then `fdopen`.
pub fn fopen_output_safely(
    name: *const u8,
    mode: *const u8,
    Tracked(pa): Tracked<&Arr<u8>>,
    Tracked(ma): Tracked<&Arr<u8>>,
) -> (r: (*mut CFile, Tracked<Option<FilePerm>>))
    requires
        cstr_valid(*pa),
        pa.base as *const u8 == name,
        cstr_valid(*ma),
        ma.base as *const u8 == mode,
    ensures
        r.0@.addr != 0 ==> {
            &&& r.1@.is_some()
            &&& r.1@.unwrap().ptr() == r.0
            &&& !r.1@.unwrap().is_std()
        },
        r.0@.addr == 0 ==> r.1@.is_none(),
{
    let (fh, Tracked(fdp)) =
        c_open_excl(name, O_WRONLY_CREAT_EXCL, S_IRUSR_IWUSR, Tracked(pa));
    if fh < 0 {
        return (core::ptr::null_mut(), Tracked(None));
    }
    let (fp, Tracked(file_perm)) = c_fdopen_owned(fh, mode, Tracked(fdp), Tracked(ma));
    if fp.addr() == 0 {
        (core::ptr::null_mut(), Tracked(None))
    } else {
        (fp, Tracked(Some(file_perm)))
    }
}

/// C: `notAStandardFile(name)`
/// Statically proves patches/cli-0002: `stat_mode` is only read when `c_lstat == 0`.
pub fn notAStandardFile(name: *const u8, Tracked(pa): Tracked<&Arr<u8>>) -> (r: bool)
    requires
        cstr_valid(*pa),
        pa.base as *const u8 == name,
{
    let mut stat_buf: MaybeUninit<CStatBuf> = MaybeUninit::uninit();
    let i = c_lstat(name, &mut stat_buf, Tracked(pa));
    if i != 0 {
        return true;
    }
    let sb = unsafe { stat_buf.assume_init() };
    let mode = stat_mode(&sb);
    if (mode & S_IFMT) == S_IFREG {
        false
    } else {
        true
    }
}

/// C: `countHardLinks(name)`
/// Statically proves `stat_nlink` is only read when `c_lstat == 0`, with no
/// integer underflow/overflow.
pub fn countHardLinks(name: *const u8, Tracked(pa): Tracked<&Arr<u8>>) -> (r: i32)
    requires
        cstr_valid(*pa),
        pa.base as *const u8 == name,
    ensures
        r >= 0,
{
    let mut stat_buf: MaybeUninit<CStatBuf> = MaybeUninit::uninit();
    let i = c_lstat(name, &mut stat_buf, Tracked(pa));
    if i != 0 {
        return 0;
    }
    let sb = unsafe { stat_buf.assume_init() };
    let nlink = stat_nlink(&sb);
    if nlink <= 1 {
        0
    } else if nlink - 1 > i32::MAX as u64 {
        i32::MAX
    } else {
        (nlink - 1) as i32
    }
}

/// C: `saveInputFileMetaInfo(srcName)`
/// Uses `stat` (not `lstat`), calling `ioError` on failure.
pub fn saveInputFileMetaInfo(
    st: &mut CliState,
    src_name: *const u8,
    Tracked(pa): Tracked<&Arr<u8>>,
)
    requires
        old(st).wf(),
        cstr_valid(*pa),
        pa.base as *const u8 == src_name,
    ensures
        final(st).wf(),
        final(st).has_file_meta,
        final(st).srcMode == old(st).srcMode,
        final(st).opMode == old(st).opMode,
{
    let mut tmp_buf: MaybeUninit<CStatBuf> = MaybeUninit::uninit();
    let ret_val = c_stat(src_name, &mut tmp_buf, Tracked(pa));
    if ret_val != 0 {
        ioError(st);
    }
    st.fileMetaInfo = tmp_buf;
    st.has_file_meta = true;
}

/// C: `applySavedTimeInfoToOutputFile(dstName)`
pub fn applySavedTimeInfoToOutputFile(
    st: &mut CliState,
    dst_name: *const u8,
    Tracked(pa): Tracked<&Arr<u8>>,
)
    requires
        old(st).wf(),
        old(st).has_file_meta,
        cstr_valid(*pa),
        pa.base as *const u8 == dst_name,
    ensures
        final(st).wf(),
{
    let sb = unsafe { st.fileMetaInfo.assume_init() };
    let atime = stat_atime(&sb);
    let mtime = stat_mtime(&sb);
    let ret_val = c_utime(dst_name, atime, mtime, Tracked(pa));
    if ret_val != 0 {
        ioError(st);
    }
}

/// C: `applySavedFileAttrToOutputFile(fd)`
pub fn applySavedFileAttrToOutputFile(st: &mut CliState, fd: i32)
    requires
        old(st).wf(),
        old(st).has_file_meta,
    ensures
        final(st).wf(),
{
    let sb = unsafe { st.fileMetaInfo.assume_init() };
    let mode = stat_mode(&sb);
    let uid = stat_uid(&sb);
    let gid = stat_gid(&sb);
    let ret_val = c_fchmod(fd, mode);
    if ret_val != 0 {
        ioError(st);
    }
    let _ = c_fchown(fd, uid, gid);
}

} // verus!
