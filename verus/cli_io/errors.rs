// Error, status, and diagnostic helpers from build/src/bzip2.c.
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

use crate::state::*;
use core::mem::MaybeUninit;
use libc_io::{
    c_errno, c_exit, c_remove, c_stat, c_write_stderr_bytes, CStatBuf,
};
use verus_bzlib_file::file_api::BZ2_bzlibVersion;
use vstd::prelude::*;
use vstd::slice::slice_subrange;

verus! {

pub fn setExit(st: &mut CliState, v: i32)
    requires
        old(st).wf(),
    ensures
        final(st).wf(),
        final(st).exitValue == if v > old(st).exitValue { v } else { old(st).exitValue },
        final(st).srcMode == old(st).srcMode,
        final(st).opMode == old(st).opMode,
        final(st).has_file_meta == old(st).has_file_meta,
        final(st).fileMetaInfo == old(st).fileMetaInfo,
{
    if v > st.exitValue {
        st.exitValue = v;
    }
}

pub fn cadvise(st: &CliState)
    requires
        st.wf(),
{
    if st.noisy {
        c_write_stderr_bytes(
            b"\nIt is possible that the compressed file(s) have become corrupted.\n\
              You can use the -tvv option to test integrity of such files.\n\n\
              You can use the `bzip2recover' program to attempt to recover\n\
              data from undamaged sections of corrupted files.\n\n",
        );
    }
}

pub fn showFileNames(st: &CliState)
    requires
        st.wf(),
{
    if st.noisy {
        c_write_stderr_bytes(b"\tInput file = ");
        write_stderr_slice(&st.inName, st.inName_len);
        c_write_stderr_bytes(b", output file = ");
        write_stderr_slice(&st.outName, st.outName_len);
        c_write_stderr_bytes(b"\n");
    }
}

pub fn cleanUpAndFail(st: &mut CliState, ec: i32) -> !
    requires
        old(st).wf(),
{
    if st.srcMode == SM_F2F && st.opMode != OM_TEST && st.deleteOutputOnInterrupt {
        let (in_p, Tracked(in_opt)) = try_alloc_cstr(&st.inName, st.inName_len);
        let mut stat_buf: MaybeUninit<CStatBuf> = MaybeUninit::uninit();
        let ret_val = if in_p.addr() != 0 {
            let tracked in_a = in_opt.tracked_unwrap();
            let r = c_stat(in_p as *const u8, &mut stat_buf, Tracked(&in_a));
            free_buf(in_p, Tracked(in_a));
            r
        } else {
            -1
        };

        if ret_val == 0 {
            if st.noisy {
                write_stderr_slice(&st.progName, st.progName_len);
                c_write_stderr_bytes(b": Deleting output file ");
                write_stderr_slice(&st.outName, st.outName_len);
                c_write_stderr_bytes(b", if it exists.\n");
            }
            let (out_p, Tracked(out_opt)) = try_alloc_cstr(&st.outName, st.outName_len);
            let rm_ret = if out_p.addr() != 0 {
                let tracked out_a = out_opt.tracked_unwrap();
                let r = c_remove(out_p as *const u8, Tracked(&out_a));
                free_buf(out_p, Tracked(out_a));
                r
            } else {
                -1
            };
            if rm_ret != 0 {
                write_stderr_slice(&st.progName, st.progName_len);
                c_write_stderr_bytes(
                    b": WARNING: deletion of output file (apparently) failed.\n",
                );
            }
        } else {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": WARNING: deletion of output file suppressed\n");
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b":    since input file no longer exists.  Output file\n");
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b":    `");
            write_stderr_slice(&st.outName, st.outName_len);
            c_write_stderr_bytes(b"' may be incomplete.\n");
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(
                b":    I suggest doing an integrity test (bzip2 -tv) of it.\n",
            );
        }
    }

    if st.noisy && st.numFileNames > 0 && st.numFilesProcessed < st.numFileNames {
        write_stderr_slice(&st.progName, st.progName_len);
        c_write_stderr_bytes(b": WARNING: some files have not been processed:\n");
        write_stderr_slice(&st.progName, st.progName_len);
        c_write_stderr_bytes(b":    ");
        write_stderr_i32(st.numFileNames);
        c_write_stderr_bytes(b" specified on command line, ");
        let rem = (st.numFileNames as i64) - (st.numFilesProcessed as i64);
        if rem >= 0 {
            write_stderr_u64(rem as u64);
        } else {
            write_stderr_i32(0);
        }
        c_write_stderr_bytes(b" not processed yet.\n\n");
    }
    setExit(st, ec);
    c_exit(st.exitValue);
}

pub fn panic(st: &mut CliState, s: &[u8]) -> !
    requires
        old(st).wf(),
{
    c_write_stderr_bytes(b"\n");
    write_stderr_slice(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": PANIC -- internal consistency error:\n\t");
    c_write_stderr_bytes(s);
    c_write_stderr_bytes(
        b"\n\tThis is a BUG.  Please report it to:\n\tbzip2-devel@sourceware.org\n",
    );
    showFileNames(st);
    cleanUpAndFail(st, 3);
}

pub fn crcError(st: &mut CliState) -> !
    requires
        old(st).wf(),
{
    c_write_stderr_bytes(b"\n");
    write_stderr_slice(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": Data integrity error when decompressing.\n");
    showFileNames(st);
    cadvise(st);
    cleanUpAndFail(st, 2);
}

pub fn compressedStreamEOF(st: &mut CliState) -> !
    requires
        old(st).wf(),
{
    if st.noisy {
        c_write_stderr_bytes(b"\n");
        write_stderr_slice(&st.progName, st.progName_len);
        c_write_stderr_bytes(
            b": Compressed file ends unexpectedly;\n\t\
              perhaps it is corrupted?  *Possible* reason follows.\n",
        );
        write_stderr_slice(&st.progName, st.progName_len);
        c_write_stderr_bytes(b": errno=");
        write_stderr_i32(c_errno());
        c_write_stderr_bytes(b"\n");
        showFileNames(st);
        cadvise(st);
    }
    cleanUpAndFail(st, 2);
}

pub fn ioError(st: &mut CliState) -> !
    requires
        old(st).wf(),
{
    c_write_stderr_bytes(b"\n");
    write_stderr_slice(&st.progName, st.progName_len);
    c_write_stderr_bytes(
        b": I/O or other error, bailing out.  Possible reason follows.\n",
    );
    write_stderr_slice(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": errno=");
    write_stderr_i32(c_errno());
    c_write_stderr_bytes(b"\n");
    showFileNames(st);
    cleanUpAndFail(st, 1);
}

pub fn outOfMemory(st: &mut CliState) -> !
    requires
        old(st).wf(),
{
    c_write_stderr_bytes(b"\n");
    write_stderr_slice(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": couldn't allocate enough memory\n");
    showFileNames(st);
    cleanUpAndFail(st, 1);
}

pub fn configError(st: &mut CliState) -> !
    requires
        old(st).wf(),
{
    c_write_stderr_bytes(
        b"bzip2: I'm not configured correctly for this platform!\n\
          \tI require Int32, Int16 and Char to have sizes\n\
          \tof 4, 2 and 1 bytes to run properly, and they don't.\n\
          \tProbably you can fix this by defining them correctly,\n\
          \tand recompiling.  Bye!\n",
    );
    setExit(st, 3);
    c_exit(st.exitValue);
}

pub fn redundant(st: &CliState, flag: &[u8])
    requires
        st.wf(),
{
    write_stderr_slice(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": ");
    c_write_stderr_bytes(flag);
    c_write_stderr_bytes(b" is redundant in versions 0.9.5 and above\n");
}

pub fn license() {
    let ver = BZ2_bzlibVersion();
    c_write_stderr_bytes(b"bzip2, a block-sorting file compressor.  Version ");
    c_write_stderr_bytes(slice_subrange(ver.as_slice(), 0, 18));
    c_write_stderr_bytes(
        b".\n   \n\
           Copyright (C) 1996-2019 by Julian Seward.\n   \n\
           This program is free software; you can redistribute it and/or modify\n\
           it under the terms set out in the LICENSE file, which is included\n\
           in the bzip2 source distribution.\n   \n\
           This program is distributed in the hope that it will be useful,\n\
           but WITHOUT ANY WARRANTY; without even the implied warranty of\n\
           MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the\n\
           LICENSE file for more details.\n   \n",
    );
}

pub fn usage(fullProgName: &[u8]) {
    let ver = BZ2_bzlibVersion();
    c_write_stderr_bytes(b"bzip2, a block-sorting file compressor.  Version ");
    c_write_stderr_bytes(slice_subrange(ver.as_slice(), 0, 18));
    c_write_stderr_bytes(b".\n\n   usage: ");
    c_write_stderr_bytes(fullProgName);
    c_write_stderr_bytes(
        b" [flags and input files in any order]\n\n\
           -h --help           print this message\n\
           -d --decompress     force decompression\n\
           -z --compress       force compression\n\
           -k --keep           keep (don't delete) input files\n\
           -f --force          overwrite existing output files\n\
           -t --test           test compressed file integrity\n\
           -c --stdout         output to standard out\n\
           -q --quiet          suppress noncritical error messages\n\
           -v --verbose        be verbose (a 2nd -v gives more)\n\
           -L --license        display software version & license\n\
           -V --version        display software version & license\n\
           -s --small          use less memory (at most 2500k)\n\
           -1 .. -9            set block size to 100k .. 900k\n\
           --fast              alias for -1\n\
           --best              alias for -9\n\n\
           If invoked as `bzip2', default action is to compress.\n\
                      as `bunzip2',  default action is to decompress.\n\
                      as `bzcat', default action is to decompress to stdout.\n\n\
           If no file names are given, bzip2 compresses or decompresses\n\
           from standard input to standard output.  You can combine\n\
           short flags, so `-v -4' means the same as -v4 or -4v, &c.\n\n",
    );
}

pub fn pad(st: &CliState, name_len: usize)
    requires
        st.wf(),
{
    if st.longestFileName <= 0 {
        return;
    }
    let longest = st.longestFileName as usize;
    if name_len >= longest {
        return;
    }
    let mut i: usize = 0;
    let diff = longest - name_len;
    while i < diff
        invariant
            0 <= i <= diff,
        decreases diff - i,
    {
        c_write_stderr_bytes(b" ");
        i += 1;
    }
}

/// Copy `from` into a `FILE_NAME_LEN` buffer (exiting if longer than `FILE_NAME_LEN - 10`).
pub fn copyFileName(
    st: &mut CliState,
    to: &mut [u8; 1034],
    to_len: &mut usize,
    from: &[u8],
)
    requires
        old(st).wf(),
    ensures
        *final(st) == *old(st),
        *final(to_len) <= MAX_FILE_NAME_COPY,
        *final(to_len) < FILE_NAME_LEN,
        final(to)[*final(to_len) as int] == 0u8,
{
    if from.len() > MAX_FILE_NAME_COPY {
        c_write_stderr_bytes(b"bzip2: file name\n`");
        c_write_stderr_bytes(from);
        c_write_stderr_bytes(b"'\nis suspiciously (more than ");
        write_stderr_u64(MAX_FILE_NAME_COPY as u64);
        c_write_stderr_bytes(
            b" chars) long.\nTry using a reasonable file name instead.  Sorry! :-)\n",
        );
        setExit(st, 1);
        c_exit(st.exitValue);
    }
    let len = from.len();
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len <= MAX_FILE_NAME_COPY,
            len == from.len(),
        decreases len - i,
    {
        to[i] = from[i];
        i += 1;
    }
    to[len] = 0u8;
    *to_len = len;
}

} // verus!
