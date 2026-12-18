// Verified recovery logic translated from build/src/bzip2recover.c:
//   endsInBz2, fopenOutputSafely, format_out_filename, recover_main.
// All functions are verified with `--no-cheating`.
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

use crate::bitstream::*;
use crate::spec::*;
use libc_io::arr::Arr;
use libc_io::{
    c_close, c_exit, c_fdopen_owned, c_fopen, c_open_excl, c_write_stderr_bytes, cstr_valid, CFile,
    FilePerm,
};
use vstd::prelude::*;

verus! {

// ===========================================================================
// Helper: endsInBz2 (bzip2recover.c:264-273)
// ===========================================================================

/// C: `endsInBz2(Char* name)` (bzip2recover.c:264-273).
/// Note: returns false when `len <= 4` (matching C verbatim).
pub fn endsInBz2(name: &[u8; 2000], len: usize) -> (r: bool)
    requires
        len <= BZ_MAX_FILENAME,
    ensures
        r <==> (len > 4
            && name[(len - 4) as int] == b'.'
            && name[(len - 3) as int] == b'b'
            && name[(len - 2) as int] == b'z'
            && name[(len - 1) as int] == b'2'),
{
    if len <= 4 {
        return false;
    }
    name[len - 4] == b'.'
        && name[len - 3] == b'b'
        && name[len - 2] == b'z'
        && name[len - 1] == b'2'
}

// ===========================================================================
// Helper: fopenOutputSafely (bzip2recover.c:283-297)
// ===========================================================================

/// C: `fopenOutputSafely(Char* name)` (bzip2recover.c:283-297).
/// Opens with `O_WRONLY | O_CREAT | O_EXCL` (mode 0600) so it never follows
/// symlinks and never clobbers existing files, then wraps with `fdopen(..., "wb")`.
pub fn fopenOutputSafely(
    name: *const u8,
    Tracked(pa): Tracked<&Arr<u8>>,
) -> (r: (*mut CFile, Tracked<Option<FilePerm>>))
    requires
        cstr_valid(*pa),
        pa.base as *const u8 == name,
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
    let (mode_p, Tracked(mode_opt)) = try_alloc_cstr2(b'w', b'b');
    if mode_p.addr() == 0 {
        let _ = c_close(fh, Tracked(fdp));
        return (core::ptr::null_mut(), Tracked(None));
    }
    let tracked mode_a = mode_opt.tracked_unwrap();
    let (fp, Tracked(file_perm)) =
        c_fdopen_owned(fh, mode_p as *const u8, Tracked(fdp), Tracked(&mode_a));
    free_buf(mode_p, Tracked(mode_a));
    if fp.addr() == 0 {
        (core::ptr::null_mut(), Tracked(None))
    } else {
        (fp, Tracked(Some(file_perm)))
    }
}

// ===========================================================================
// Helper: format_out_filename (bzip2recover.c:469-490)
// ===========================================================================

/// Formats `st.outFileName` as `<dir>/rec%05d<base>[.bz2]` where `block_num = wrBlock + 1`.
/// Statically proves no buffer overflow within `BZ_MAX_FILENAME = 2000`.
pub fn format_out_filename(st: &mut RecoverState, block_num: usize)
    requires
        old(st).wf(),
        old(st).inFileName_len < BZ_MAX_FILENAME_LIMIT,
        1 <= block_num <= BZ_MAX_HANDLED_BLOCKS,
    ensures
        final(st).wf(),
        final(st).progName == old(st).progName,
        final(st).progName_len == old(st).progName_len,
        final(st).inFileName == old(st).inFileName,
        final(st).inFileName_len == old(st).inFileName_len,
        final(st).outFileName_len < BZ_MAX_FILENAME,
        final(st).outFileName[final(st).outFileName_len as int] == 0u8,
{
    let in_len = st.inFileName_len;

    // Find offset after last '/' (or 0 if no '/').
    let mut ofs: usize = 0;
    let mut k: usize = 0;
    while k < in_len
        invariant
            0 <= k <= in_len < BZ_MAX_FILENAME_LIMIT,
            0 <= ofs <= k,
        decreases in_len - k,
    {
        if st.inFileName[k] == BZ_SPLIT_SYM {
            ofs = k + 1;
        }
        k = k + 1;
    }

    let mut out = [0u8; 2000];
    let mut pos: usize = 0;

    // 1. Copy directory prefix `inFileName[0..ofs]`.
    let mut i: usize = 0;
    while i < ofs
        invariant
            0 <= i <= ofs <= in_len < BZ_MAX_FILENAME_LIMIT,
            pos == i,
        decreases ofs - i,
    {
        out[pos] = st.inFileName[i];
        pos = pos + 1;
        i = i + 1;
    }

    // 2. Write "rec" + 5 zero-padded digits of `block_num` (1..=50000).
    let d4: u8 = b'0' + ((block_num / 10000) % 10) as u8;
    let d3: u8 = b'0' + ((block_num / 1000) % 10) as u8;
    let d2: u8 = b'0' + ((block_num / 100) % 10) as u8;
    let d1: u8 = b'0' + ((block_num / 10) % 10) as u8;
    let d0: u8 = b'0' + (block_num % 10) as u8;

    out[pos] = b'r';
    out[pos + 1] = b'e';
    out[pos + 2] = b'c';
    out[pos + 3] = d4;
    out[pos + 4] = d3;
    out[pos + 5] = d2;
    out[pos + 6] = d1;
    out[pos + 7] = d0;
    pos = pos + 8;

    // 3. Copy basename `inFileName[ofs..in_len]`.
    let mut j: usize = ofs;
    while j < in_len
        invariant
            ofs <= j <= in_len < BZ_MAX_FILENAME_LIMIT,
            pos == j + 8,
            pos <= in_len + 8,
        decreases in_len - j,
    {
        out[pos] = st.inFileName[j];
        pos = pos + 1;
        j = j + 1;
    }
    // pos == in_len + 8 < 1988

    // 4. Append ".bz2" if `!endsInBz2(out, pos)`.
    if !endsInBz2(&out, pos) {
        out[pos] = b'.';
        out[pos + 1] = b'b';
        out[pos + 2] = b'z';
        out[pos + 3] = b'2';
        pos = pos + 4;
    }
    // pos <= in_len + 12 < 1992 < BZ_MAX_FILENAME (2000)
    out[pos] = 0u8;

    st.outFileName = out;
    st.outFileName_len = pos;
}

// ===========================================================================
// Helper: allocate zeroed Vec<u64> of length BZ_MAX_HANDLED_BLOCKS
// ===========================================================================

fn alloc_block_table() -> (v: Vec<u64>)
    ensures
        v.len() == BZ_MAX_HANDLED_BLOCKS,
{
    let mut v: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < BZ_MAX_HANDLED_BLOCKS
        invariant
            0 <= i <= BZ_MAX_HANDLED_BLOCKS,
            v.len() == i,
        decreases BZ_MAX_HANDLED_BLOCKS - i,
    {
        v.push(0u64);
        i = i + 1;
    }
    v
}

// ===========================================================================
// Helper: open `st.inFileName` with `"rb"`
// ===========================================================================

fn open_input_rb(st: &RecoverState) -> (r: (*mut CFile, Tracked<Option<FilePerm>>))
    requires
        st.wf(),
    ensures
        r.0@.addr != 0 ==> {
            &&& r.1@.is_some()
            &&& r.1@.unwrap().ptr() == r.0
            &&& !r.1@.unwrap().is_std()
        },
        r.0@.addr == 0 ==> r.1@.is_none(),
{
    let (path_p, Tracked(path_opt)) = try_alloc_cstr(&st.inFileName, st.inFileName_len);
    if path_p.addr() == 0 {
        return (core::ptr::null_mut(), Tracked(None));
    }
    let tracked path_a = path_opt.tracked_unwrap();

    let (mode_p, Tracked(mode_opt)) = try_alloc_cstr2(b'r', b'b');
    if mode_p.addr() == 0 {
        free_buf(path_p, Tracked(path_a));
        return (core::ptr::null_mut(), Tracked(None));
    }
    let tracked mode_a = mode_opt.tracked_unwrap();

    let (fp, Tracked(file_perm)) = c_fopen(
        path_p as *const u8,
        mode_p as *const u8,
        Tracked(&path_a),
        Tracked(&mode_a),
    );
    free_buf(mode_p, Tracked(mode_a));
    free_buf(path_p, Tracked(path_a));

    if fp.addr() == 0 {
        (core::ptr::null_mut(), Tracked(None))
    } else {
        (fp, Tracked(Some(file_perm)))
    }
}

// ===========================================================================
// Helper: copy byte slice into fixed 2000-byte buffer (truncating at max_copy)
// ===========================================================================

fn copy_to_buf(src: &[u8], max_copy: usize) -> (r: ([u8; 2000], usize))
    requires
        max_copy < BZ_MAX_FILENAME,
    ensures
        r.1 <= max_copy,
        r.1 < BZ_MAX_FILENAME,
        r.1 <= src.len(),
        r.0[r.1 as int] == 0u8,
{
    let len = if src.len() <= max_copy {
        src.len()
    } else {
        max_copy
    };
    let mut buf = [0u8; 2000];
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len <= max_copy < BZ_MAX_FILENAME,
            len <= src.len(),
        decreases len - i,
    {
        buf[i] = src[i];
        i = i + 1;
    }
    buf[len] = 0u8;
    (buf, len)
}

// ===========================================================================
// Main recovery driver: recover_main (bzip2recover.c:322-511)
// ===========================================================================

/// Verified translation of `main(Int32 argc, Char** argv)` in `build/src/bzip2recover.c`.
/// `args` contains argv[0], argv[1], ... as raw byte slices (without trailing NUL).
pub fn recover_main(args: &Vec<Vec<u8>>) -> (exit_code: i32) {
    let mut st = RecoverState::new();

    if args.len() >= 1 {
        let (pbuf, plen) = copy_to_buf(args[0].as_slice(), BZ_MAX_FILENAME - 1);
        st.progName = pbuf;
        st.progName_len = plen;
    }

    c_write_stderr_bytes(
        b"bzip2recover 1.0.8: extracts blocks from damaged .bz2 files.\n",
    );

    if args.len() != 2 {
        write_stderr_buf(&st.progName, st.progName_len);
        c_write_stderr_bytes(b": usage is `");
        write_stderr_buf(&st.progName, st.progName_len);
        c_write_stderr_bytes(b" damaged_file_name'.\n");
        c_write_stderr_bytes(b"\trestrictions on size of recovered file: None\n");
        c_exit(1);
    }

    let arg1 = args[1].as_slice();
    if arg1.len() >= BZ_MAX_FILENAME_LIMIT {
        write_stderr_buf(&st.progName, st.progName_len);
        c_write_stderr_bytes(b": supplied filename is suspiciously (>= ");
        let show_len: u64 = arg1.len() as u64;
        write_stderr_u64(show_len);
        c_write_stderr_bytes(b" chars) long.  Bye!\n");
        c_exit(1);
    }

    let (inbuf, inlen) = copy_to_buf(arg1, BZ_MAX_FILENAME_LIMIT - 1);
    st.inFileName = inbuf;
    st.inFileName_len = inlen;

    // -----------------------------------------------------------------------
    // Pass 1: search for 48-bit block headers and endmarks
    // -----------------------------------------------------------------------
    let (inFile1, Tracked(inPerm1_opt)) = open_input_rb(&st);
    if inFile1.addr() == 0 {
        write_stderr_buf(&st.progName, st.progName_len);
        c_write_stderr_bytes(b": can't read `");
        write_stderr_buf(&st.inFileName, st.inFileName_len);
        c_write_stderr_bytes(b"'\n");
        c_exit(1);
    }
    let tracked inPerm1 = inPerm1_opt.tracked_unwrap();
    let (bsIn1, Tracked(mut bsIn1_perm)) = bsOpenReadStream(&st, inFile1, Tracked(inPerm1));

    write_stderr_buf(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": searching for block boundaries ...\n");

    let mut bStart: Vec<u64> = alloc_block_table();
    let mut bEnd: Vec<u64> = alloc_block_table();
    let mut rbStart: Vec<u64> = alloc_block_table();
    let mut rbEnd: Vec<u64> = alloc_block_table();

    let mut bitsRead: u64 = 0;
    let mut buffHi: u32 = 0;
    let mut buffLo: u32 = 0;
    let mut currBlock: usize = 0;
    bStart.set(0, 0u64);

    let mut rbCtr: usize = 0;

    loop
        invariant
            st.wf(),
            st.inFileName_len < BZ_MAX_FILENAME_LIMIT,
            bsIn1_perm.wf(bsIn1),
            bsIn1_perm.is_read(),
            bStart.len() == BZ_MAX_HANDLED_BLOCKS,
            bEnd.len() == BZ_MAX_HANDLED_BLOCKS,
            rbStart.len() == BZ_MAX_HANDLED_BLOCKS,
            rbEnd.len() == BZ_MAX_HANDLED_BLOCKS,
            currBlock < BZ_MAX_HANDLED_BLOCKS,
            currBlock == 0 ==> rbCtr == 0,
            currBlock > 0 ==> rbCtr < currBlock,
            forall|k: int|
                0 <= k < rbCtr ==> {
                    &&& rbStart[k] <= rbEnd[k]
                    &&& rbEnd[k] - rbStart[k] >= 130
                    &&& rbEnd[k] <= u64::MAX - 49
                },
        decreases u64::MAX - bitsRead,
    {
        let b = bsGetBit(&st, bsIn1, Tracked(&mut bsIn1_perm));
        if bitsRead == u64::MAX {
            readError(&st);
        }
        bitsRead = bitsRead + 1;

        if b == 2 {
            let cur_start = bStart[currBlock];
            if bitsRead >= cur_start && (bitsRead - cur_start) >= 40 {
                let cur_end = bitsRead - 1;
                bEnd.set(currBlock, cur_end);
                if currBlock > 0 {
                    c_write_stderr_bytes(b"   block ");
                    write_stderr_u64(currBlock as u64);
                    c_write_stderr_bytes(b" runs from ");
                    write_stderr_u64(cur_start);
                    c_write_stderr_bytes(b" to ");
                    write_stderr_u64(cur_end);
                    c_write_stderr_bytes(b" (incomplete)\n");
                }
            }
            break;
        }

        buffHi = (buffHi << 1u32) | (buffLo >> 31u32);
        buffLo = (buffLo << 1u32) | ((b as u32) & 1u32);

        if ((buffHi & 0x0000ffffu32) == BLOCK_HEADER_HI && buffLo == BLOCK_HEADER_LO)
            || ((buffHi & 0x0000ffffu32) == BLOCK_ENDMARK_HI && buffLo == BLOCK_ENDMARK_LO)
        {
            let cur_end: u64 = if bitsRead > 49 {
                bitsRead - 49
            } else {
                0
            };
            bEnd.set(currBlock, cur_end);
            let cur_start = bStart[currBlock];
            if currBlock > 0 && cur_end >= cur_start && (cur_end - cur_start) >= 130 {
                c_write_stderr_bytes(b"   block ");
                write_stderr_u64((rbCtr + 1) as u64);
                c_write_stderr_bytes(b" runs from ");
                write_stderr_u64(cur_start);
                c_write_stderr_bytes(b" to ");
                write_stderr_u64(cur_end);
                c_write_stderr_bytes(b"\n");

                rbStart.set(rbCtr, cur_start);
                rbEnd.set(rbCtr, cur_end);
                rbCtr = rbCtr + 1;
            }
            if currBlock >= BZ_MAX_HANDLED_BLOCKS - 1 {
                tooManyBlocks(&st, BZ_MAX_HANDLED_BLOCKS as i32);
            }
            currBlock = currBlock + 1;
            bStart.set(currBlock, bitsRead);
        }
    }

    bsClose(&mut st, bsIn1, Tracked(bsIn1_perm));

    if rbCtr < 1 {
        write_stderr_buf(&st.progName, st.progName_len);
        c_write_stderr_bytes(b": sorry, I couldn't find any block boundaries.\n");
        c_exit(1);
    }

    // -----------------------------------------------------------------------
    // Pass 2: split identified blocks into individual recNNNNN...bz2 files
    // -----------------------------------------------------------------------
    write_stderr_buf(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": splitting into blocks\n");

    let (inFile2, Tracked(inPerm2_opt)) = open_input_rb(&st);
    if inFile2.addr() == 0 {
        write_stderr_buf(&st.progName, st.progName_len);
        c_write_stderr_bytes(b": can't open `");
        write_stderr_buf(&st.inFileName, st.inFileName_len);
        c_write_stderr_bytes(b"'\n");
        c_exit(1);
    }
    let tracked inPerm2 = inPerm2_opt.tracked_unwrap();
    let (bsIn2, Tracked(mut bsIn2_perm)) = bsOpenReadStream(&st, inFile2, Tracked(inPerm2));

    let mut blockCRC: u32 = 0;
    let mut bsWr: *mut BitStream = core::ptr::null_mut();
    let tracked mut bsWr_perm: Option<BitStreamPerm> = None;

    bitsRead = 0;
    buffHi = 0;
    buffLo = 0;
    let mut wrBlock: usize = 0;

    loop
        invariant
            st.wf(),
            st.inFileName_len < BZ_MAX_FILENAME_LIMIT,
            bsIn2_perm.wf(bsIn2),
            bsIn2_perm.is_read(),
            bsWr@.addr != 0 <==> bsWr_perm.is_some(),
            bsWr@.addr != 0 ==> {
                &&& bsWr_perm.unwrap().wf(bsWr)
                &&& bsWr_perm.unwrap().is_write()
            },
            rbStart.len() == BZ_MAX_HANDLED_BLOCKS,
            rbEnd.len() == BZ_MAX_HANDLED_BLOCKS,
            1 <= rbCtr < BZ_MAX_HANDLED_BLOCKS,
            wrBlock < rbCtr,
            forall|k: int|
                0 <= k < rbCtr ==> {
                    &&& rbStart[k] <= rbEnd[k]
                    &&& rbEnd[k] - rbStart[k] >= 130
                    &&& rbEnd[k] <= u64::MAX - 49
                },
        decreases u64::MAX - bitsRead,
    {
        let b = bsGetBit(&st, bsIn2, Tracked(&mut bsIn2_perm));
        if b == 2 {
            if bsWr.addr() != 0 {
                let tracked wp = bsWr_perm.tracked_take();
                bsClose(&mut st, bsWr, Tracked(wp));
                bsWr = core::ptr::null_mut();
            }
            break;
        }

        buffHi = (buffHi << 1u32) | (buffLo >> 31u32);
        buffLo = (buffLo << 1u32) | ((b as u32) & 1u32);

        let cur_rb_start = rbStart[wrBlock];
        let cur_rb_end = rbEnd[wrBlock];

        if bitsRead == 47u64 + cur_rb_start {
            blockCRC = (buffHi << 16u32) | (buffLo >> 16u32);
        }

        if bsWr.addr() != 0 && bitsRead >= cur_rb_start && bitsRead <= cur_rb_end {
            let tracked mut wp = bsWr_perm.tracked_take();
            bsPutBit(&mut st, bsWr, b, Tracked(&mut wp));
            proof {
                bsWr_perm = Some(wp);
            }
        }

        if bitsRead == u64::MAX {
            readError(&st);
        }
        bitsRead = bitsRead + 1;

        if bitsRead == cur_rb_end + 1u64 {
            if bsWr.addr() != 0 {
                let tracked mut wp = bsWr_perm.tracked_take();
                bsPutUChar(&mut st, bsWr, 0x17u8, Tracked(&mut wp));
                bsPutUChar(&mut st, bsWr, 0x72u8, Tracked(&mut wp));
                bsPutUChar(&mut st, bsWr, 0x45u8, Tracked(&mut wp));
                bsPutUChar(&mut st, bsWr, 0x38u8, Tracked(&mut wp));
                bsPutUChar(&mut st, bsWr, 0x50u8, Tracked(&mut wp));
                bsPutUChar(&mut st, bsWr, 0x90u8, Tracked(&mut wp));
                bsPutUInt32(&mut st, bsWr, blockCRC, Tracked(&mut wp));
                bsClose(&mut st, bsWr, Tracked(wp));
                bsWr = core::ptr::null_mut();
            }
            if wrBlock + 1 >= rbCtr {
                break;
            }
            wrBlock = wrBlock + 1;
        } else if bitsRead == cur_rb_start {
            if bsWr.addr() != 0 {
                let tracked wp = bsWr_perm.tracked_take();
                bsClose(&mut st, bsWr, Tracked(wp));
                bsWr = core::ptr::null_mut();
            }

            format_out_filename(&mut st, wrBlock + 1);

            c_write_stderr_bytes(b"   writing block ");
            write_stderr_u64((wrBlock + 1) as u64);
            c_write_stderr_bytes(b" to `");
            write_stderr_buf(&st.outFileName, st.outFileName_len);
            c_write_stderr_bytes(b"' ...\n");

            let (out_path_p, Tracked(out_path_opt)) =
                try_alloc_cstr(&st.outFileName, st.outFileName_len);
            if out_path_p.addr() == 0 {
                mallocFail(&st, (st.outFileName_len + 1) as i32);
            }
            let tracked out_path_a = out_path_opt.tracked_unwrap();
            let (outFile, Tracked(outPerm_opt)) =
                fopenOutputSafely(out_path_p as *const u8, Tracked(&out_path_a));
            free_buf(out_path_p, Tracked(out_path_a));

            if outFile.addr() == 0 {
                write_stderr_buf(&st.progName, st.progName_len);
                c_write_stderr_bytes(b": can't write `");
                write_stderr_buf(&st.outFileName, st.outFileName_len);
                c_write_stderr_bytes(b"'\n");
                c_exit(1);
            }
            let tracked outPerm = outPerm_opt.tracked_unwrap();
            let (new_bsWr, Tracked(mut wp)) = bsOpenWriteStream(&st, outFile, Tracked(outPerm));

            bsPutUChar(&mut st, new_bsWr, BZ_HDR_B, Tracked(&mut wp));
            bsPutUChar(&mut st, new_bsWr, BZ_HDR_Z, Tracked(&mut wp));
            bsPutUChar(&mut st, new_bsWr, BZ_HDR_h, Tracked(&mut wp));
            bsPutUChar(&mut st, new_bsWr, BZ_HDR_0 + 9u8, Tracked(&mut wp));
            bsPutUChar(&mut st, new_bsWr, 0x31u8, Tracked(&mut wp));
            bsPutUChar(&mut st, new_bsWr, 0x41u8, Tracked(&mut wp));
            bsPutUChar(&mut st, new_bsWr, 0x59u8, Tracked(&mut wp));
            bsPutUChar(&mut st, new_bsWr, 0x26u8, Tracked(&mut wp));
            bsPutUChar(&mut st, new_bsWr, 0x53u8, Tracked(&mut wp));
            bsPutUChar(&mut st, new_bsWr, 0x59u8, Tracked(&mut wp));

            bsWr = new_bsWr;
            proof {
                bsWr_perm = Some(wp);
            }
        }
    }

    bsClose(&mut st, bsIn2, Tracked(bsIn2_perm));

    write_stderr_buf(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": finished\n");
    0
}

} // verus!
