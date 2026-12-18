// Verified error handlers and BitStream I/O translated from build/src/bzip2recover.c:
//   readError, writeError, mallocFail, tooManyBlocks,
//   bsOpenReadStream, bsOpenWriteStream, bsPutBit, bsGetBit, bsClose,
//   bsPutUChar, bsPutUInt32.
// All functions are verified with `--no-cheating`.
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

use crate::spec::*;
use libc_io::{
    c_exit, c_fclose, c_ferror, c_fflush, c_fgetc, c_fputc, c_write_stderr_bytes, CFile, FilePerm,
};
use libc_spec::{c_free, c_malloc};
use vstd::prelude::*;
use vstd::raw_ptr::{ptr_mut_write, ptr_ref, PointsTo};

verus! {

broadcast use vstd::raw_ptr::group_raw_ptr_axioms;

// ===========================================================================
// Bit-vector helper lemmas
// ===========================================================================

proof fn lemma_bit_mask_01(x: i32)
    ensures
        0 <= (x & 1i32) <= 1,
{
    assert(0 <= (x & 1i32) && (x & 1i32) <= 1) by (bit_vector);
}

proof fn lemma_shift_or_bound(buf: i32, bit: i32, bound: i32)
    requires
        0 <= buf < bound,
        bound <= 128,
        0 <= bit <= 1,
    ensures
        0 <= ((buf << 1i32) | bit) < bound * 2,
{
    assert(0 <= ((buf << 1i32) | bit) && ((buf << 1i32) | bit) < bound * 2) by (bit_vector)
        requires
            0 <= buf && buf < bound,
            bound <= 128,
            0 <= bit && bit <= 1,
    ;
}

proof fn lemma_shift_left1_bound(buf: i32, bound: i32)
    requires
        0 <= buf < bound,
        bound <= 128,
    ensures
        0 <= (buf << 1i32) < bound * 2,
{
    assert(0 <= (buf << 1i32) && (buf << 1i32) < bound * 2) by (bit_vector)
        requires
            0 <= buf && buf < bound,
            bound <= 128,
    ;
}

proof fn lemma_buf_upper_bound_step(k: int)
    requires
        0 <= k <= 7,
    ensures
        buf_upper_bound(k) <= 128,
        buf_upper_bound(k) * 2 == buf_upper_bound(k + 1),
{
}

// ===========================================================================
// Error handlers (bzip2recover.c:86-138)
// ===========================================================================

/// C: `readError(void)` (bzip2recover.c:86-95)
pub fn readError(st: &RecoverState) -> !
    requires
        st.wf(),
{
    write_stderr_buf(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": I/O error reading `");
    write_stderr_buf(&st.inFileName, st.inFileName_len);
    c_write_stderr_bytes(b"', possible reason follows.\n");
    write_stderr_buf(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": warning: output file(s) may be incomplete.\n");
    c_exit(1);
}

/// C: `writeError(void)` (bzip2recover.c:99-108)
pub fn writeError(st: &RecoverState) -> !
    requires
        st.wf(),
{
    write_stderr_buf(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": I/O error reading `");
    write_stderr_buf(&st.inFileName, st.inFileName_len);
    c_write_stderr_bytes(b"', possible reason follows.\n");
    write_stderr_buf(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": warning: output file(s) may be incomplete.\n");
    c_exit(1);
}

/// C: `mallocFail(Int32 n)` (bzip2recover.c:112-120)
pub fn mallocFail(st: &RecoverState, n: i32) -> !
    requires
        st.wf(),
{
    write_stderr_buf(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": malloc failed on request for ");
    write_stderr_i32(n);
    c_write_stderr_bytes(b" bytes.\n");
    write_stderr_buf(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": warning: output file(s) may be incomplete.\n");
    c_exit(1);
}

/// C: `tooManyBlocks(Int32 max_handled_blocks)` (bzip2recover.c:124-138)
pub fn tooManyBlocks(st: &RecoverState, max_handled_blocks: i32) -> !
    requires
        st.wf(),
{
    write_stderr_buf(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": `");
    write_stderr_buf(&st.inFileName, st.inFileName_len);
    c_write_stderr_bytes(b"' appears to contain more than ");
    write_stderr_i32(max_handled_blocks);
    c_write_stderr_bytes(b" blocks\n");
    write_stderr_buf(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": and cannot be handled.  To fix, increase\n");
    write_stderr_buf(&st.progName, st.progName_len);
    c_write_stderr_bytes(b": BZ_MAX_HANDLED_BLOCKS in bzip2recover.c, and recompile.\n");
    c_exit(1);
}

// ===========================================================================
// BitStream I/O (bzip2recover.c:154-260)
// ===========================================================================

/// C: `bsOpenReadStream(FILE* stream)` (bzip2recover.c:154-163)
pub fn bsOpenReadStream(
    st: &RecoverState,
    stream: *mut CFile,
    Tracked(file_perm): Tracked<FilePerm>,
) -> (r: (*mut BitStream, Tracked<BitStreamPerm>))
    requires
        st.wf(),
        stream@.addr != 0,
        file_perm.ptr() == stream,
        !file_perm.is_std(),
    ensures
        r.1@.wf(r.0),
        r.1@.is_read(),
{
    let sz: usize = core::mem::size_of::<BitStream>();
    let al: usize = core::mem::align_of::<BitStream>();
    if sz == 0 || sz > isize::MAX as usize || al != 8 {
        mallocFail(st, 0);
    }
    let (raw_p, Tracked(raw)) = c_malloc(sz);
    if raw_p.addr() == 0 {
        let req_i32: i32 = if sz <= i32::MAX as usize { sz as i32 } else { i32::MAX };
        mallocFail(st, req_i32);
    }
    let bs: *mut BitStream = raw_p as *mut BitStream;
    let tracked mut pt: PointsTo<BitStream> = raw.into_typed::<BitStream>(bs.addr());
    ptr_mut_write(
        bs,
        Tracked(&mut pt),
        BitStream {
            handle: stream,
            buffer: 0,
            buffLive: 0,
            mode: b'r',
        },
    );
    let tracked perm = BitStreamPerm { pt, file_perm };
    (bs, Tracked(perm))
}

/// C: `bsOpenWriteStream(FILE* stream)` (bzip2recover.c:167-176)
pub fn bsOpenWriteStream(
    st: &RecoverState,
    stream: *mut CFile,
    Tracked(file_perm): Tracked<FilePerm>,
) -> (r: (*mut BitStream, Tracked<BitStreamPerm>))
    requires
        st.wf(),
        stream@.addr != 0,
        file_perm.ptr() == stream,
        !file_perm.is_std(),
    ensures
        r.1@.wf(r.0),
        r.1@.is_write(),
{
    let sz: usize = core::mem::size_of::<BitStream>();
    let al: usize = core::mem::align_of::<BitStream>();
    if sz == 0 || sz > isize::MAX as usize || al != 8 {
        mallocFail(st, 0);
    }
    let (raw_p, Tracked(raw)) = c_malloc(sz);
    if raw_p.addr() == 0 {
        let req_i32: i32 = if sz <= i32::MAX as usize { sz as i32 } else { i32::MAX };
        mallocFail(st, req_i32);
    }
    let bs: *mut BitStream = raw_p as *mut BitStream;
    let tracked mut pt: PointsTo<BitStream> = raw.into_typed::<BitStream>(bs.addr());
    ptr_mut_write(
        bs,
        Tracked(&mut pt),
        BitStream {
            handle: stream,
            buffer: 0,
            buffLive: 0,
            mode: b'w',
        },
    );
    let tracked perm = BitStreamPerm { pt, file_perm };
    (bs, Tracked(perm))
}

/// C: `bsPutBit(BitStream* bs, Int32 bit)` (bzip2recover.c:180-192)
pub fn bsPutBit(
    st: &mut RecoverState,
    bs: *mut BitStream,
    bit: i32,
    Tracked(perm): Tracked<&mut BitStreamPerm>,
)
    requires
        old(st).wf(),
        old(perm).wf(bs),
        old(perm).is_write(),
    ensures
        final(st).wf(),
        final(st).progName == old(st).progName,
        final(st).progName_len == old(st).progName_len,
        final(st).inFileName == old(st).inFileName,
        final(st).inFileName_len == old(st).inFileName_len,
        final(st).outFileName == old(st).outFileName,
        final(st).outFileName_len == old(st).outFileName_len,
        final(perm).wf(bs),
        final(perm).is_write(),
{
    let mut s: BitStream = *ptr_ref(bs, Tracked(&perm.pt));
    let b_bit: i32 = bit & 1i32;
    proof {
        lemma_bit_mask_01(bit);
    }
    if s.buffLive == 8 {
        let retVal = c_fputc(s.buffer, s.handle, Tracked(&perm.file_perm));
        if retVal == EOF {
            writeError(st);
        }
        if st.bytesOut < u64::MAX {
            st.bytesOut = st.bytesOut + 1;
        }
        s.buffLive = 1;
        s.buffer = b_bit;
    } else {
        proof {
            lemma_buf_upper_bound_step(s.buffLive as int);
            lemma_shift_or_bound(s.buffer, b_bit, buf_upper_bound(s.buffLive as int) as i32);
        }
        s.buffer = (s.buffer << 1i32) | b_bit;
        s.buffLive = s.buffLive + 1;
    }
    ptr_mut_write(bs, Tracked(&mut perm.pt), s);
}

/// C: `bsGetBit(BitStream* bs)` (bzip2recover.c:200-217)
/// Returns 0 or 1, or 2 to indicate EOF.
pub fn bsGetBit(
    st: &RecoverState,
    bs: *mut BitStream,
    Tracked(perm): Tracked<&mut BitStreamPerm>,
) -> (r: i32)
    requires
        st.wf(),
        old(perm).wf(bs),
        old(perm).is_read(),
    ensures
        final(perm).wf(bs),
        final(perm).is_read(),
        r == 0 || r == 1 || r == 2,
{
    let mut s: BitStream = *ptr_ref(bs, Tracked(&perm.pt));
    if s.buffLive > 0 {
        s.buffLive = s.buffLive - 1;
        let res: i32 = (s.buffer >> s.buffLive) & 1i32;
        proof {
            lemma_bit_mask_01(s.buffer >> s.buffLive);
        }
        ptr_mut_write(bs, Tracked(&mut perm.pt), s);
        res
    } else {
        let retVal = c_fgetc(s.handle, Tracked(&perm.file_perm));
        if retVal == EOF {
            if c_ferror(s.handle, Tracked(&perm.file_perm)) != 0 {
                readError(st);
            }
            return 2;
        }
        s.buffLive = 7;
        s.buffer = retVal;
        let res: i32 = (s.buffer >> 7i32) & 1i32;
        proof {
            lemma_bit_mask_01(s.buffer >> 7i32);
        }
        ptr_mut_write(bs, Tracked(&mut perm.pt), s);
        res
    }
}

/// C: `bsClose(BitStream* bs)` (bzip2recover.c:221-240)
/// Consumes `BitStreamPerm`, flushes/pads if write mode, closes `FILE*`, and frees `BitStream`.
pub fn bsClose(
    st: &mut RecoverState,
    bs: *mut BitStream,
    Tracked(perm): Tracked<BitStreamPerm>,
)
    requires
        old(st).wf(),
        perm.wf(bs),
    ensures
        final(st).wf(),
        final(st).progName == old(st).progName,
        final(st).progName_len == old(st).progName_len,
        final(st).inFileName == old(st).inFileName,
        final(st).inFileName_len == old(st).inFileName_len,
        final(st).outFileName == old(st).outFileName,
        final(st).outFileName_len == old(st).outFileName_len,
{
    let tracked BitStreamPerm { mut pt, file_perm } = perm;
    let mut s: BitStream = *ptr_ref(bs, Tracked(&pt));

    if s.mode == b'w' {
        while s.buffLive < 8
            invariant
                0 <= s.buffLive <= 8,
                0 <= s.buffer < buf_upper_bound(s.buffLive as int),
            decreases 8 - s.buffLive,
        {
            proof {
                lemma_buf_upper_bound_step(s.buffLive as int);
                lemma_shift_left1_bound(s.buffer, buf_upper_bound(s.buffLive as int) as i32);
            }
            s.buffLive = s.buffLive + 1;
            s.buffer = s.buffer << 1i32;
        }
        let retVal = c_fputc(s.buffer, s.handle, Tracked(&file_perm));
        if retVal == EOF {
            writeError(st);
        }
        if st.bytesOut < u64::MAX {
            st.bytesOut = st.bytesOut + 1;
        }
        let retVal2 = c_fflush(s.handle, Tracked(&file_perm));
        if retVal2 == EOF {
            writeError(st);
        }
    }
    let retVal3 = c_fclose(s.handle, Tracked(file_perm));
    if retVal3 == EOF {
        if s.mode == b'w' {
            writeError(st);
        } else {
            readError(st);
        }
    }
    proof {
        pt.leak_contents();
    }
    let tracked raw = pt.into_raw();
    c_free(bs as *mut u8, Tracked(raw));
}

/// C: `bsPutUChar(BitStream* bs, UChar c)` (bzip2recover.c:244-249)
pub fn bsPutUChar(
    st: &mut RecoverState,
    bs: *mut BitStream,
    c: u8,
    Tracked(perm): Tracked<&mut BitStreamPerm>,
)
    requires
        old(st).wf(),
        old(perm).wf(bs),
        old(perm).is_write(),
    ensures
        final(st).wf(),
        final(st).progName == old(st).progName,
        final(st).progName_len == old(st).progName_len,
        final(st).inFileName == old(st).inFileName,
        final(st).inFileName_len == old(st).inFileName_len,
        final(st).outFileName == old(st).outFileName,
        final(st).outFileName_len == old(st).outFileName_len,
        final(perm).wf(bs),
        final(perm).is_write(),
{
    let mut i: i32 = 7;
    while i >= 0
        invariant
            -1 <= i <= 7,
            st.wf(),
            st.progName == old(st).progName,
            st.progName_len == old(st).progName_len,
            st.inFileName == old(st).inFileName,
            st.inFileName_len == old(st).inFileName_len,
            st.outFileName == old(st).outFileName,
            st.outFileName_len == old(st).outFileName_len,
            perm.wf(bs),
            perm.is_write(),
        decreases i + 1,
    {
        let bit: i32 = (((c as u32) >> (i as u32)) & 1u32) as i32;
        bsPutBit(st, bs, bit, Tracked(perm));
        i = i - 1;
    }
}

/// C: `bsPutUInt32(BitStream* bs, UInt32 c)` (bzip2recover.c:253-260)
pub fn bsPutUInt32(
    st: &mut RecoverState,
    bs: *mut BitStream,
    c: u32,
    Tracked(perm): Tracked<&mut BitStreamPerm>,
)
    requires
        old(st).wf(),
        old(perm).wf(bs),
        old(perm).is_write(),
    ensures
        final(st).wf(),
        final(st).progName == old(st).progName,
        final(st).progName_len == old(st).progName_len,
        final(st).inFileName == old(st).inFileName,
        final(st).inFileName_len == old(st).inFileName_len,
        final(st).outFileName == old(st).outFileName,
        final(st).outFileName_len == old(st).outFileName_len,
        final(perm).wf(bs),
        final(perm).is_write(),
{
    let mut i: i32 = 31;
    while i >= 0
        invariant
            -1 <= i <= 31,
            st.wf(),
            st.progName == old(st).progName,
            st.progName_len == old(st).progName_len,
            st.inFileName == old(st).inFileName,
            st.inFileName_len == old(st).inFileName_len,
            st.outFileName == old(st).outFileName,
            st.outFileName_len == old(st).outFileName_len,
            perm.wf(bs),
            perm.is_write(),
        decreases i + 1,
    {
        let bit: i32 = ((c >> (i as u32)) & 1u32) as i32;
        bsPutBit(st, bs, bit, Tracked(perm));
        i = i - 1;
    }
}

} // verus!
