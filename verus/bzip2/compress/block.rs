// BZ2_compressBlock (compress.c:601-669 of build/compress/src, the patched
// tree), translated statement by statement. The C is in the comments, with
// file:line, above the Rust that translates it.
use crate::arr::{elem, Arr};
use crate::bits::*;
use crate::compress::*;
use crate::estate::*;
use crate::mem::*;
use crate::send::*;
use core::mem::MaybeUninit;
use verus_blocksort::block_sort::BZ2_blockSort;
use vstd::modes::tracked_swap;
use vstd::prelude::*;
use vstd::raw_ptr::*;

verus! {

broadcast use {vstd::raw_ptr::group_raw_ptr_axioms, vstd::layout::layout_of_primitives};

// bzlib_private.h:108-111
pub const BZ_HDR_B: u8 = 0x42;

pub const BZ_HDR_Z: u8 = 0x5a;

pub const BZ_HDR_h: u8 = 0x68;

pub const BZ_HDR_0: i32 = 0x30;

// ---------------------------------------------------------------------------
// The statement
// ---------------------------------------------------------------------------

/// What BZ2_blockSort needs of the state (aligned with
/// `verus_blocksort::block_sort::block_sort_pre`, allowing `nblock == 0` for
/// empty blocks and `1 <= workFactor <= 250` as set by BZ2_bzCompressInit).
pub open spec fn block_sort_pre(e: EState, a1: Arr<u32>, a2: Arr<u8>, ft: Arr<u32>) -> bool {
    let n = 100000 * e.blockSize100k;
    &&& 1 <= e.blockSize100k <= 9
    // arr1 holds n u32 cells and ptr == arr1
    &&& ini(e.arr1)
    &&& val(e.arr1) == e.ptr
    &&& a1.wf()
    &&& a1.base == e.ptr
    &&& a1.n == n
    // arr2 holds (n + 34) * 4 bytes, 4-byte aligned, and block == (UChar*)arr2
    &&& ini(e.arr2)
    &&& val(e.arr2) as *mut u8 == e.block
    &&& val(e.arr2)@.metadata == ()
    &&& val(e.arr2).addr() as int % 4 == 0
    &&& a2.wf()
    &&& a2.base == e.block
    &&& a2.n == 4 * (n + 34)
    // ftab holds 65537 u32 cells (cells may be uninitialized)
    &&& ini(e.ftab)
    &&& ft.wf()
    &&& ft.base == val(e.ftab)
    &&& ft.n == 65537
    // 0 <= nblock <= n - 14; block[0 .. nblock) initialized
    &&& 0 <= e.nblock <= n - 14
    &&& forall|k: int| #![trigger a2.m[k]] 0 <= k < e.nblock ==> a2.init(k)
    // workFactor in 1..=250 and verbosity initialized
    &&& ini(e.workFactor)
    &&& 1 <= val(e.workFactor) <= 250
    &&& ini(e.verbosity)
}

/// The state in which handle_compress (bzlib.c:386-393) calls
/// BZ2_compressBlock, with the permissions of the three allocations of
/// BZ2_bzCompressInit (bzlib.c:176-202): arr1 (n u32 cells, viewed by ptr and
/// mtfv), arr2 (4 (n + 34) bytes, viewed by block), ftab (65537 u32 cells).
/// - what BZ2_blockSort needs (`block_sort_pre`): block size, the
///   allocations, 0 <= nblock <= n - 14, block[0 .. nblock) written,
///   workFactor in 1..250, verbosity written;
/// - every byte of the block is marked in inUse (add_pair_to_block);
/// - the fields read are written: blockNo, blockCRC, combinedCRC, firstBlock;
/// - numZ == 0 (prepare_new_block, bzlib.c:121, runs before each call);
/// - after the first block (firstBlock == 0) the bit writer holds at most 31
///   bits (what the previous call left).
pub open spec fn cb_pre(e: EState, a1: Arr<u32>, a2: Arr<u8>, ft: Arr<u32>) -> bool {
    &&& block_sort_pre(e, a1, a2, ft)
    &&& alias_ok(e.ptr, e.mtfv, a1.n as int)
    &&& forall|k: int| #![trigger a2.m[k]] 0 <= k < e.nblock ==> e.inUse[a2.val(k) as int] != 0
    &&& ini(e.blockNo)
    &&& ini(e.blockCRC)
    &&& ini(e.combinedCRC)
    &&& ini(e.firstBlock)
    &&& ini(e.numZ)
    &&& val(e.numZ) == 0
    &&& val(e.firstBlock) == 0 ==> ini(e.bsLive) && ini(e.bsBuff) && 0 <= val(e.bsLive) <= 31
}

/// The fields BZ2_compressBlock writes (it and its callees); the others are unchanged.
pub open spec fn cb_frame(a: EState, b: EState) -> bool {
    b == EState {
        origPtr: b.origPtr,
        zbits: b.zbits,
        numZ: b.numZ,
        nInUse: b.nInUse,
        unseqToSeq: b.unseqToSeq,
        bsBuff: b.bsBuff,
        bsLive: b.bsLive,
        blockCRC: b.blockCRC,
        combinedCRC: b.combinedCRC,
        firstBlock: b.firstBlock,
        nMTF: b.nMTF,
        mtfFreq: b.mtfFreq,
        selector: b.selector,
        selectorMtf: b.selectorMtf,
        len: b.len,
        code: b.code,
        rfreq: b.rfreq,
        len_pack: b.len_pack,
        ..a
    }
}

/// What holds after the call: the frame; the permissions back, of the same
/// allocations; the block unchanged; `zbits == &arr2[nblock]` and
/// `zbits[0 .. numZ)` written, inside arr2 (what copy_output_until_stop
/// reads); firstBlock is False; the bit writer holds at most 31 bits after a
/// block that is not the last, none after the last (bsFinishWrite).
pub open spec fn cb_post(
    e0: EState,
    e: EState,
    last: u8,
    a10: Arr<u32>,
    a20: Arr<u8>,
    ft0: Arr<u32>,
    a1: Arr<u32>,
    a2: Arr<u8>,
    ft: Arr<u32>,
) -> bool {
    &&& cb_frame(e0, e)
    &&& a1.wf() && a1.base == a10.base && a1.n == a10.n
    &&& a2.wf() && a2.base == a20.base && a2.n == a20.n
    &&& ft.wf() && ft.base == ft0.base && ft.n == ft0.n
    &&& forall|k: int| #![trigger a2.m[k]] 0 <= k < e0.nblock ==> a2.init(k) && a2.val(k) == a20.val(k)
    &&& out_ok(e, a2, e0.nblock as int)
    &&& ini(e.firstBlock) && val(e.firstBlock) == 0
    &&& ini(e.blockCRC)
    &&& ini(e.combinedCRC)
    &&& ini(e.bsLive)
    &&& last == 0 ==> ini(e.bsBuff) && 0 <= val(e.bsLive) <= 31
    &&& last != 0 ==> val(e.bsLive) <= 0
}

// ---------------------------------------------------------------------------
// BZ2_compressBlock
// ---------------------------------------------------------------------------

/* C, compress.c:601-604
/*---------------------------------------------------*/
void BZ2_compressBlock ( EState* s, Bool is_last_block )
{
   if (s->nblock > 0) {
*/
// `e` is the EState that `s` points to, taken with ptr_mut_ref for each
// stretch of field accesses between the calls that take `s`.
#[verifier::loop_isolation(false)]
#[verifier::rlimit(40)]
pub fn BZ2_compressBlock(
    s: *mut EState,
    is_last_block: u8,
    Tracked(sp): Tracked<&mut PointsTo<EState>>,
    Tracked(a1): Tracked<&mut Arr<u32>>,
    Tracked(a2): Tracked<&mut Arr<u8>>,
    Tracked(ft): Tracked<&mut Arr<u32>>,
)
    requires
        old(sp).ptr() == s,
        old(sp).is_init(),
        cb_pre(old(sp).value(), *old(a1), *old(a2), *old(ft)),
    ensures
        final(sp).ptr() == s,
        final(sp).is_init(),
        cb_post(
            old(sp).value(),
            final(sp).value(),
            is_last_block,
            *old(a1),
            *old(a2),
            *old(ft),
            *final(a1),
            *final(a2),
            *final(ft),
        ),
{
    let ghost e0 = sp.value();
    let ghost a20 = *a2;
    let ghost nb = e0.nblock as int;
    let ghost n = 100000 * e0.blockSize100k;
    if ptr_ref(s, Tracked(&*sp)).nblock > 0 {
        {
            let e: &mut EState = ptr_mut_ref(s, Tracked(&mut *sp));
            /* C, compress.c:606-609, the macro BZ_FINALISE_CRC of bzlib_private.h:162-165
      BZ_FINALISE_CRC ( s->blockCRC );
      s->combinedCRC = (s->combinedCRC << 1) | (s->combinedCRC >> 31);
      s->combinedCRC ^= s->blockCRC;
      if (!s->firstBlock) s->numZ = 0;

#define BZ_FINALISE_CRC(crcVar)                \
{                                              \
   crcVar = ~(crcVar);                         \
}
            */
            e.blockCRC = mk(!fld(&e.blockCRC));
            e.combinedCRC = mk((fld(&e.combinedCRC) << 1u32) | (fld(&e.combinedCRC) >> 31u32));
            e.combinedCRC = mk(fld(&e.combinedCRC) ^ fld(&e.blockCRC));
            if !(fld(&e.firstBlock) != 0) {
                e.numZ = mk(0);
            }

            /* C, compress.c:611-614
      if (s->verbosity >= 2)
         VPrintf4( "    block %u: crc = 0x%08x, "
                   "combined CRC = 0x%08x, size = %d\n",
                   s->blockNo, s->blockCRC, s->combinedCRC, s->nblock );
            */
            // VPrintf: no output (as with BZ_NO_STDIO); the arguments are read.
            if fld(&e.verbosity) >= 2 {
                let _ = (fld(&e.blockNo), fld(&e.blockCRC), fld(&e.combinedCRC), e.nblock);
            }
        }

        /* C, compress.c:616-617
      BZ2_blockSort ( s );
   }
        */
        BZ2_blockSort(s, Tracked(&mut *sp), Tracked(&mut *a1), Tracked(&mut *a2), Tracked(&mut *ft));
    }
    let ghost e1 = sp.value();
    let ghost a21 = *a2;
    assert(forall|k: int| #![trigger a2.m[k]] 0 <= k < nb ==> a2.init(k) && a2.val(k) == a20.val(k));

    {
        let e: &mut EState = ptr_mut_ref(s, Tracked(&mut *sp));
        /* C, compress.c:619
   s->zbits = (UChar*) (&((UChar*)s->arr2)[s->nblock]);
        */
        let arr2: *mut u8 = fld(&e.arr2) as *mut u8;
        // C: the pointer &arr2[nblock] stays inside the allocation
        assert(0 <= e.nblock <= a2.n);
        e.zbits = mk(arr2.with_addr(arr2.addr() + e.nblock as usize));
        assert(val(e.zbits)@ == elem(a2.base, nb)@);

        /* C, compress.c:621-628
   /*-- If this is the first block, create the stream header. --*/
   if (s->firstBlock) {
      BZ2_bsInitWrite ( s );
      bsPutUChar ( s, BZ_HDR_B );
      bsPutUChar ( s, BZ_HDR_Z );
      bsPutUChar ( s, BZ_HDR_h );
      bsPutUChar ( s, (UChar)(BZ_HDR_0 + s->blockSize100k) );
   }
        */
        if fld(&e.firstBlock) != 0 {
            BZ2_bsInitWrite(e);
            assert(bw(*e, *a2, nb));
            bsPutUChar(e, Tracked(&mut *a2), Ghost(nb), BZ_HDR_B);
            bsPutUChar(e, Tracked(&mut *a2), Ghost(nb), BZ_HDR_Z);
            bsPutUChar(e, Tracked(&mut *a2), Ghost(nb), BZ_HDR_h);
            bsPutUChar(e, Tracked(&mut *a2), Ghost(nb), (BZ_HDR_0 + e.blockSize100k) as u8);
        }
        assert(bw(*e, *a2, nb) && bits(*e) <= 63);
    }

    /* C, compress.c:630-653
   if (s->nblock > 0) {

      bsPutUChar ( s, 0x31 ); bsPutUChar ( s, 0x41 );
      bsPutUChar ( s, 0x59 ); bsPutUChar ( s, 0x26 );
      bsPutUChar ( s, 0x53 ); bsPutUChar ( s, 0x59 );

      /*-- Now the block's CRC, so it is in a known place. --*/
      bsPutUInt32 ( s, s->blockCRC );

      /*--
         Now a single bit indicating (non-)randomisation.
         As of version 0.9.5, we use a better sorting algorithm
         which makes randomisation unnecessary.  So always set
         the randomised bit to 'no'.  Of course, the decoder
         still needs to be able to handle randomised blocks
         so as to maintain backwards compatibility with
         older versions of bzip2.
      --*/
      bsW(s,1,0);

      bsW ( s, 24, s->origPtr );
      generateMTFValues ( s );
      sendMTFValues ( s );
   }
    */
    if ptr_ref(s, Tracked(&*sp)).nblock > 0 {
        {
            let e: &mut EState = ptr_mut_ref(s, Tracked(&mut *sp));
            bsPutUChar(e, Tracked(&mut *a2), Ghost(nb), 0x31);
            bsPutUChar(e, Tracked(&mut *a2), Ghost(nb), 0x41);
            bsPutUChar(e, Tracked(&mut *a2), Ghost(nb), 0x59);
            bsPutUChar(e, Tracked(&mut *a2), Ghost(nb), 0x26);
            bsPutUChar(e, Tracked(&mut *a2), Ghost(nb), 0x53);
            bsPutUChar(e, Tracked(&mut *a2), Ghost(nb), 0x59);
            let crc: u32 = fld(&e.blockCRC);
            bsPutUInt32(e, Tracked(&mut *a2), Ghost(nb), crc);
            bsW(e, Tracked(&mut *a2), Ghost(nb), 1, 0);
            // origPtr: Int32 converted to the UInt32 parameter
            let op: u32 = fld(&e.origPtr) as u32;
            bsW(e, Tracked(&mut *a2), Ghost(nb), 24, op);
        }
        let ghost e2 = sp.value();
        assert(bits(e2) <= 168);
        // Ghost: arr1 goes to generateMTFValues by value, and comes back as
        // u16 cells (mtfv) and u32 cells.
        let tracked mut a1v: Arr<u32> = Arr { m: Map::tracked_empty(), base: a1.base, n: 0 };
        proof {
            tracked_swap(a1, &mut a1v);
        }
        assert(pre(e2, a1v, *a2));
        let Tracked(out) = generateMTFValues(s, Tracked(&mut *sp), Tracked(a1v), Tracked(&*a2));
        let ghost e3 = sp.value();
        assert(send_pre(e3, out.lo, *a2, nb));
        sendMTFValues(s, Tracked(&mut *sp), Tracked(&out.lo), Tracked(&mut *a2), Ghost(nb));
        // Ghost: arr1 is n u32 cells again.
        proof {
            let k: int = if nb == 0 { 1 } else { nb };
            let tracked Arr1 { lo, hi } = out;
            let tracked mut back = unretype(lo, hi, e0.ptr, e0.mtfv, k, n);
            tracked_swap(a1, &mut back);
        }
    }
    let ghost e4 = sp.value();
    assert(bw(e4, *a2, nb));
    assert(bits(e4) <= 168 + send_bits(nb + 1));

    {
        let e: &mut EState = ptr_mut_ref(s, Tracked(&mut *sp));
        /* C, compress.c:656-666
   /*-- If this is the last block, add the stream trailer. --*/
   if (is_last_block) {

      bsPutUChar ( s, 0x17 ); bsPutUChar ( s, 0x72 );
      bsPutUChar ( s, 0x45 ); bsPutUChar ( s, 0x38 );
      bsPutUChar ( s, 0x50 ); bsPutUChar ( s, 0x90 );
      bsPutUInt32 ( s, s->combinedCRC );
      if (s->verbosity >= 2)
         VPrintf1( "    final combined CRC = 0x%08x\n   ", s->combinedCRC );
      bsFinishWrite ( s );
   }
        */
        if is_last_block != 0 {
            bsPutUChar(e, Tracked(&mut *a2), Ghost(nb), 0x17);
            bsPutUChar(e, Tracked(&mut *a2), Ghost(nb), 0x72);
            bsPutUChar(e, Tracked(&mut *a2), Ghost(nb), 0x45);
            bsPutUChar(e, Tracked(&mut *a2), Ghost(nb), 0x38);
            bsPutUChar(e, Tracked(&mut *a2), Ghost(nb), 0x50);
            bsPutUChar(e, Tracked(&mut *a2), Ghost(nb), 0x90);
            let crc: u32 = fld(&e.combinedCRC);
            bsPutUInt32(e, Tracked(&mut *a2), Ghost(nb), crc);
            if fld(&e.verbosity) >= 2 {
                let _ = fld(&e.combinedCRC);
            }
            bsFinishWrite(e, Tracked(&mut *a2), Ghost(nb));
        }

        /* C, compress.c:668-669
   s->firstBlock = False;
}
        */
        e.firstBlock = mk(0u8);
    }
}

} // verus!
