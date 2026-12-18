// Compression stream layer of bzlib.c (lines 90-492 of build/src, the patched
// tree), translated statement by statement.
use crate::arr::{carve, elem, uncarve, wr, Arr};
use crate::crctable::bz_update_crc;
use crate::estate::*;
use crate::spec::*;
use core::ffi::c_void;
use core::mem::MaybeUninit;
use bzlib_sys::{call_bzalloc, call_bzfree, AllocFn, BzStream, FreeFn};
use verus_compress::bits::out_ok;
use verus_compress::block::{cb_pre, BZ2_compressBlock};
use verus_compress::mem::alias_ok;
use vstd::modes::tracked_swap;
use vstd::prelude::*;
use vstd::raw_ptr::*;

verus! {

broadcast use {vstd::raw_ptr::group_raw_ptr_axioms, vstd::layout::layout_of_primitives};

// ---------------------------------------------------------------------------
// bz_config_ok (bzlib.c:90-97)
// ---------------------------------------------------------------------------

/* C, bzlib.c:90-97
static
int bz_config_ok ( void )
{
   if (sizeof(int)   != 4) return 0;
   if (sizeof(short) != 2) return 0;
   if (sizeof(char)  != 1) return 0;
   return 1;
}
*/
pub fn bz_config_ok() -> (r: i32)
    ensures
        r == 1,
{
    if core::mem::size_of::<i32>() != 4 {
        return 0;
    }
    if core::mem::size_of::<i16>() != 2 {
        return 0;
    }
    if core::mem::size_of::<i8>() != 1 {
        return 0;
    }
    1
}

// ---------------------------------------------------------------------------
// prepare_new_block (bzlib.c:116-127, with counters-0001 patch)
// ---------------------------------------------------------------------------

/* C, bzlib.c:116-127
static
void prepare_new_block ( EState* s )
{
   Int32 i;
   s->nblock = 0;
   s->numZ = 0;
   s->state_out_pos = 0;
   BZ_INITIALISE_CRC ( s->blockCRC );
   for (i = 0; i < 256; i++) s->inUse[i] = False;
   s->blockNo++;
}
*/
pub fn prepare_new_block(e: &mut EState)
    requires
        ini(old(e).blockNo),
    ensures
        prep_frame(*old(e), *final(e)),
        final(e).nblock == 0,
        ini(final(e).numZ) && val(final(e).numZ) == 0,
        ini(final(e).state_out_pos) && val(final(e).state_out_pos) == 0,
        ini(final(e).blockCRC) && val(final(e).blockCRC) == 0xffff_ffffu32,
        forall|k: int| 0 <= k < 256 ==> final(e).inUse[k] == BZ_FALSE,
        ini(final(e).blockNo) && val(final(e).blockNo) == val(old(e).blockNo).wrapping_add(1),
{
    let ghost e0 = *e;
    let mut i: i32;
    e.nblock = 0;
    e.numZ = mk(0);
    e.state_out_pos = mk(0);
    e.blockCRC = mk(0xffff_ffffu32);
    i = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            prep_frame(e0, *e),
            e.nblock == 0,
            ini(e.numZ) && val(e.numZ) == 0,
            ini(e.state_out_pos) && val(e.state_out_pos) == 0,
            ini(e.blockCRC) && val(e.blockCRC) == 0xffff_ffffu32,
            ini(e.blockNo) && val(e.blockNo) == val(e0.blockNo),
            forall|k: int| 0 <= k < i ==> e.inUse[k] == BZ_FALSE,
        decreases 256 - i,
    {
        e.inUse[i as usize] = BZ_FALSE;
        i = i + 1;
    }
    e.blockNo = mk(fld(&e.blockNo).wrapping_add(1));
}

// ---------------------------------------------------------------------------
// init_RL & isempty_RL (bzlib.c:131-147)
// ---------------------------------------------------------------------------

/* C, bzlib.c:131-137
static
void init_RL ( EState* s )
{
   s->state_in_ch  = 256;
   s->state_in_len = 0;
}
*/
pub fn init_RL(e: &mut EState)
    ensures
        *final(e) == (EState {
            state_in_ch: final(e).state_in_ch,
            state_in_len: final(e).state_in_len,
            ..*old(e)
        }),
        ini(final(e).state_in_ch) && val(final(e).state_in_ch) == 256,
        ini(final(e).state_in_len) && val(final(e).state_in_len) == 0,
        rl_ok(*final(e)),
{
    e.state_in_ch = mk(256u32);
    e.state_in_len = mk(0i32);
}

/* C, bzlib.c:140-147
static
Bool isempty_RL ( EState* s )
{
   if (s->state_in_ch < 256 && s->state_in_len > 0)
      return False; else
      return True;
}
*/
pub fn isempty_RL(e: &EState) -> (r: u8)
    requires
        ini(e.state_in_ch),
        ini(e.state_in_len),
    ensures
        r == BZ_FALSE <==> (val(e.state_in_ch) < 256 && val(e.state_in_len) > 0),
        r == BZ_TRUE <==> !(val(e.state_in_ch) < 256 && val(e.state_in_len) > 0),
{
    if fld(&e.state_in_ch) < 256 && fld(&e.state_in_len) > 0 {
        BZ_FALSE
    } else {
        BZ_TRUE
    }
}

// ---------------------------------------------------------------------------
// add_pair_to_block (bzlib.c:218-252)
// ---------------------------------------------------------------------------

/* C, bzlib.c:218-252
static
void add_pair_to_block ( EState* s )
{
   Int32 i;
   UChar ch = (UChar)(s->state_in_ch);
   for (i = 0; i < s->state_in_len; i++) {
      BZ_UPDATE_CRC( s->blockCRC, ch );
   }
   s->inUse[s->state_in_ch] = True;
   switch (s->state_in_len) {
      case 1:
         s->block[s->nblock] = (UChar)ch; s->nblock++;
         break;
      case 2:
         s->block[s->nblock] = (UChar)ch; s->nblock++;
         s->block[s->nblock] = (UChar)ch; s->nblock++;
         break;
      case 3:
         s->block[s->nblock] = (UChar)ch; s->nblock++;
         s->block[s->nblock] = (UChar)ch; s->nblock++;
         s->block[s->nblock] = (UChar)ch; s->nblock++;
         break;
      default:
         s->inUse[s->state_in_len-4] = True;
         s->block[s->nblock] = (UChar)ch; s->nblock++;
         s->block[s->nblock] = (UChar)ch; s->nblock++;
         s->block[s->nblock] = (UChar)ch; s->nblock++;
         s->block[s->nblock] = (UChar)ch; s->nblock++;
         s->block[s->nblock] = ((UChar)(s->state_in_len-4));
         s->nblock++;
         break;
   }
}
*/
pub fn add_pair_to_block(e: &mut EState, Tracked(a2): Tracked<&mut Arr<u8>>)
    requires
        ini(old(e).state_in_ch),
        ini(old(e).state_in_len),
        val(old(e).state_in_ch) < 256,
        1 <= val(old(e).state_in_len) <= 255,
        ini(old(e).blockCRC),
        old(a2).wf(),
        old(a2).base == old(e).block,
        0 <= old(e).nblock,
        old(e).nblock + 5 <= old(a2).n,
        old(e).nblock <= i32::MAX - 5,
        forall|k: int|
            #![trigger old(a2).m[k]]
            0 <= k < old(e).nblock ==> old(a2).init(k) && old(e).inUse[old(a2).val(k) as int] != 0,
    ensures
        add_pair_frame(*old(e), *final(e)),
        ini(final(e).blockCRC),
        final(a2).wf(),
        final(a2).base == old(a2).base,
        final(a2).n == old(a2).n,
        final(e).nblock == old(e).nblock + (if val(old(e).state_in_len) == 1 {
            1int
        } else if val(old(e).state_in_len) == 2 {
            2int
        } else if val(old(e).state_in_len) == 3 {
            3int
        } else {
            5int
        }),
        forall|k: int|
            #![trigger final(a2).m[k]]
            0 <= k < final(e).nblock ==> final(a2).init(k) && final(e).inUse[final(a2).val(k) as int]
                != 0,
{
    let ghost e0 = *e;
    let state_in_ch: u32 = fld(&e.state_in_ch);
    let state_in_len: i32 = fld(&e.state_in_len);
    let ch: u8 = state_in_ch as u8;
    let mut i: i32 = 0;
    while i < state_in_len
        invariant
            0 <= i <= state_in_len,
            *e == (EState { blockCRC: e.blockCRC, ..e0 }),
            ini(e.blockCRC),
        decreases state_in_len - i,
    {
        let crc = bz_update_crc(fld(&e.blockCRC), ch);
        e.blockCRC = mk(crc);
        i = i + 1;
    }
    e.inUse[state_in_ch as usize] = BZ_TRUE;
    let blk: *mut u8 = e.block;
    let ghost nb0 = e.nblock as int;
    match state_in_len {
        1 => {
            wr(blk, e.nblock as usize, ch, Tracked(&mut *a2));
            e.nblock = e.nblock + 1;
        },
        2 => {
            wr(blk, e.nblock as usize, ch, Tracked(&mut *a2));
            e.nblock = e.nblock + 1;
            wr(blk, e.nblock as usize, ch, Tracked(&mut *a2));
            e.nblock = e.nblock + 1;
        },
        3 => {
            wr(blk, e.nblock as usize, ch, Tracked(&mut *a2));
            e.nblock = e.nblock + 1;
            wr(blk, e.nblock as usize, ch, Tracked(&mut *a2));
            e.nblock = e.nblock + 1;
            wr(blk, e.nblock as usize, ch, Tracked(&mut *a2));
            e.nblock = e.nblock + 1;
        },
        _ => {
            let run_extra: u8 = (state_in_len - 4) as u8;
            e.inUse[(state_in_len - 4) as usize] = BZ_TRUE;
            wr(blk, e.nblock as usize, ch, Tracked(&mut *a2));
            e.nblock = e.nblock + 1;
            wr(blk, e.nblock as usize, ch, Tracked(&mut *a2));
            e.nblock = e.nblock + 1;
            wr(blk, e.nblock as usize, ch, Tracked(&mut *a2));
            e.nblock = e.nblock + 1;
            wr(blk, e.nblock as usize, ch, Tracked(&mut *a2));
            e.nblock = e.nblock + 1;
            wr(blk, e.nblock as usize, run_extra, Tracked(&mut *a2));
            e.nblock = e.nblock + 1;
        },
    }
    assert forall|k: int| #![trigger a2.m[k]] 0 <= k < e.nblock implies a2.init(k) && e.inUse[a2.val(
        k,
    ) as int] != 0 by {
        if k < nb0 {
            assert(a2.m[k] == old(a2).m[k]);
        }
    };
}

// ---------------------------------------------------------------------------
// flush_RL (bzlib.c:256-263)
// ---------------------------------------------------------------------------

/* C, bzlib.c:256-263
static
void flush_RL ( EState* s )
{
   if (s->state_in_ch < 256) add_pair_to_block ( s );
   init_RL ( s );
}
*/
pub fn flush_RL(e: &mut EState, Tracked(a2): Tracked<&mut Arr<u8>>)
    requires
        rl_ok(*old(e)),
        ini(old(e).blockCRC),
        old(a2).wf(),
        old(a2).base == old(e).block,
        0 <= old(e).nblock,
        old(e).nblock + 5 <= old(a2).n,
        old(e).nblock <= i32::MAX - 5,
        forall|k: int|
            #![trigger old(a2).m[k]]
            0 <= k < old(e).nblock ==> old(a2).init(k) && old(e).inUse[old(a2).val(k) as int] != 0,
    ensures
        rl_write_frame(*old(e), *final(e)),
        ini(final(e).blockCRC),
        ini(final(e).state_in_ch) && val(final(e).state_in_ch) == 256,
        ini(final(e).state_in_len) && val(final(e).state_in_len) == 0,
        rl_ok(*final(e)),
        final(a2).wf(),
        final(a2).base == old(a2).base,
        final(a2).n == old(a2).n,
        final(e).nblock <= old(e).nblock + (if val(old(e).state_in_ch) == 256 {
            0int
        } else if val(old(e).state_in_len) == 1 {
            1int
        } else {
            5int
        }),
        old(e).nblock <= final(e).nblock,
        forall|k: int|
            #![trigger final(a2).m[k]]
            0 <= k < final(e).nblock ==> final(a2).init(k) && final(e).inUse[final(a2).val(k) as int]
                != 0,
{
    if fld(&e.state_in_ch) < 256 {
        add_pair_to_block(e, Tracked(&mut *a2));
    }
    init_RL(e);
}

// ---------------------------------------------------------------------------
// ADD_CHAR_TO_BLOCK (bzlib.c:267-291)
// ---------------------------------------------------------------------------

/* C, bzlib.c:267-291
#define ADD_CHAR_TO_BLOCK(zs,zchh0)               \
{                                                 \
   UInt32 zchh = (UInt32)(zchh0);                 \
   /*-- fast track the common case --*/           \
   if (zchh != zs->state_in_ch &&                 \
       zs->state_in_len == 1) {                   \
      UChar ch = (UChar)(zs->state_in_ch);        \
      BZ_UPDATE_CRC( zs->blockCRC, ch );          \
      zs->inUse[zs->state_in_ch] = True;          \
      zs->block[zs->nblock] = (UChar)ch;          \
      zs->nblock++;                               \
      zs->state_in_ch = zchh;                     \
   }                                              \
   else                                           \
   /*-- general, uncommon cases --*/              \
   if (zchh != zs->state_in_ch ||                 \
      zs->state_in_len == 255) {                  \
      if (zs->state_in_ch < 256)                  \
         add_pair_to_block ( zs );                \
      zs->state_in_ch = zchh;                     \
      zs->state_in_len = 1;                       \
   } else {                                       \
      zs->state_in_len++;                         \
   }                                              \
}
*/
#[inline(always)]
pub fn add_char_to_block(e: &mut EState, zchh0: u8, Tracked(a2): Tracked<&mut Arr<u8>>)
    requires
        rl_ok(*old(e)),
        ini(old(e).blockCRC),
        ini(old(e).nblockMAX),
        old(a2).wf(),
        old(a2).base == old(e).block,
        0 <= old(e).nblock < val(old(e).nblockMAX),
        val(old(e).nblockMAX) + 5 <= old(a2).n,
        val(old(e).nblockMAX) <= i32::MAX - 5,
        forall|k: int|
            #![trigger old(a2).m[k]]
            0 <= k < old(e).nblock ==> old(a2).init(k) && old(e).inUse[old(a2).val(k) as int] != 0,
    ensures
        rl_write_frame(*old(e), *final(e)),
        rl_ok(*final(e)),
        ini(final(e).blockCRC),
        final(a2).wf(),
        final(a2).base == old(a2).base,
        final(a2).n == old(a2).n,
        old(e).nblock <= final(e).nblock <= val(old(e).nblockMAX) + 4,
        final(e).nblock >= val(old(e).nblockMAX) ==> (val(final(e).state_in_ch) < 256 && val(
            final(e).state_in_len,
        ) == 1),
        forall|k: int|
            #![trigger final(a2).m[k]]
            0 <= k < final(e).nblock ==> final(a2).init(k) && final(e).inUse[final(a2).val(k) as int]
                != 0,
{
    let zchh: u32 = zchh0 as u32;
    let state_in_ch: u32 = fld(&e.state_in_ch);
    let state_in_len: i32 = fld(&e.state_in_len);
    if zchh != state_in_ch && state_in_len == 1 {
        let ch: u8 = state_in_ch as u8;
        let crc = bz_update_crc(fld(&e.blockCRC), ch);
        e.blockCRC = mk(crc);
        e.inUse[state_in_ch as usize] = BZ_TRUE;
        let ghost nb0 = e.nblock as int;
        let blk: *mut u8 = e.block;
        wr(blk, e.nblock as usize, ch, Tracked(&mut *a2));
        e.nblock = e.nblock + 1;
        e.state_in_ch = mk(zchh);
        assert forall|k: int| #![trigger a2.m[k]] 0 <= k < e.nblock implies a2.init(k)
            && e.inUse[a2.val(k) as int] != 0 by {
            if k < nb0 {
                assert(a2.m[k] == old(a2).m[k]);
            }
        };
    } else if zchh != state_in_ch || state_in_len == 255 {
        if state_in_ch < 256 {
            add_pair_to_block(e, Tracked(&mut *a2));
        }
        e.state_in_ch = mk(zchh);
        e.state_in_len = mk(1i32);
    } else {
        e.state_in_len = mk(state_in_len + 1);
    }
}

// ---------------------------------------------------------------------------
// copy_input_until_stop (bzlib.c:295-336)
// ---------------------------------------------------------------------------

/* C, bzlib.c:295-336
static
Bool copy_input_until_stop ( EState* s )
{
   Bool progress_in = False;

   if (s->mode == BZ_M_RUNNING) {

      /*-- fast track the common case --*/
      while (True) {
         /*-- block full? --*/
         if (s->nblock >= s->nblockMAX) break;
         /*-- no input? --*/
         if (s->strm->avail_in == 0) break;
         progress_in = True;
         ADD_CHAR_TO_BLOCK ( s, (UInt32)(*((UChar*)(s->strm->next_in))) ); 
         s->strm->next_in++;
         s->strm->avail_in--;
         s->strm->total_in_lo32++;
         if (s->strm->total_in_lo32 == 0) s->strm->total_in_hi32++;
      }

   } else {

      /*-- general, uncommon case --*/
      while (True) {
         /*-- block full? --*/
         if (s->nblock >= s->nblockMAX) break;
         /*-- no input? --*/
         if (s->strm->avail_in == 0) break;
         /*-- flush/finish end? --*/
         if (s->avail_in_expect == 0) break;
         progress_in = True;
         ADD_CHAR_TO_BLOCK ( s, (UInt32)(*((UChar*)(s->strm->next_in))) ); 
         s->strm->next_in++;
         s->strm->avail_in--;
         s->strm->total_in_lo32++;
         if (s->strm->total_in_lo32 == 0) s->strm->total_in_hi32++;
         s->avail_in_expect--;
      }
   }
   return progress_in;
}
*/
#[verifier::loop_isolation(false)]
pub fn copy_input_until_stop(
    e: &mut EState,
    strm: &mut BzStream,
    Tracked(a2): Tracked<&mut Arr<u8>>,
    Tracked(inp): Tracked<&Arr<u8>>,
) -> (progress_in: u8)
    requires
        ini(old(e).mode),
        val(old(e).mode) == BZ_M_RUNNING || val(old(e).mode) == BZ_M_FLUSHING || val(old(e).mode)
            == BZ_M_FINISHING,
        val(old(e).mode) != BZ_M_RUNNING ==> ini(old(e).avail_in_expect),
        rl_ok(*old(e)),
        ini(old(e).blockCRC),
        ini(old(e).nblockMAX),
        old(a2).wf(),
        old(a2).base == old(e).block,
        0 <= old(e).nblock <= val(old(e).nblockMAX) + 4,
        old(e).nblock >= val(old(e).nblockMAX) ==> (val(old(e).state_in_ch) < 256 && val(
            old(e).state_in_len,
        ) == 1),
        val(old(e).nblockMAX) + 5 <= old(a2).n,
        val(old(e).nblockMAX) <= i32::MAX - 5,
        forall|k: int|
            #![trigger old(a2).m[k]]
            0 <= k < old(e).nblock ==> old(a2).init(k) && old(e).inUse[old(a2).val(k) as int] != 0,
        in_ok(*old(strm), *inp),
    ensures
        *final(e) == (EState {
            blockCRC: final(e).blockCRC,
            inUse: final(e).inUse,
            nblock: final(e).nblock,
            state_in_ch: final(e).state_in_ch,
            state_in_len: final(e).state_in_len,
            avail_in_expect: final(e).avail_in_expect,
            ..*old(e)
        }),
        val(old(e).mode) == BZ_M_RUNNING ==> final(e).avail_in_expect == old(e).avail_in_expect,
        val(old(e).mode) != BZ_M_RUNNING ==> ini(final(e).avail_in_expect),
        rl_ok(*final(e)),
        ini(final(e).blockCRC),
        final(a2).wf(),
        final(a2).base == old(a2).base,
        final(a2).n == old(a2).n,
        old(e).nblock <= final(e).nblock <= val(old(e).nblockMAX) + 4,
        final(e).nblock >= val(old(e).nblockMAX) ==> (val(final(e).state_in_ch) < 256 && val(
            final(e).state_in_len,
        ) == 1),
        forall|k: int|
            #![trigger final(a2).m[k]]
            0 <= k < final(e).nblock ==> final(a2).init(k) && final(e).inUse[final(a2).val(k) as int]
                != 0,
        in_ok(*final(strm), *inp),
        final(strm).avail_in <= old(strm).avail_in,
        final(strm).avail_in == old(strm).avail_in ==> final(e).nblock == old(e).nblock,
        final(strm).next_out == old(strm).next_out,
        final(strm).avail_out == old(strm).avail_out,
        final(strm).total_out_lo32 == old(strm).total_out_lo32,
        final(strm).total_out_hi32 == old(strm).total_out_hi32,
        final(strm).state == old(strm).state,
        final(strm).bzalloc == old(strm).bzalloc,
        final(strm).bzfree == old(strm).bzfree,
        final(strm).opaque == old(strm).opaque,
        final(e).nblock >= val(old(e).nblockMAX) || final(strm).avail_in == 0 || (val(old(e).mode)
            != BZ_M_RUNNING && val(final(e).avail_in_expect) == 0),
        progress_in == BZ_FALSE || progress_in == BZ_TRUE,
{
    let ghost e0 = *e;
    let ghost strm0 = *strm;
    let mut progress_in: u8 = BZ_FALSE;

    if fld(&e.mode) == BZ_M_RUNNING {
        loop
            invariant
                *e == (EState {
                    blockCRC: e.blockCRC,
                    inUse: e.inUse,
                    nblock: e.nblock,
                    state_in_ch: e.state_in_ch,
                    state_in_len: e.state_in_len,
                    ..e0
                }),
                rl_ok(*e),
                ini(e.blockCRC),
                a2.wf(),
                a2.base == e0.block,
                a2.n == old(a2).n,
                e0.nblock <= e.nblock <= val(e0.nblockMAX) + 4,
                e.nblock >= val(e0.nblockMAX) ==> (val(e.state_in_ch) < 256 && val(e.state_in_len)
                    == 1),
                forall|k: int|
                    #![trigger a2.m[k]]
                    0 <= k < e.nblock ==> a2.init(k) && e.inUse[a2.val(k) as int] != 0,
                in_ok(*strm, *inp),
                strm.avail_in <= strm0.avail_in,
                strm.avail_in == strm0.avail_in ==> e.nblock == e0.nblock,
                strm.next_out == strm0.next_out,
                strm.avail_out == strm0.avail_out,
                strm.total_out_lo32 == strm0.total_out_lo32,
                strm.total_out_hi32 == strm0.total_out_hi32,
                strm.state == strm0.state,
                strm.bzalloc == strm0.bzalloc,
                strm.bzfree == strm0.bzfree,
                strm.opaque == strm0.opaque,
                progress_in == BZ_FALSE || progress_in == BZ_TRUE,
            decreases strm.avail_in,
        {
            if e.nblock >= fld(&e.nblockMAX) {
                break;
            }
            if strm.avail_in == 0 {
                break;
            }
            progress_in = BZ_TRUE;
            let p_in: *mut u8 = strm.next_in as *mut u8;
            let ghost idx: int = inp.n - strm.avail_in;
            assert(p_in@ == elem(inp.base, idx)@);
            let ch: u8 = *ptr_ref(p_in, Tracked(inp.m.tracked_borrow(idx)));
            add_char_to_block(e, ch, Tracked(&mut *a2));
            strm.next_in = strm.next_in.with_addr(strm.next_in.addr() + 1);
            strm.avail_in = strm.avail_in - 1;
            strm.total_in_lo32 = strm.total_in_lo32.wrapping_add(1);
            if strm.total_in_lo32 == 0 {
                strm.total_in_hi32 = strm.total_in_hi32.wrapping_add(1);
            }
            assert((strm.next_in as *mut u8)@ == elem(inp.base, inp.n - strm.avail_in)@);
        }
    } else {
        loop
            invariant
                *e == (EState {
                    blockCRC: e.blockCRC,
                    inUse: e.inUse,
                    nblock: e.nblock,
                    state_in_ch: e.state_in_ch,
                    state_in_len: e.state_in_len,
                    avail_in_expect: e.avail_in_expect,
                    ..e0
                }),
                ini(e.avail_in_expect),
                rl_ok(*e),
                ini(e.blockCRC),
                a2.wf(),
                a2.base == e0.block,
                a2.n == old(a2).n,
                e0.nblock <= e.nblock <= val(e0.nblockMAX) + 4,
                e.nblock >= val(e0.nblockMAX) ==> (val(e.state_in_ch) < 256 && val(e.state_in_len)
                    == 1),
                forall|k: int|
                    #![trigger a2.m[k]]
                    0 <= k < e.nblock ==> a2.init(k) && e.inUse[a2.val(k) as int] != 0,
                in_ok(*strm, *inp),
                strm.avail_in <= strm0.avail_in,
                strm.avail_in == strm0.avail_in ==> e.nblock == e0.nblock,
                strm.next_out == strm0.next_out,
                strm.avail_out == strm0.avail_out,
                strm.total_out_lo32 == strm0.total_out_lo32,
                strm.total_out_hi32 == strm0.total_out_hi32,
                strm.state == strm0.state,
                strm.bzalloc == strm0.bzalloc,
                strm.bzfree == strm0.bzfree,
                strm.opaque == strm0.opaque,
                progress_in == BZ_FALSE || progress_in == BZ_TRUE,
            decreases strm.avail_in,
        {
            if e.nblock >= fld(&e.nblockMAX) {
                break;
            }
            if strm.avail_in == 0 {
                break;
            }
            if fld(&e.avail_in_expect) == 0 {
                break;
            }
            progress_in = BZ_TRUE;
            let p_in: *mut u8 = strm.next_in as *mut u8;
            let ghost idx: int = inp.n - strm.avail_in;
            assert(p_in@ == elem(inp.base, idx)@);
            let ch: u8 = *ptr_ref(p_in, Tracked(inp.m.tracked_borrow(idx)));
            add_char_to_block(e, ch, Tracked(&mut *a2));
            strm.next_in = strm.next_in.with_addr(strm.next_in.addr() + 1);
            strm.avail_in = strm.avail_in - 1;
            strm.total_in_lo32 = strm.total_in_lo32.wrapping_add(1);
            if strm.total_in_lo32 == 0 {
                strm.total_in_hi32 = strm.total_in_hi32.wrapping_add(1);
            }
            e.avail_in_expect = mk(fld(&e.avail_in_expect) - 1);
            assert((strm.next_in as *mut u8)@ == elem(inp.base, inp.n - strm.avail_in)@);
        }
    }
    progress_in
}

// ---------------------------------------------------------------------------
// copy_output_until_stop (bzlib.c:340-366)
// ---------------------------------------------------------------------------

/* C, bzlib.c:340-366
static
Bool copy_output_until_stop ( EState* s )
{
   Bool progress_out = False;

   while (True) {

      /*-- no output space? --*/
      if (s->strm->avail_out == 0) break;

      /*-- block done? --*/
      if (s->state_out_pos >= s->numZ) break;

      progress_out = True;
      *(s->strm->next_out) = s->zbits[s->state_out_pos];
      s->state_out_pos++;
      s->strm->avail_out--;
      s->strm->next_out++;
      s->strm->total_out_lo32++;
      if (s->strm->total_out_lo32 == 0) s->strm->total_out_hi32++;
   }

   return progress_out;
}
*/
#[verifier::loop_isolation(false)]
pub fn copy_output_until_stop(
    e: &mut EState,
    strm: &mut BzStream,
    Tracked(a2): Tracked<&Arr<u8>>,
    Tracked(out): Tracked<&mut Arr<u8>>,
) -> (progress_out: u8)
    requires
        out_ok(*old(e), *a2, old(e).nblock as int),
        ini(old(e).state_out_pos),
        0 <= val(old(e).state_out_pos) <= val(old(e).numZ),
        out_buf_ok(*old(strm), *old(out)),
    ensures
        *final(e) == (EState { state_out_pos: final(e).state_out_pos, ..*old(e) }),
        ini(final(e).state_out_pos),
        val(old(e).state_out_pos) <= val(final(e).state_out_pos) <= val(old(e).numZ),
        out_buf_ok(*final(strm), *final(out)),
        final(out).base == old(out).base,
        final(out).n == old(out).n,
        final(strm).avail_out <= old(strm).avail_out,
        forall|k: int|
            #![trigger final(out).m[k]]
            (old(out).n - old(strm).avail_out) <= k < (final(out).n - final(strm).avail_out)
                ==> final(out).init(k),
        forall|k: int|
            #![trigger final(out).m[k]]
            0 <= k < (old(out).n - old(strm).avail_out) ==> final(out).m[k] == old(out).m[k],
        final(strm).next_in == old(strm).next_in,
        final(strm).avail_in == old(strm).avail_in,
        final(strm).total_in_lo32 == old(strm).total_in_lo32,
        final(strm).total_in_hi32 == old(strm).total_in_hi32,
        final(strm).state == old(strm).state,
        final(strm).bzalloc == old(strm).bzalloc,
        final(strm).bzfree == old(strm).bzfree,
        final(strm).opaque == old(strm).opaque,
        progress_out == BZ_FALSE || progress_out == BZ_TRUE,
{
    let ghost e0 = *e;
    let ghost strm0 = *strm;
    let mut progress_out: u8 = BZ_FALSE;

    loop
        invariant
            *e == (EState { state_out_pos: e.state_out_pos, ..e0 }),
            ini(e.state_out_pos),
            val(e0.state_out_pos) <= val(e.state_out_pos) <= val(e0.numZ),
            out_buf_ok(*strm, *out),
            out.base == old(out).base,
            out.n == old(out).n,
            strm.avail_out <= strm0.avail_out,
            forall|k: int|
                #![trigger out.m[k]]
                (old(out).n - strm0.avail_out) <= k < (out.n - strm.avail_out) ==> out.init(k),
            forall|k: int|
                #![trigger out.m[k]]
                0 <= k < (old(out).n - strm0.avail_out) ==> out.m[k] == old(out).m[k],
            strm.next_in == strm0.next_in,
            strm.avail_in == strm0.avail_in,
            strm.total_in_lo32 == strm0.total_in_lo32,
            strm.total_in_hi32 == strm0.total_in_hi32,
            strm.state == strm0.state,
            strm.bzalloc == strm0.bzalloc,
            strm.bzfree == strm0.bzfree,
            strm.opaque == strm0.opaque,
            progress_out == BZ_FALSE || progress_out == BZ_TRUE,
        decreases strm.avail_out,
    {
        if strm.avail_out == 0 {
            break;
        }
        let pos: i32 = fld(&e.state_out_pos);
        if pos >= fld(&e.numZ) {
            break;
        }
        progress_out = BZ_TRUE;
        let zbits: *mut u8 = fld(&e.zbits);
        let pz: *mut u8 = zbits.with_addr(zbits.addr() + pos as usize);
        assert(pz@ == elem(a2.base, e.nblock as int + pos as int)@);
        let b: u8 = *ptr_ref(pz, Tracked(a2.m.tracked_borrow(e.nblock as int + pos as int)));

        let p_out: *mut u8 = strm.next_out as *mut u8;
        let ghost oidx: int = out.n - strm.avail_out;
        assert(p_out@ == elem(out.base, oidx)@);
        ptr_mut_write(p_out, Tracked(out.m.tracked_borrow_mut(oidx)), b);

        e.state_out_pos = mk(pos + 1);
        strm.avail_out = strm.avail_out - 1;
        strm.next_out = strm.next_out.with_addr(strm.next_out.addr() + 1);
        strm.total_out_lo32 = strm.total_out_lo32.wrapping_add(1);
        if strm.total_out_lo32 == 0 {
            strm.total_out_hi32 = strm.total_out_hi32.wrapping_add(1);
        }
        assert((strm.next_out as *mut u8)@ == elem(out.base, out.n - strm.avail_out)@);
    }

    progress_out
}

#[inline(always)]
fn or_bool(a: u8, b: u8) -> (r: u8)
    requires
        a == BZ_FALSE || a == BZ_TRUE,
        b == BZ_FALSE || b == BZ_TRUE,
    ensures
        r == BZ_FALSE || r == BZ_TRUE,
        r == BZ_TRUE <==> (a == BZ_TRUE || b == BZ_TRUE),
{
    assert(((a == 0u8 || a == 1u8) && (b == 0u8 || b == 1u8)) ==> ((a | b == 0u8 || a | b == 1u8)
        && ((a | b == 1u8) <==> (a == 1u8 || b == 1u8)))) by (bit_vector);
    a | b
}

// ---------------------------------------------------------------------------
// handle_compress (bzlib.c:370-410)
// ---------------------------------------------------------------------------

/* C, bzlib.c:370-410
static
Bool handle_compress ( bz_stream* strm )
{
   Bool progress_in  = False;
   Bool progress_out = False;
   EState* s = strm->state;
   
   while (True) {

      if (s->state == BZ_S_OUTPUT) {
         progress_out |= copy_output_until_stop ( s );
         if (s->state_out_pos < s->numZ) break;
         if (s->mode == BZ_M_FINISHING && 
             s->avail_in_expect == 0 &&
             isempty_RL(s)) break;
         prepare_new_block ( s );
         s->state = BZ_S_INPUT;
         if (s->mode == BZ_M_FLUSHING && 
             s->avail_in_expect == 0 &&
             isempty_RL(s)) break;
      }

      if (s->state == BZ_S_INPUT) {
         progress_in |= copy_input_until_stop ( s );
         if (s->mode != BZ_M_RUNNING && s->avail_in_expect == 0) {
            flush_RL ( s );
            BZ2_compressBlock ( s, (Bool)(s->mode == BZ_M_FINISHING) );
            s->state = BZ_S_OUTPUT;
         }
         else
         if (s->nblock >= s->nblockMAX) {
            BZ2_compressBlock ( s, False );
            s->state = BZ_S_OUTPUT;
         }
         else
         if (s->strm->avail_in == 0) {
            break;
         }
      }

   }

   return progress_in || progress_out;
}
*/
#[verifier::loop_isolation(false)]
pub fn handle_compress(
    strm: &mut BzStream,
    Ghost(strm_ptr): Ghost<*mut BzStream>,
    Tracked(perm): Tracked<&mut CompPerm>,
    Tracked(inp): Tracked<&Arr<u8>>,
    Tracked(out): Tracked<&mut Arr<u8>>,
) -> (progress: u8)
    requires
        comp_inv(strm_ptr, *old(perm)),
        val(old(perm).sp.value().mode) != BZ_M_IDLE,
        old(strm).state == old(perm).sp.ptr() as *mut c_void,
        in_ok(*old(strm), *inp),
        out_buf_ok(*old(strm), *old(out)),
    ensures
        comp_inv(strm_ptr, *final(perm)),
        final(perm).sp.ptr() == old(perm).sp.ptr(),
        val(final(perm).sp.value().mode) == val(old(perm).sp.value().mode),
        final(strm).state == old(strm).state,
        final(strm).bzalloc == old(strm).bzalloc,
        final(strm).bzfree == old(strm).bzfree,
        final(strm).opaque == old(strm).opaque,
        in_ok(*final(strm), *inp),
        out_buf_ok(*final(strm), *final(out)),
        final(out).base == old(out).base,
        final(out).n == old(out).n,
        final(strm).avail_out <= old(strm).avail_out,
        forall|k: int|
            #![trigger final(out).m[k]]
            (old(out).n - old(strm).avail_out) <= k < (final(out).n - final(strm).avail_out)
                ==> final(out).init(k),
        forall|k: int|
            #![trigger final(out).m[k]]
            0 <= k < (old(out).n - old(strm).avail_out) ==> final(out).m[k] == old(out).m[k],
        progress == BZ_FALSE || progress == BZ_TRUE,
{
    let mut progress_in: u8 = BZ_FALSE;
    let mut progress_out: u8 = BZ_FALSE;
    let s: *mut EState = strm.state as *mut EState;
    assert(s == perm.sp.ptr());
    let ghost mode0 = val(perm.sp.value().mode);

    loop
        invariant
            comp_inv(strm_ptr, *perm),
            perm.sp.ptr() == s,
            val(perm.sp.value().mode) == mode0,
            mode0 != BZ_M_IDLE,
            strm.state == s as *mut c_void,
            strm.bzalloc == old(strm).bzalloc,
            strm.bzfree == old(strm).bzfree,
            strm.opaque == old(strm).opaque,
            in_ok(*strm, *inp),
            out_buf_ok(*strm, *out),
            out.base == old(out).base,
            out.n == old(out).n,
            strm.avail_out <= old(strm).avail_out,
            forall|k: int|
                #![trigger out.m[k]]
                (old(out).n - old(strm).avail_out) <= k < (out.n - strm.avail_out) ==> out.init(k),
            forall|k: int|
                #![trigger out.m[k]]
                0 <= k < (old(out).n - old(strm).avail_out) ==> out.m[k] == old(out).m[k],
            progress_in == BZ_FALSE || progress_in == BZ_TRUE,
            progress_out == BZ_FALSE || progress_out == BZ_TRUE,
        decreases
            strm.avail_in,
            if val(perm.sp.value().state) == BZ_S_OUTPUT && val(perm.sp.value().mode)
                != BZ_M_RUNNING && val(perm.sp.value().avail_in_expect) == 0 && val(
                perm.sp.value().state_in_ch,
            ) == 256 {
                0int
            } else if val(perm.sp.value().state) == BZ_S_INPUT {
                2int
            } else {
                1int
            },
    {
        let ghost avail_in_top = strm.avail_in;

        if fld(&ptr_ref(s, Tracked(&perm.sp)).state) == BZ_S_OUTPUT {
            {
                let e: &mut EState = ptr_mut_ref(s, Tracked(&mut perm.sp));
                let p_out = copy_output_until_stop(
                    e,
                    strm,
                    Tracked(&perm.a2),
                    Tracked(&mut *out),
                );
                progress_out = or_bool(progress_out, p_out);
                if fld(&e.state_out_pos) < fld(&e.numZ) {
                    break;
                }
                if fld(&e.mode) == BZ_M_FINISHING && fld(&e.avail_in_expect) == 0 && isempty_RL(e)
                    != BZ_FALSE
                {
                    break;
                }
                prepare_new_block(e);
                e.state = mk(BZ_S_INPUT);
                if fld(&e.mode) == BZ_M_FLUSHING && fld(&e.avail_in_expect) == 0 && isempty_RL(e)
                    != BZ_FALSE
                {
                    break;
                }
            }
        }

        if fld(&ptr_ref(s, Tracked(&perm.sp)).state) == BZ_S_INPUT {
            let mut action_kind: i32 = 0; // 0 = break, 1 = flush+compress, 2 = compress_full
            let mut is_last: u8 = BZ_FALSE;
            {
                let e: &mut EState = ptr_mut_ref(s, Tracked(&mut perm.sp));
                let p_in = copy_input_until_stop(
                    e,
                    strm,
                    Tracked(&mut perm.a2),
                    Tracked(inp),
                );
                progress_in = or_bool(progress_in, p_in);
                if fld(&e.mode) != BZ_M_RUNNING && fld(&e.avail_in_expect) == 0 {
                    flush_RL(e, Tracked(&mut perm.a2));
                    is_last = if fld(&e.mode) == BZ_M_FINISHING {
                        BZ_TRUE
                    } else {
                        BZ_FALSE
                    };
                    action_kind = 1;
                } else if e.nblock >= fld(&e.nblockMAX) {
                    is_last = BZ_FALSE;
                    action_kind = 2;
                } else if strm.avail_in == 0 {
                    action_kind = 0;
                } else {
                    // Unreachable: copy_input_until_stop guarantees one of the above.
                    assert(false);
                }
            }

            if action_kind == 0 {
                break;
            } else {
                assert(cb_pre(perm.sp.value(), perm.a1, perm.a2, perm.ft));
                BZ2_compressBlock(
                    s,
                    is_last,
                    Tracked(&mut perm.sp),
                    Tracked(&mut perm.a1),
                    Tracked(&mut perm.a2),
                    Tracked(&mut perm.ft),
                );
                let e: &mut EState = ptr_mut_ref(s, Tracked(&mut perm.sp));
                e.state = mk(BZ_S_OUTPUT);
                if action_kind == 2 {
                    // If we entered from BZ_S_OUTPUT, prepare_new_block set nblock = 0,
                    // so reaching nblock >= nblockMAX consumed >= 1 input byte.
                    assert(strm.avail_in <= avail_in_top);
                }
            }
        }
    }

    if progress_in != BZ_FALSE || progress_out != BZ_FALSE {
        BZ_TRUE
    } else {
        BZ_FALSE
    }
}

// ---------------------------------------------------------------------------
// BZ2_bzCompressInit (bzlib.c:151-213)
// ---------------------------------------------------------------------------

/* C, bzlib.c:151-213
int BZ_API(BZ2_bzCompressInit) 
                    ( bz_stream* strm, 
                     int        blockSize100k,
                     int        verbosity,
                     int        workFactor )
{
   Int32   n;
   EState* s;

   if (!bz_config_ok()) return BZ_CONFIG_ERROR;

   if (strm == NULL || 
       blockSize100k < 1 || blockSize100k > 9 ||
       workFactor < 0 || workFactor > 250)
     return BZ_PARAM_ERROR;

   if (workFactor == 0) workFactor = 30;
   if (strm->bzalloc == NULL) strm->bzalloc = default_bzalloc;
   if (strm->bzfree == NULL) strm->bzfree = default_bzfree;

   s = BZALLOC( sizeof(EState) );
   if (s == NULL) return BZ_MEM_ERROR;
   s->strm = strm;

   s->arr1 = NULL;
   s->arr2 = NULL;
   s->ftab = NULL;

   n       = 100000 * blockSize100k;
   s->arr1 = BZALLOC( n                  * sizeof(UInt32) );
   s->arr2 = BZALLOC( (n+BZ_N_OVERSHOOT) * sizeof(UInt32) );
   s->ftab = BZALLOC( 65537              * sizeof(UInt32) );

   if (s->arr1 == NULL || s->arr2 == NULL || s->ftab == NULL) {
      if (s->arr1 != NULL) BZFREE(s->arr1);
      if (s->arr2 != NULL) BZFREE(s->arr2);
      if (s->ftab != NULL) BZFREE(s->ftab);
      if (s       != NULL) BZFREE(s);
      return BZ_MEM_ERROR;
   }

   s->blockNo           = 0;
   s->firstBlock        = True;
   s->state             = BZ_S_INPUT;
   s->mode              = BZ_M_RUNNING;
   s->combinedCRC       = 0;
   s->blockSize100k     = blockSize100k;
   s->nblockMAX         = 100000 * blockSize100k - 19;
   s->verbosity         = verbosity;
   s->workFactor        = workFactor;

   s->block             = (UChar*)s->arr2;
   s->mtfv              = (UInt16*)s->arr1;
   s->zbits             = NULL;
   s->ptr               = (UInt32*)s->arr1;

   strm->state          = s;
   strm->total_in_lo32  = 0;
   strm->total_in_hi32  = 0;
   strm->total_out_lo32 = 0;
   strm->total_out_hi32 = 0;
   init_RL ( s );
   prepare_new_block ( s );
   return BZ_OK;
}
*/
pub fn BZ2_bzCompressInit(
    strm: *mut BzStream,
    blockSize100k: i32,
    verbosity: i32,
    workFactor_in: i32,
    Tracked(strm_pt): Tracked<&mut Option<PointsTo<BzStream>>>,
) -> (res: (i32, Tracked<Option<CompPerm>>))
    requires
        strm.addr() != 0 ==> {
            &&& old(strm_pt).is_some()
            &&& old(strm_pt).unwrap().ptr() == strm
            &&& old(strm_pt).unwrap().is_init()
        },
    ensures
        strm.addr() != 0 ==> {
            &&& final(strm_pt).is_some()
            &&& final(strm_pt).unwrap().ptr() == strm
            &&& final(strm_pt).unwrap().is_init()
        },
        res.0 == BZ_OK || res.0 == BZ_PARAM_ERROR || res.0 == BZ_MEM_ERROR || res.0
            == BZ_CONFIG_ERROR,
        res.0 == BZ_OK ==> {
            &&& strm.addr() != 0
            &&& res.1@.is_some()
            &&& comp_inv(strm, res.1@.unwrap())
            &&& final(strm_pt).unwrap().value().state == res.1@.unwrap().sp.ptr() as *mut c_void
        },
        res.0 != BZ_OK ==> res.1@.is_none(),
{
    if bz_config_ok() == 0 {
        return (BZ_CONFIG_ERROR, Tracked(None));
    }

    if strm.addr() == 0 || blockSize100k < 1 || blockSize100k > 9 || workFactor_in < 0
        || workFactor_in > 250
    {
        return (BZ_PARAM_ERROR, Tracked(None));
    }

    let workFactor: i32 = if workFactor_in == 0 {
        30
    } else {
        workFactor_in
    };

    let strm_ref: &mut BzStream = ptr_mut_ref(strm, Tracked(strm_pt.tracked_borrow_mut()));

    if strm_ref.bzalloc.is_null() {
        strm_ref.bzalloc = AllocFn::default_alloc();
    }
    if strm_ref.bzfree.is_null() {
        strm_ref.bzfree = FreeFn::default_free();
    }

    let sz_e: usize = core::mem::size_of::<EState>();
    let al_e: usize = core::mem::align_of::<EState>();
    if sz_e == 0 || sz_e > i32::MAX as usize || al_e == 0 || 8 % al_e != 0 {
        return (BZ_CONFIG_ERROR, Tracked(None));
    }
    let (s_raw_ptr, Tracked(s_raw)) = call_bzalloc(
        strm_ref,
        sz_e as i32,
    );
    if s_raw_ptr.addr() == 0 {
        return (BZ_MEM_ERROR, Tracked(None));
    }

    let n: i32 = 100000 * blockSize100k;
    let sz_arr1: i32 = n * (core::mem::size_of::<u32>() as i32);
    let sz_arr2: i32 = (n + BZ_N_OVERSHOOT) * (core::mem::size_of::<u32>() as i32);
    let sz_ftab: i32 = 65537 * (core::mem::size_of::<u32>() as i32);

    let (arr1_raw_ptr, Tracked(raw_a1)) = call_bzalloc(strm_ref, sz_arr1);
    let (arr2_raw_ptr, Tracked(raw_a2)) = call_bzalloc(strm_ref, sz_arr2);
    let (ftab_raw_ptr, Tracked(raw_ft)) = call_bzalloc(strm_ref, sz_ftab);

    if arr1_raw_ptr.addr() == 0 || arr2_raw_ptr.addr() == 0 || ftab_raw_ptr.addr() == 0 {
        if arr1_raw_ptr.addr() != 0 {
            call_bzfree(strm_ref, arr1_raw_ptr, Tracked(raw_a1));
        }
        if arr2_raw_ptr.addr() != 0 {
            call_bzfree(strm_ref, arr2_raw_ptr, Tracked(raw_a2));
        }
        if ftab_raw_ptr.addr() != 0 {
            call_bzfree(strm_ref, ftab_raw_ptr, Tracked(raw_ft));
        }
        call_bzfree(strm_ref, s_raw_ptr, Tracked(s_raw));
        return (BZ_MEM_ERROR, Tracked(None));
    }

    let s: *mut EState = s_raw_ptr as *mut EState;
    let arr1: *mut u32 = arr1_raw_ptr as *mut u32;
    let arr2: *mut u32 = arr2_raw_ptr as *mut u32;
    let ftab: *mut u32 = ftab_raw_ptr as *mut u32;

    let tracked mut sp: PointsTo<EState>;
    let tracked a1: Arr<u32>;
    let tracked a2: Arr<u8>;
    let tracked ft: Arr<u32>;
    proof {
        assert((s_raw_ptr.addr() as int) % (al_e as int) == 0) by (nonlinear_arith)
            requires
                (s_raw_ptr.addr() as int) % 8 == 0,
                al_e > 0,
                8int % (al_e as int) == 0,
        ;
        sp = s_raw.into_typed::<EState>(s_raw_ptr.addr());
        lemma_align_u32(arr1.addr() as int);
        a1 = carve::<u32>(raw_a1, arr1, n as nat);
        lemma_align_u8(arr2_raw_ptr.addr() as int);
        a2 = carve::<u8>(raw_a2, arr2_raw_ptr, (4 * (n + 34)) as nat);
        lemma_align_u32(ftab.addr() as int);
        ft = carve::<u32>(raw_ft, ftab, 65537nat);
    }

    let init_state = EState {
        strm: mk(strm as *mut bz_stream),
        mode: mk(BZ_M_RUNNING),
        state: mk(BZ_S_INPUT),
        avail_in_expect: MaybeUninit::uninit(),
        arr1: mk(arr1),
        arr2: mk(arr2),
        ftab: mk(ftab),
        origPtr: MaybeUninit::uninit(),
        ptr: arr1,
        block: arr2 as *mut u8,
        mtfv: arr1 as *mut u16,
        zbits: mk(core::ptr::null_mut()),
        workFactor: mk(workFactor),
        state_in_ch: MaybeUninit::uninit(),
        state_in_len: MaybeUninit::uninit(),
        rNToGo: MaybeUninit::uninit(),
        rTPos: MaybeUninit::uninit(),
        nblock: 0,
        nblockMAX: mk(100000 * blockSize100k - 19),
        numZ: MaybeUninit::uninit(),
        state_out_pos: MaybeUninit::uninit(),
        nInUse: MaybeUninit::uninit(),
        inUse: [BZ_FALSE; 256],
        unseqToSeq: [MaybeUninit::uninit(); 256],
        bsBuff: MaybeUninit::uninit(),
        bsLive: MaybeUninit::uninit(),
        blockCRC: MaybeUninit::uninit(),
        combinedCRC: mk(0u32),
        verbosity: mk(verbosity),
        blockNo: mk(0u32),
        blockSize100k: blockSize100k,
        firstBlock: mk(BZ_TRUE),
        nMTF: MaybeUninit::uninit(),
        mtfFreq: [MaybeUninit::uninit(); BZ_MAX_ALPHA_SIZE],
        selector: [MaybeUninit::uninit(); BZ_MAX_SELECTORS],
        selectorMtf: [MaybeUninit::uninit(); BZ_MAX_SELECTORS],
        len: [[MaybeUninit::uninit(); BZ_MAX_ALPHA_SIZE]; BZ_N_GROUPS],
        code: [[MaybeUninit::uninit(); BZ_MAX_ALPHA_SIZE]; BZ_N_GROUPS],
        rfreq: [[MaybeUninit::uninit(); BZ_MAX_ALPHA_SIZE]; BZ_N_GROUPS],
        len_pack: [[MaybeUninit::uninit(); 4]; BZ_MAX_ALPHA_SIZE],
    };

    ptr_mut_write(s, Tracked(&mut sp), init_state);

    {
        let e: &mut EState = ptr_mut_ref(s, Tracked(&mut sp));
        init_RL(e);
        prepare_new_block(e);
    }

    strm_ref.state = s as *mut c_void;
    strm_ref.total_in_lo32 = 0;
    strm_ref.total_in_hi32 = 0;
    strm_ref.total_out_lo32 = 0;
    strm_ref.total_out_hi32 = 0;

    proof {
        assert(alias_ok(arr1, arr1 as *mut u16, n as int));
    }

    (BZ_OK, Tracked(Some(CompPerm { sp, a1, a2, ft })))
}

// ---------------------------------------------------------------------------
// BZ2_bzCompress (bzlib.c:414-472)
// ---------------------------------------------------------------------------

/* C, bzlib.c:414-472
int BZ_API(BZ2_bzCompress) ( bz_stream *strm, int action )
{
   Bool progress;
   EState* s;
   if (strm == NULL) return BZ_PARAM_ERROR;
   s = strm->state;
   if (s == NULL) return BZ_PARAM_ERROR;
   if (s->strm != strm) return BZ_PARAM_ERROR;

   preswitch:
   switch (s->mode) {

      case BZ_M_IDLE:
         return BZ_SEQUENCE_ERROR;

      case BZ_M_RUNNING:
         if (action == BZ_RUN) {
            progress = handle_compress ( strm );
            return progress ? BZ_RUN_OK : BZ_PARAM_ERROR;
         } 
         else
	 if (action == BZ_FLUSH) {
            s->avail_in_expect = strm->avail_in;
            s->mode = BZ_M_FLUSHING;
            goto preswitch;
         }
         else
         if (action == BZ_FINISH) {
            s->avail_in_expect = strm->avail_in;
            s->mode = BZ_M_FINISHING;
            goto preswitch;
         }
         else 
            return BZ_PARAM_ERROR;

      case BZ_M_FLUSHING:
         if (action != BZ_FLUSH) return BZ_SEQUENCE_ERROR;
         if (s->avail_in_expect != s->strm->avail_in) 
            return BZ_SEQUENCE_ERROR;
         progress = handle_compress ( strm );
         if (s->avail_in_expect > 0 || !isempty_RL(s) ||
             s->state_out_pos < s->numZ) return BZ_FLUSH_OK;
         s->mode = BZ_M_RUNNING;
         return BZ_RUN_OK;

      case BZ_M_FINISHING:
         if (action != BZ_FINISH) return BZ_SEQUENCE_ERROR;
         if (s->avail_in_expect != s->strm->avail_in) 
            return BZ_SEQUENCE_ERROR;
         progress = handle_compress ( strm );
         if (!progress) return BZ_SEQUENCE_ERROR;
         if (s->avail_in_expect > 0 || !isempty_RL(s) ||
             s->state_out_pos < s->numZ) return BZ_FINISH_OK;
         s->mode = BZ_M_IDLE;
         return BZ_STREAM_END;
   }
   return BZ_OK; /*--not reached--*/
}
*/
#[verifier::loop_isolation(false)]
pub fn BZ2_bzCompress(
    strm: *mut BzStream,
    action: i32,
    Tracked(strm_pt): Tracked<&mut Option<PointsTo<BzStream>>>,
    Tracked(perm_opt): Tracked<&mut Option<CompPerm>>,
    Tracked(inp): Tracked<&Arr<u8>>,
    Tracked(out): Tracked<&mut Arr<u8>>,
) -> (r: i32)
    requires
        strm.addr() != 0 ==> {
            &&& old(strm_pt).is_some()
            &&& old(strm_pt).unwrap().ptr() == strm
            &&& old(strm_pt).unwrap().is_init()
            &&& in_ok(old(strm_pt).unwrap().value(), *inp)
            &&& out_buf_ok(old(strm_pt).unwrap().value(), *old(out))
            &&& old(strm_pt).unwrap().value().state.addr() != 0 ==> {
                &&& old(perm_opt).is_some()
                &&& old(perm_opt).unwrap().sp.ptr() == old(strm_pt).unwrap().value().state as *mut EState
                &&& old(perm_opt).unwrap().sp.is_init()
                &&& ini(old(perm_opt).unwrap().sp.value().strm)
                &&& val(old(perm_opt).unwrap().sp.value().strm).addr() == strm.addr()
                    ==> comp_inv(strm, old(perm_opt).unwrap())
            }
        },
    ensures
        strm.addr() != 0 ==> {
            &&& final(strm_pt).is_some()
            &&& final(strm_pt).unwrap().ptr() == strm
            &&& final(strm_pt).unwrap().is_init()
            &&& in_ok(final(strm_pt).unwrap().value(), *inp)
            &&& out_buf_ok(final(strm_pt).unwrap().value(), *final(out))
            &&& final(strm_pt).unwrap().value().avail_out <= old(strm_pt).unwrap().value().avail_out
            &&& forall|k: int|
                #![trigger final(out).m[k]]
                (old(out).n - old(strm_pt).unwrap().value().avail_out) <= k < (
                    final(out).n - final(strm_pt).unwrap().value().avail_out
                ) ==> final(out).init(k)
            &&& forall|k: int|
                #![trigger final(out).m[k]]
                0 <= k < (old(out).n - old(strm_pt).unwrap().value().avail_out)
                    ==> final(out).m[k] == old(out).m[k]
            &&& final(strm_pt).unwrap().value().state == old(strm_pt).unwrap().value().state
            &&& final(strm_pt).unwrap().value().state.addr() != 0 ==> {
                &&& final(perm_opt).is_some()
                &&& final(perm_opt).unwrap().sp.ptr() == final(strm_pt).unwrap().value().state as *mut EState
                &&& final(perm_opt).unwrap().sp.is_init()
                &&& (old(perm_opt).is_some() && val(old(perm_opt).unwrap().sp.value().strm).addr() == strm.addr())
                    ==> comp_inv(strm, final(perm_opt).unwrap())
            }
        },
        final(out).base == old(out).base,
        final(out).n == old(out).n,
{
    if strm.addr() == 0 {
        return BZ_PARAM_ERROR;
    }

    let strm_ref: &mut BzStream = ptr_mut_ref(strm, Tracked(strm_pt.tracked_borrow_mut()));

    let s_void: *mut c_void = strm_ref.state;
    if s_void.addr() == 0 {
        return BZ_PARAM_ERROR;
    }
    let s: *mut EState = s_void as *mut EState;

    let tracked perm: &mut CompPerm = perm_opt.tracked_borrow_mut();
    if fld(&ptr_ref(s, Tracked(&perm.sp)).strm) != strm as *mut bz_stream {
        return BZ_PARAM_ERROR;
    }

    let ret: i32;
    loop
        invariant
            comp_inv(strm, *perm),
            perm.sp.ptr() == s,
            strm_ref.state == s as *mut c_void,
            in_ok(*strm_ref, *inp),
            out_buf_ok(*strm_ref, *out),
            out.base == old(out).base,
            out.n == old(out).n,
            strm_ref.avail_out <= old(strm_pt).unwrap().value().avail_out,
            forall|k: int|
                #![trigger out.m[k]]
                (old(out).n - old(strm_pt).unwrap().value().avail_out) <= k < (
                    out.n - strm_ref.avail_out
                ) ==> out.init(k),
            forall|k: int|
                #![trigger out.m[k]]
                0 <= k < (old(out).n - old(strm_pt).unwrap().value().avail_out)
                    ==> out.m[k] == old(out).m[k],
        decreases
            if val(perm.sp.value().mode) == BZ_M_RUNNING {
                1int
            } else {
                0int
            },
    {
        let mode: i32 = fld(&ptr_ref(s, Tracked(&perm.sp)).mode);
        if mode == BZ_M_IDLE {
            ret = BZ_SEQUENCE_ERROR;
            break;
        } else if mode == BZ_M_RUNNING {
            if action == BZ_RUN {
                let progress = handle_compress(
                    strm_ref,
                    Ghost(strm),
                    Tracked(&mut *perm),
                    Tracked(inp),
                    Tracked(&mut *out),
                );
                ret = if progress != BZ_FALSE {
                    BZ_RUN_OK
                } else {
                    BZ_PARAM_ERROR
                };
                break;
            } else if action == BZ_FLUSH {
                let e: &mut EState = ptr_mut_ref(s, Tracked(&mut perm.sp));
                e.avail_in_expect = mk(strm_ref.avail_in);
                e.mode = mk(BZ_M_FLUSHING);
                continue;
            } else if action == BZ_FINISH {
                let e: &mut EState = ptr_mut_ref(s, Tracked(&mut perm.sp));
                e.avail_in_expect = mk(strm_ref.avail_in);
                e.mode = mk(BZ_M_FINISHING);
                continue;
            } else {
                ret = BZ_PARAM_ERROR;
                break;
            }
        } else if mode == BZ_M_FLUSHING {
            if action != BZ_FLUSH {
                ret = BZ_SEQUENCE_ERROR;
                break;
            }
            if fld(&ptr_ref(s, Tracked(&perm.sp)).avail_in_expect) != strm_ref.avail_in {
                ret = BZ_SEQUENCE_ERROR;
                break;
            }
            let _progress = handle_compress(
                strm_ref,
                Ghost(strm),
                Tracked(&mut *perm),
                Tracked(inp),
                Tracked(&mut *out),
            );
            let e: &mut EState = ptr_mut_ref(s, Tracked(&mut perm.sp));
            if fld(&e.avail_in_expect) > 0 || isempty_RL(e) == BZ_FALSE || fld(&e.state_out_pos)
                < fld(&e.numZ)
            {
                ret = BZ_FLUSH_OK;
                break;
            }
            e.mode = mk(BZ_M_RUNNING);
            ret = BZ_RUN_OK;
            break;
        } else if mode == BZ_M_FINISHING {
            if action != BZ_FINISH {
                ret = BZ_SEQUENCE_ERROR;
                break;
            }
            if fld(&ptr_ref(s, Tracked(&perm.sp)).avail_in_expect) != strm_ref.avail_in {
                ret = BZ_SEQUENCE_ERROR;
                break;
            }
            let progress = handle_compress(
                strm_ref,
                Ghost(strm),
                Tracked(&mut *perm),
                Tracked(inp),
                Tracked(&mut *out),
            );
            if progress == BZ_FALSE {
                ret = BZ_SEQUENCE_ERROR;
                break;
            }
            let e: &mut EState = ptr_mut_ref(s, Tracked(&mut perm.sp));
            if fld(&e.avail_in_expect) > 0 || isempty_RL(e) == BZ_FALSE || fld(&e.state_out_pos)
                < fld(&e.numZ)
            {
                ret = BZ_FINISH_OK;
                break;
            }
            e.mode = mk(BZ_M_IDLE);
            ret = BZ_STREAM_END;
            break;
        } else {
            // Unreachable under comp_inv.
            ret = BZ_OK;
            break;
        }
    }

    ret
}

// ---------------------------------------------------------------------------
// BZ2_bzCompressEnd (bzlib.c:476-492)
// ---------------------------------------------------------------------------

/* C, bzlib.c:476-492
int BZ_API(BZ2_bzCompressEnd)  ( bz_stream *strm )
{
   EState* s;
   if (strm == NULL) return BZ_PARAM_ERROR;
   s = strm->state;
   if (s == NULL) return BZ_PARAM_ERROR;
   if (s->strm != strm) return BZ_PARAM_ERROR;

   if (s->arr1 != NULL) BZFREE(s->arr1);
   if (s->arr2 != NULL) BZFREE(s->arr2);
   if (s->ftab != NULL) BZFREE(s->ftab);
   BZFREE(strm->state);

   strm->state = NULL;   

   return BZ_OK;
}
*/
pub fn BZ2_bzCompressEnd(
    strm: *mut BzStream,
    Tracked(strm_pt): Tracked<&mut Option<PointsTo<BzStream>>>,
    Tracked(perm_opt): Tracked<&mut Option<CompPerm>>,
) -> (r: i32)
    requires
        strm.addr() != 0 ==> {
            &&& old(strm_pt).is_some()
            &&& old(strm_pt).unwrap().ptr() == strm
            &&& old(strm_pt).unwrap().is_init()
            &&& old(strm_pt).unwrap().value().state.addr() != 0 ==> {
                &&& old(perm_opt).is_some()
                &&& old(perm_opt).unwrap().sp.ptr() == old(strm_pt).unwrap().value().state as *mut EState
                &&& old(perm_opt).unwrap().sp.is_init()
                &&& ini(old(perm_opt).unwrap().sp.value().strm)
                &&& val(old(perm_opt).unwrap().sp.value().strm).addr() == strm.addr()
                    ==> comp_inv(strm, old(perm_opt).unwrap())
            }
        },
    ensures
        strm.addr() != 0 ==> {
            &&& final(strm_pt).is_some()
            &&& final(strm_pt).unwrap().ptr() == strm
            &&& final(strm_pt).unwrap().is_init()
        },
        r == BZ_OK || r == BZ_PARAM_ERROR,
        r == BZ_OK ==> {
            &&& strm.addr() != 0
            &&& final(strm_pt).unwrap().value().state.addr() == 0
            &&& final(perm_opt).is_none()
        },
{
    if strm.addr() == 0 {
        return BZ_PARAM_ERROR;
    }

    let strm_ref: &mut BzStream = ptr_mut_ref(strm, Tracked(strm_pt.tracked_borrow_mut()));

    let s_void: *mut c_void = strm_ref.state;
    if s_void.addr() == 0 {
        return BZ_PARAM_ERROR;
    }
    let s: *mut EState = s_void as *mut EState;

    if fld(&ptr_ref(s, Tracked(&perm_opt.tracked_borrow().sp)).strm) != strm as *mut bz_stream {
        return BZ_PARAM_ERROR;
    }

    let tracked perm = perm_opt.tracked_take();
    let arr1: *mut u32;
    let arr2: *mut u32;
    let ftab: *mut u32;
    {
        let e: &EState = ptr_ref(s, Tracked(&perm.sp));
        arr1 = fld(&e.arr1);
        arr2 = fld(&e.arr2);
        ftab = fld(&e.ftab);
    }

    let tracked CompPerm { mut sp, a1, a2, ft } = perm;
    let tracked raw_a1 = uncarve(a1);
    let tracked raw_a2 = uncarve(a2);
    let tracked raw_ft = uncarve(ft);
    let tracked raw_s: PointsToRaw;
    proof {
        sp.leak_contents();
        raw_s = sp.into_raw();
    }

    if arr1.addr() != 0 {
        call_bzfree(strm_ref, arr1 as *mut u8, Tracked(raw_a1));
    }
    if arr2.addr() != 0 {
        call_bzfree(strm_ref, arr2 as *mut u8, Tracked(raw_a2));
    }
    if ftab.addr() != 0 {
        call_bzfree(strm_ref, ftab as *mut u8, Tracked(raw_ft));
    }
    call_bzfree(strm_ref, s_void as *mut u8, Tracked(raw_s));

    strm_ref.state = core::ptr::null_mut();

    BZ_OK
}

} // verus!
