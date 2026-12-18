// The bit writer of compress.c (lines 32-97 of build/compress/src, the patched
// tree): BZ2_bsInitWrite, bsFinishWrite, the macro bsNEEDW, bsW, bsPutUInt32
// and bsPutUChar, translated statement by statement. The C is in the
// comments, with file:line, above the Rust that translates it.
//
// `s->zbits` points into arr2, at `&arr2[nb]` (compress.c:619, nb = nblock).
// The permission is the whole `Arr<u8>` of arr2; `zbits[k]` is its cell
// `nb + k` (`wr_z`). The helpers take the `&mut EState` that the C pointer
// `s` points to (the caller made it with `ptr_mut_ref`).
use crate::arr::{elem, Arr};
use crate::estate::*;
use core::mem::MaybeUninit;
use vstd::prelude::*;
use vstd::raw_ptr::*;
use vstd::std_specs::maybe_uninit::MaybeUninitAdditionalSpecFns;

verus! {

broadcast use {vstd::raw_ptr::group_raw_ptr_axioms, vstd::layout::layout_of_primitives};

// ---------------------------------------------------------------------------
// Access to fields that may be uninitialized
// ---------------------------------------------------------------------------

/// C: reading a scalar field that may be uninitialized (rejected unless written).
#[inline(always)]
pub fn fld<T: Copy>(a: &MaybeUninit<T>) -> (r: T)
    requires
        ini(*a),
    ensures
        r == val(*a),
{
    unsafe { a.assume_init() }
}

/// C: `a[i]` of an array field that may be uninitialized.
#[inline(always)]
pub fn at<T: Copy, const N: usize>(a: &[MaybeUninit<T>; N], i: usize) -> (r: T)
    requires
        i < N,
        ini(a[i as int]),
    ensures
        r == val(a[i as int]),
{
    unsafe { a[i].assume_init() }
}

/// C: `x = v;` on a field that may be uninitialized.
#[inline(always)]
pub fn mk<T>(v: T) -> (r: MaybeUninit<T>)
    ensures
        ini(r),
        val(r) == v,
{
    MaybeUninit::new(v)
}

/// C: `zbits[i] = v;` where `zbits == &arr2[nb]` and `a` is arr2.
#[inline(always)]
pub fn wr_z(z: *mut u8, Ghost(nb): Ghost<int>, i: usize, v: u8, Tracked(a): Tracked<&mut Arr<u8>>)
    requires
        old(a).wf(),
        0 <= nb,
        nb + i < old(a).n,
        z == elem(old(a).base, nb),
    ensures
        final(a).wf(),
        final(a).base == old(a).base,
        final(a).n == old(a).n,
        final(a).m == old(a).m.insert(nb + i, final(a).m[nb + i]),
        final(a).init(nb + i),
        final(a).val(nb + i) == v,
{
    let q = z.with_addr(z.addr() + i);
    assert(q@ == elem(a.base, nb + i)@);
    ptr_mut_write(q, Tracked(a.m.tracked_borrow_mut(nb + i)), v);
}

// ---------------------------------------------------------------------------
// The state of the bit writer
// ---------------------------------------------------------------------------

/// The output so far: `zbits == &arr2[nb]`, and `zbits[0 .. numZ)` are
/// written cells of arr2.
pub open spec fn out_ok(e: EState, z: Arr<u8>, nb: int) -> bool {
    &&& z.wf()
    &&& 0 <= nb <= z.n
    &&& z.n <= 0x1000_0000
    &&& ini(e.zbits)
    &&& val(e.zbits) == elem(z.base, nb)
    &&& ini(e.numZ)
    &&& 0 <= val(e.numZ)
    &&& nb + val(e.numZ) <= z.n
    &&& forall|k: int| #![trigger z.m[k]] nb <= k < nb + val(e.numZ) ==> z.init(k)
}

/// Between two calls of bsW: at most 31 bits wait in bsBuff, and they fit
/// in arr2 after the bytes already written.
pub open spec fn bw(e: EState, z: Arr<u8>, nb: int) -> bool {
    &&& out_ok(e, z, nb)
    &&& ini(e.bsLive)
    &&& ini(e.bsBuff)
    &&& 0 <= val(e.bsLive) <= 31
    &&& 8 * (nb + val(e.numZ)) + val(e.bsLive) <= 8 * z.n
}

/// Bits written so far, in zbits and in bsBuff.
pub open spec fn bits(e: EState) -> int {
    8 * val(e.numZ) + val(e.bsLive)
}

/// Bits that still fit in arr2.
pub open spec fn room(e: EState, z: Arr<u8>, nb: int) -> int {
    8 * (z.n - nb) - bits(e)
}

/// Only the fields of the bit writer differ.
pub open spec fn only_bits(a: EState, b: EState) -> bool {
    b == EState { numZ: b.numZ, bsBuff: b.bsBuff, bsLive: b.bsLive, ..a }
}

/// arr2 is the same allocation, and its cells below nb (the block) are unchanged.
pub open spec fn same_below(z0: Arr<u8>, z: Arr<u8>, nb: int) -> bool {
    &&& z.base == z0.base
    &&& z.n == z0.n
    &&& forall|k: int| #![trigger z.m[k]] 0 <= k < nb ==> z.m[k] == z0.m[k]
}

// ---------------------------------------------------------------------------
// The translation
// ---------------------------------------------------------------------------

/* C, compress.c:36-41
/*---------------------------------------------------*/
void BZ2_bsInitWrite ( EState* s )
{
   s->bsLive = 0;
   s->bsBuff = 0;
}
*/
pub fn BZ2_bsInitWrite(s: &mut EState)
    ensures
        *final(s) == (EState { bsLive: final(s).bsLive, bsBuff: final(s).bsBuff, ..*old(s) }),
        ini(final(s).bsLive),
        val(final(s).bsLive) == 0,
        ini(final(s).bsBuff),
        val(final(s).bsBuff) == 0,
{
    s.bsLive = mk(0);
    s.bsBuff = mk(0);
}

/* C, compress.c:44-47
/*---------------------------------------------------*/
static
void bsFinishWrite ( EState* s )
{
*/
pub fn bsFinishWrite(s: &mut EState, Tracked(z): Tracked<&mut Arr<u8>>, Ghost(nb): Ghost<int>)
    requires
        bw(*old(s), *old(z), nb),
    ensures
        out_ok(*final(s), *final(z), nb),
        ini(final(s).bsLive),
        -8 < val(final(s).bsLive) <= 0,
        only_bits(*old(s), *final(s)),
        same_below(*old(z), *final(z), nb),
{
    let ghost s0 = *s;
    let ghost z0 = *z;
    /* C, compress.c:48
   while (s->bsLive > 0) {
    */
    while fld(&s.bsLive) > 0
        invariant
            out_ok(*s, *z, nb),
            ini(s.bsLive),
            ini(s.bsBuff),
            -8 < val(s.bsLive) <= 31,
            8 * (nb + val(s.numZ)) + val(s.bsLive) <= 8 * z.n,
            only_bits(s0, *s),
            same_below(z0, *z, nb),
        decreases val(s.bsLive) + 8,
    {
        /* C, compress.c:49-52
      s->zbits[s->numZ] = (UChar)(s->bsBuff >> 24);
      s->numZ++;
      s->bsBuff <<= 8;
      s->bsLive -= 8;
        */
        let buf: u32 = fld(&s.bsBuff);
        let b: u32 = buf >> 24u32;
        assert(b <= 255) by (bit_vector)
            requires
                b == buf >> 24u32,
        ;
        wr_z(fld(&s.zbits), Ghost(nb), fld(&s.numZ) as usize, b as u8, Tracked(&mut *z));
        s.numZ = mk(fld(&s.numZ) + 1);
        s.bsBuff = mk(fld(&s.bsBuff) << 8u32);
        s.bsLive = mk(fld(&s.bsLive) - 8);
    }
    /* C, compress.c:53-54
   }
}
    */
}

/* C, compress.c:70-74
/*---------------------------------------------------*/
static
__inline__
void bsW ( EState* s, Int32 n, UInt32 v )
{
*/
pub fn bsW(s: &mut EState, Tracked(z): Tracked<&mut Arr<u8>>, Ghost(nb): Ghost<int>, n: i32, v: u32)
    requires
        bw(*old(s), *old(z), nb),
        1 <= n <= 24,
        n <= room(*old(s), *old(z), nb),
    ensures
        bw(*final(s), *final(z), nb),
        bits(*final(s)) == bits(*old(s)) + n,
        only_bits(*old(s), *final(s)),
        same_below(*old(z), *final(z), nb),
{
    let ghost s0 = *s;
    let ghost z0 = *z;
    /* C, compress.c:75, the macro bsNEEDW of compress.c:58-67
   bsNEEDW ( n );

#define bsNEEDW(nz)                           \
{                                             \
   while (s->bsLive >= 8) {                   \
      s->zbits[s->numZ]                       \
         = (UChar)(s->bsBuff >> 24);          \
      s->numZ++;                              \
      s->bsBuff <<= 8;                        \
      s->bsLive -= 8;                         \
   }                                          \
}
    */
    while fld(&s.bsLive) >= 8
        invariant
            bw(*s, *z, nb),
            bits(*s) == bits(s0),
            only_bits(s0, *s),
            same_below(z0, *z, nb),
        decreases val(s.bsLive),
    {
        let buf: u32 = fld(&s.bsBuff);
        let b: u32 = buf >> 24u32;
        assert(b <= 255) by (bit_vector)
            requires
                b == buf >> 24u32,
        ;
        wr_z(fld(&s.zbits), Ghost(nb), fld(&s.numZ) as usize, b as u8, Tracked(&mut *z));
        s.numZ = mk(fld(&s.numZ) + 1);
        s.bsBuff = mk(fld(&s.bsBuff) << 8u32);
        s.bsLive = mk(fld(&s.bsLive) - 8);
    }
    /* C, compress.c:76-78
   s->bsBuff |= (v << (32 - s->bsLive - n));
   s->bsLive += n;
}
    */
    let sh: i32 = 32 - fld(&s.bsLive) - n;
    // C: a shift count outside [0, 32) is undefined
    assert(0 <= sh < 32);
    s.bsBuff = mk(fld(&s.bsBuff) | (v << (sh as u32)));
    s.bsLive = mk(fld(&s.bsLive) + n);
}

/* C, compress.c:81-89
/*---------------------------------------------------*/
static
void bsPutUInt32 ( EState* s, UInt32 u )
{
   bsW ( s, 8, (u >> 24) & 0xffL );
   bsW ( s, 8, (u >> 16) & 0xffL );
   bsW ( s, 8, (u >>  8) & 0xffL );
   bsW ( s, 8,  u        & 0xffL );
}
*/
// `x & 0xffL` is computed in long (i64), then converted to the UInt32 parameter.
pub fn bsPutUInt32(s: &mut EState, Tracked(z): Tracked<&mut Arr<u8>>, Ghost(nb): Ghost<int>, u: u32)
    requires
        bw(*old(s), *old(z), nb),
        32 <= room(*old(s), *old(z), nb),
    ensures
        bw(*final(s), *final(z), nb),
        bits(*final(s)) == bits(*old(s)) + 32,
        only_bits(*old(s), *final(s)),
        same_below(*old(z), *final(z), nb),
{
    bsW(s, Tracked(&mut *z), Ghost(nb), 8, (((u >> 24u32) as i64) & 0xff_i64) as u32);
    bsW(s, Tracked(&mut *z), Ghost(nb), 8, (((u >> 16u32) as i64) & 0xff_i64) as u32);
    bsW(s, Tracked(&mut *z), Ghost(nb), 8, (((u >> 8u32) as i64) & 0xff_i64) as u32);
    bsW(s, Tracked(&mut *z), Ghost(nb), 8, ((u as i64) & 0xff_i64) as u32);
}

/* C, compress.c:92-97
/*---------------------------------------------------*/
static
void bsPutUChar ( EState* s, UChar c )
{
   bsW( s, 8, (UInt32)c );
}
*/
pub fn bsPutUChar(s: &mut EState, Tracked(z): Tracked<&mut Arr<u8>>, Ghost(nb): Ghost<int>, c: u8)
    requires
        bw(*old(s), *old(z), nb),
        8 <= room(*old(s), *old(z), nb),
    ensures
        bw(*final(s), *final(z), nb),
        bits(*final(s)) == bits(*old(s)) + 8,
        only_bits(*old(s), *final(s)),
        same_below(*old(z), *final(z), nb),
{
    bsW(s, Tracked(&mut *z), Ghost(nb), 8, c as u32);
}

} // verus!
