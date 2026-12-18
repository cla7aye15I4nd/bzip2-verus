// arr1 used as two element types (bzlib.c: s->ptr = (UInt32*)s->arr1 and
// s->mtfv = (UInt16*)s->arr1). The u32 cells [k, n) are still `ptr` cells;
// the bytes of the cells [0, k) are the u16 cells [0, 2k) of `mtfv`. A u32
// cell becomes two u16 cells only when it is dead (`retype`), so a u16 write
// can never clobber a `ptr` entry that is still to be read.
use crate::arr::*;
use vstd::layout::*;
use vstd::prelude::*;
use vstd::raw_ptr::*;

verus! {

broadcast use {vstd::raw_ptr::group_raw_ptr_axioms, vstd::layout::layout_of_primitives};

/// An even address is aligned for u16 (vstd gives the size of u16, 2, and
/// that an alignment is a power of 2 dividing the size).
pub proof fn lemma_align_u16(x: int)
    requires
        x % 2 == 0,
    ensures
        x % (align_of::<u16>() as int) == 0,
{
    broadcast use {vstd::layout::align_properties, vstd::layout::align_nonzero};

    let a = align_of::<u16>() as int;
    assert(2int % a == 0 && a > 0);
    assert(a == 1 || a == 2) by (nonlinear_arith)
        requires
            2int % a == 0,
            a > 0,
    ;
}

/// The u32 cells [k, n) of `ptr` are held; [k, nb) are initialized, with values below nb.
pub open spec fn hi_ok(m: Map<int, PointsTo<u32>>, ptr: *mut u32, k: int, nb: int, n: int) -> bool {
    &&& forall|c: int|
        #![trigger m.dom().contains(c)]
        #![trigger m[c]]
        k <= c < n ==> m.dom().contains(c) && m[c].ptr() == elem(ptr, c)
    &&& forall|c: int| #![trigger m[c]] k <= c < nb ==> m[c].is_init() && (m[c].value() as int) < nb
}

/// `ptr` and `mtfv` are the same address with the same provenance; the
/// allocation holds n u32 cells.
pub open spec fn alias_ok(ptr: *mut u32, mtfv: *mut u16, n: int) -> bool {
    &&& ptr.addr() as int % 4 == 0
    &&& ptr.addr() + n * 4 <= usize::MAX + 1
    &&& ptr@.metadata == ()
    &&& mtfv@.addr == ptr@.addr
    &&& mtfv@.provenance == ptr@.provenance
    &&& mtfv@.metadata == ()
}

/// What is left of arr1 after generateMTFValues: the u16 cells and the u32 cells.
pub tracked struct Arr1 {
    pub tracked lo: Arr<u16>,
    pub tracked hi: Map<int, PointsTo<u32>>,
}

/// No u16 cell of `mtfv` yet.
pub proof fn no_u16_cell(ptr: *mut u32, mtfv: *mut u16, n: int) -> (tracked lo: Arr<u16>)
    requires
        alias_ok(ptr, mtfv, n),
    ensures
        lo.wf(),
        lo.base == mtfv,
        lo.n == 0,
{
    assert(mtfv.addr() as int % 2 == 0) by (nonlinear_arith)
        requires
            mtfv.addr() as int % 4 == 0,
    ;
    lemma_align_u16(mtfv.addr() as int);
    Arr { m: Map::tracked_empty(), base: mtfv, n: 0 }
}

/// The u32 cell i is dead: its bytes become the u16 cells 2i and 2i+1.
pub proof fn retype(
    tracked hi: &mut Map<int, PointsTo<u32>>,
    tracked lo: &mut Arr<u16>,
    ptr: *mut u32,
    mtfv: *mut u16,
    i: int,
    nb: int,
    n: int,
)
    requires
        0 <= i < n,
        alias_ok(ptr, mtfv, n),
        hi_ok(*old(hi), ptr, i, nb, n),
        old(lo).wf(),
        old(lo).base == mtfv,
        old(lo).n == 2 * i,
    ensures
        hi_ok(*final(hi), ptr, i + 1, nb, n),
        final(lo).wf(),
        final(lo).base == mtfv,
        final(lo).n == 2 * i + 2,
        forall|c: int| 0 <= c < 2 * i ==> #[trigger] final(lo).m[c] == old(lo).m[c],
{
    let tracked mut pt = hi.tracked_remove(i);
    pt.leak_contents();
    let tracked raw = pt.into_raw();
    let a: int = ptr.addr() + i * 4;
    let tracked (r0, r1) = raw.split(Set::range(a, a + 2));
    assert(r1.dom() =~= Set::range(a + 2, a + 4));
    assert(a % 2 == 0 && (a + 2) % 2 == 0) by (nonlinear_arith)
        requires
            a == ptr.addr() + i * 4,
            ptr.addr() as int % 4 == 0,
    ;
    lemma_align_u16(a);
    lemma_align_u16(a + 2);
    let tracked c0 = r0.into_typed::<u16>(a as usize);
    let tracked c1 = r1.into_typed::<u16>((a + 2) as usize);
    lo.m.tracked_insert(2 * i, c0);
    lo.m.tracked_insert(2 * i + 1, c1);
    lo.n = (2 * i + 2) as nat;
}

/// An address that is a multiple of 4 is aligned for u32.
pub proof fn lemma_align_u32(x: int)
    requires
        x % 4 == 0,
    ensures
        x % (align_of::<u32>() as int) == 0,
{
    broadcast use {vstd::layout::align_properties, vstd::layout::align_nonzero};

    let a = align_of::<u32>() as int;
    assert(4int % a == 0 && a > 0);
    assert(a == 1 || a == 2 || a == 4) by (nonlinear_arith)
        requires
            4int % a == 0,
            a > 0,
    ;
    assert(x % a == 0) by (nonlinear_arith)
        requires
            x % 4 == 0,
            a == 1 || a == 2 || a == 4,
    ;
}

/// arr1 as n u32 cells again, after generateMTFValues and sendMTFValues:
/// the bytes of the u16 cells [0, 2k) become the u32 cells [0, k) (their
/// values die, as they do in C when the next block's ptr is written), and
/// the u32 cells [k, n) are kept. Ghost only.
pub proof fn unretype(
    tracked lo: Arr<u16>,
    tracked hi: Map<int, PointsTo<u32>>,
    ptr: *mut u32,
    mtfv: *mut u16,
    k: int,
    n: int,
) -> (tracked a: Arr<u32>)
    requires
        0 <= k <= n,
        alias_ok(ptr, mtfv, n),
        lo.wf(),
        lo.base == mtfv,
        lo.n == 2 * k,
        forall|c: int|
            #![trigger hi.dom().contains(c)]
            #![trigger hi[c]]
            k <= c < n ==> hi.dom().contains(c) && hi[c].ptr() == elem(ptr, c),
    ensures
        a.wf(),
        a.base == ptr,
        a.n == n,
    decreases k,
{
    if k == 0 {
        lemma_align_u32(ptr.addr() as int);
        Arr { m: hi, base: ptr, n: n as nat }
    } else {
        let tracked mut lo = lo;
        let tracked mut hi = hi;
        let tracked mut c1 = lo.m.tracked_remove(2 * k - 1);
        let tracked mut c0 = lo.m.tracked_remove(2 * k - 2);
        c0.leak_contents();
        c1.leak_contents();
        let tracked r0 = c0.into_raw();
        let tracked r1 = c1.into_raw();
        let a: int = ptr.addr() + (k - 1) * 4;
        assert(mtfv.addr() + (2 * k - 2) * 2 == a);
        assert(mtfv.addr() + (2 * k - 1) * 2 == a + 2);
        let tracked r = r0.join(r1);
        assert(r.dom() =~= Set::range(a, a + 4));
        assert(a % 4 == 0) by (nonlinear_arith)
            requires
                a == ptr.addr() + (k - 1) * 4,
                ptr.addr() as int % 4 == 0,
        ;
        lemma_align_u32(a);
        let tracked pt = r.into_typed::<u32>(a as usize);
        assert(pt.ptr()@ == elem(ptr, k - 1)@);
        hi.tracked_insert(k - 1, pt);
        let tracked lo2 = Arr { m: lo.m, base: mtfv, n: (2 * k - 2) as nat };
        unretype(lo2, hi, ptr, mtfv, k - 1, n)
    }
}

/// C: `v = ptr[i];` on a u32 cell still held.
#[inline(always)]
pub fn rd_hi(ptr: *mut u32, i: usize, Tracked(m): Tracked<&Map<int, PointsTo<u32>>>) -> (v: u32)
    requires
        m.dom().contains(i as int),
        m[i as int].ptr() == elem(ptr, i as int),
        m[i as int].is_init(),
        ptr.addr() + i * 4 <= usize::MAX,
    ensures
        v == m[i as int].value(),
{
    let q = ptr.with_addr(ptr.addr() + i * 4);
    *ptr_ref(q, Tracked(m.tracked_borrow(i as int)))
}

} // verus!
