// Memory retyping helpers for blocksort.c:
// - fallbackSort: eclass8 = (UChar*)eclass (arr2 bytes [0, 4*nb) <-> nb u32 cells)
// - BZ2_blockSort: quadrant = (UInt16*)(&block[off]) (arr2 bytes [off, off+2*qlen) <-> qlen u16 cells)
// All ghost/proof code; no assume, no external_body.
use crate::arr::*;
use vstd::layout::*;
use vstd::prelude::*;
use vstd::raw_ptr::*;

verus! {

broadcast use {vstd::raw_ptr::group_raw_ptr_axioms, vstd::layout::layout_of_primitives};

/// A multiple of 4 is aligned for u32.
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

/// An even address is aligned for u16.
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
    assert(x % a == 0) by (nonlinear_arith)
        requires
            x % 2 == 0,
            a == 1 || a == 2,
    ;
}

pub proof fn lemma_align_u8(x: int)
    ensures
        x % (align_of::<u8>() as int) == 0,
{
    broadcast use vstd::layout::align_of_u8;
}

/// eclass8 and eclass are the same address with the same provenance.
pub open spec fn alias_ok(eclass8: *mut u8, eclass: *mut u32, nb: int) -> bool {
    &&& eclass8 == eclass as *mut u8
    &&& eclass@.metadata == ()
    &&& eclass.addr() as int % 4 == 0
    &&& eclass.addr() + 4 * nb <= usize::MAX + 1
}

/// The byte cells [lo, hi) of m are there, at their address in the array base.
pub open spec fn bytes_at(m: Map<int, PointsTo<u8>>, base: *mut u8, lo: int, hi: int) -> bool {
    forall|k: int|
        #![trigger m.dom().contains(k)]
        #![trigger m[k]]
        lo <= k < hi ==> m.dom().contains(k) && m[k].ptr() == elem(base, k)
}

/// The dead bytes [0, 4*nb) of eclass8 become the nb uninitialized u32 cells of eclass.
pub proof fn bytes_to_words(
    tracked m: &mut Map<int, PointsTo<u8>>,
    eclass8: *mut u8,
    eclass: *mut u32,
    nb: nat,
) -> (tracked w: Arr<u32>)
    requires
        alias_ok(eclass8, eclass, nb as int),
        bytes_at(*old(m), eclass8, 0, (4 * nb) as int),
    ensures
        w.wf(),
        w.base == eclass,
        w.n == nb,
        forall|k: int| 0 <= k < 4 * nb ==> !(#[trigger] final(m).dom().contains(k)),
        forall|k: int|
            !(0 <= k < 4 * nb) ==> (#[trigger] final(m).dom().contains(k) == old(m).dom().contains(k)),
        forall|k: int| !(0 <= k < 4 * nb) ==> #[trigger] final(m)[k] == old(m)[k],
    decreases nb,
{
    if nb == 0 {
        lemma_align_u32(eclass.addr() as int);
        Arr { m: Map::tracked_empty(), base: eclass, n: 0 }
    } else {
        let i = nb - 1;
        let tracked mut w = bytes_to_words(m, eclass8, eclass, i as nat);
        let a: int = eclass.addr() + 4 * i;
        let tracked mut p0 = m.tracked_remove(4 * i);
        let tracked mut p1 = m.tracked_remove(4 * i + 1);
        let tracked mut p2 = m.tracked_remove(4 * i + 2);
        let tracked mut p3 = m.tracked_remove(4 * i + 3);
        p0.leak_contents();
        p1.leak_contents();
        p2.leak_contents();
        p3.leak_contents();
        let tracked r = p0.into_raw().join(p1.into_raw()).join(p2.into_raw()).join(p3.into_raw());
        assert(r.dom() =~= Set::range(a, a + 4));
        lemma_align_u32(a);
        let tracked pt = r.into_typed::<u32>(a as usize);
        w.m.tracked_insert(i as int, pt);
        Arr { m: w.m, base: eclass, n: nb }
    }
}

/// The dead u32 cells [0, nb) of eclass become the uninitialized bytes [0, 4*nb) of eclass8.
pub proof fn words_to_bytes(
    tracked w: Arr<u32>,
    tracked m: &mut Map<int, PointsTo<u8>>,
    eclass8: *mut u8,
    eclass: *mut u32,
)
    requires
        w.wf(),
        w.base == eclass,
        alias_ok(eclass8, eclass, w.n as int),
        forall|k: int| 0 <= k < 4 * w.n ==> !(#[trigger] old(m).dom().contains(k)),
    ensures
        bytes_at(*final(m), eclass8, 0, (4 * w.n) as int),
        forall|k: int| 0 <= k < 4 * w.n ==> !(#[trigger] final(m)[k]).is_init(),
        forall|k: int|
            !(0 <= k < 4 * w.n) ==> (#[trigger] final(m).dom().contains(k) == old(m).dom().contains(k)),
        forall|k: int| !(0 <= k < 4 * w.n) ==> #[trigger] final(m)[k] == old(m)[k],
    decreases w.n,
{
    let tracked mut w = w;
    if w.n > 0 {
        let i = (w.n - 1) as int;
        let tracked mut pt = w.m.tracked_remove(i);
        pt.leak_contents();
        let tracked raw = pt.into_raw();
        let a: int = eclass.addr() + 4 * i;
        let tracked (b0, rest) = raw.split(Set::range(a, a + 1));
        let tracked (b1, rest) = rest.split(Set::range(a + 1, a + 2));
        let tracked (b2, b3) = rest.split(Set::range(a + 2, a + 3));
        assert(b3.dom() =~= Set::range(a + 3, a + 4));
        lemma_align_u8(a);
        lemma_align_u8(a + 1);
        lemma_align_u8(a + 2);
        lemma_align_u8(a + 3);
        let tracked c0 = b0.into_typed::<u8>(a as usize);
        let tracked c1 = b1.into_typed::<u8>((a + 1) as usize);
        let tracked c2 = b2.into_typed::<u8>((a + 2) as usize);
        let tracked c3 = b3.into_typed::<u8>((a + 3) as usize);
        let tracked rest_w = Arr { m: w.m, base: eclass, n: i as nat };
        words_to_bytes(rest_w, m, eclass8, eclass);
        m.tracked_insert(4 * i, c0);
        m.tracked_insert(4 * i + 1, c1);
        m.tracked_insert(4 * i + 2, c2);
        m.tracked_insert(4 * i + 3, c3);
    }
}

/// Move byte cells [0, k) out of `m` into a fresh `Arr<u8>` of length k.
pub proof fn take_prefix_u8(
    tracked m: &mut Map<int, PointsTo<u8>>,
    base: *mut u8,
    k: nat,
) -> (tracked ba: Arr<u8>)
    requires
        base@.metadata == (),
        base.addr() + k <= usize::MAX + 1,
        bytes_at(*old(m), base, 0, k as int),
    ensures
        ba.wf(),
        ba.base == base,
        ba.n == k,
        forall|i: int| 0 <= i < k ==> #[trigger] ba.m[i] == old(m)[i],
        forall|i: int| 0 <= i < k ==> !(#[trigger] final(m).dom().contains(i)),
        forall|i: int|
            !(0 <= i < k) ==> (#[trigger] final(m).dom().contains(i) == old(m).dom().contains(i)),
        forall|i: int| !(0 <= i < k) ==> #[trigger] final(m)[i] == old(m)[i],
    decreases k,
{
    if k == 0 {
        lemma_align_u8(base.addr() as int);
        Arr { m: Map::tracked_empty(), base, n: 0 }
    } else {
        let i = (k - 1) as int;
        let tracked mut ba = take_prefix_u8(m, base, i as nat);
        let tracked pt = m.tracked_remove(i);
        ba.m.tracked_insert(i, pt);
        Arr { m: ba.m, base, n: k }
    }
}

/// Move byte cells [0, ba.n) from `ba` back into `m`.
pub proof fn put_prefix_u8(
    tracked ba: Arr<u8>,
    tracked m: &mut Map<int, PointsTo<u8>>,
)
    requires
        ba.wf(),
        forall|i: int| 0 <= i < ba.n ==> !(#[trigger] old(m).dom().contains(i)),
    ensures
        bytes_at(*final(m), ba.base, 0, ba.n as int),
        forall|i: int| 0 <= i < ba.n ==> #[trigger] final(m)[i] == ba.m[i],
        forall|i: int|
            !(0 <= i < ba.n) ==> (#[trigger] final(m).dom().contains(i) == old(m).dom().contains(i)),
        forall|i: int| !(0 <= i < ba.n) ==> #[trigger] final(m)[i] == old(m)[i],
    decreases ba.n,
{
    let tracked mut ba = ba;
    if ba.n > 0 {
        let i = (ba.n - 1) as int;
        let tracked pt = ba.m.tracked_remove(i);
        let tracked rest = Arr { m: ba.m, base: ba.base, n: i as nat };
        put_prefix_u8(rest, m);
        m.tracked_insert(i, pt);
    }
}

/// Retype dead bytes [off, off + 2*qlen) of `block` into `qlen` u16 cells at `quadrant`.
pub proof fn bytes_to_u16s(
    tracked m: &mut Map<int, PointsTo<u8>>,
    block: *mut u8,
    quadrant: *mut u16,
    off: int,
    qlen: nat,
) -> (tracked qa: Arr<u16>)
    requires
        off >= 0,
        block@.metadata == (),
        quadrant@.metadata == (),
        quadrant@.provenance == block@.provenance,
        quadrant.addr() == block.addr() + off,
        quadrant.addr() as int % 2 == 0,
        quadrant.addr() + 2 * qlen <= usize::MAX + 1,
        bytes_at(*old(m), block, off, off + 2 * qlen),
    ensures
        qa.wf(),
        qa.base == quadrant,
        qa.n == qlen,
        forall|k: int| off <= k < off + 2 * qlen ==> !(#[trigger] final(m).dom().contains(k)),
        forall|k: int|
            !(off <= k < off + 2 * qlen) ==> (#[trigger] final(m).dom().contains(k) == old(m).dom().contains(k)),
        forall|k: int| !(off <= k < off + 2 * qlen) ==> #[trigger] final(m)[k] == old(m)[k],
    decreases qlen,
{
    if qlen == 0 {
        lemma_align_u16(quadrant.addr() as int);
        Arr { m: Map::tracked_empty(), base: quadrant, n: 0 }
    } else {
        let i = (qlen - 1) as int;
        let tracked mut qa = bytes_to_u16s(m, block, quadrant, off, i as nat);
        let a: int = quadrant.addr() + 2 * i;
        let tracked mut p0 = m.tracked_remove(off + 2 * i);
        let tracked mut p1 = m.tracked_remove(off + 2 * i + 1);
        p0.leak_contents();
        p1.leak_contents();
        let tracked r = p0.into_raw().join(p1.into_raw());
        assert(r.dom() =~= Set::range(a, a + 2));
        lemma_align_u16(a);
        let tracked pt = r.into_typed::<u16>(a as usize);
        qa.m.tracked_insert(i, pt);
        Arr { m: qa.m, base: quadrant, n: qlen }
    }
}

/// Retype dead u16 cells [0, qa.n) of `quadrant` back into bytes [off, off + 2*qa.n) of `block`.
pub proof fn u16s_to_bytes(
    tracked qa: Arr<u16>,
    tracked m: &mut Map<int, PointsTo<u8>>,
    block: *mut u8,
    quadrant: *mut u16,
    off: int,
)
    requires
        qa.wf(),
        qa.base == quadrant,
        off >= 0,
        block@.metadata == (),
        quadrant@.metadata == (),
        quadrant@.provenance == block@.provenance,
        quadrant.addr() == block.addr() + off,
        quadrant.addr() + 2 * qa.n <= usize::MAX + 1,
        forall|k: int| off <= k < off + 2 * qa.n ==> !(#[trigger] old(m).dom().contains(k)),
    ensures
        bytes_at(*final(m), block, off, off + 2 * qa.n),
        forall|k: int|
            !(off <= k < off + 2 * qa.n) ==> (#[trigger] final(m).dom().contains(k) == old(m).dom().contains(k)),
        forall|k: int| !(off <= k < off + 2 * qa.n) ==> #[trigger] final(m)[k] == old(m)[k],
    decreases qa.n,
{
    let tracked mut qa = qa;
    if qa.n > 0 {
        let i = (qa.n - 1) as int;
        let tracked mut pt = qa.m.tracked_remove(i);
        pt.leak_contents();
        let tracked raw = pt.into_raw();
        let a: int = quadrant.addr() + 2 * i;
        let tracked (b0, b1) = raw.split(Set::range(a, a + 1));
        assert(b1.dom() =~= Set::range(a + 1, a + 2));
        lemma_align_u8(a);
        lemma_align_u8(a + 1);
        let tracked c0 = b0.into_typed::<u8>(a as usize);
        let tracked c1 = b1.into_typed::<u8>((a + 1) as usize);
        let tracked rest_qa = Arr { m: qa.m, base: quadrant, n: i as nat };
        u16s_to_bytes(rest_qa, m, block, quadrant, off);
        m.tracked_insert(off + 2 * i, c0);
        m.tracked_insert(off + 2 * i + 1, c1);
    }
}

} // verus!
