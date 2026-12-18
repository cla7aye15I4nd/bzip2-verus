// A C array `T p[n]` behind a raw pointer.
// The permission is one PointsTo<T> per element, keyed by the index.
// All of it is verified: no assume, no external_body.
use vstd::layout::*;
use vstd::prelude::*;
use vstd::raw_ptr::*;

verus! {

broadcast use vstd::raw_ptr::group_raw_ptr_axioms;

/// &p[i] in C.
pub open spec fn elem<T>(base: *mut T, i: int) -> *mut T {
    base.with_addr((base.addr() + i * size_of::<T>()) as usize)
}

/// Permission for the C array `T base[n]`; each cell may be initialized or not.
pub tracked struct Arr<T> {
    pub tracked m: Map<int, PointsTo<T>>,
    pub ghost base: *mut T,
    pub ghost n: nat,
}

impl<T> Arr<T> {
    pub open spec fn wf(&self) -> bool {
        &&& size_of::<T>() > 0
        &&& align_of::<T>() > 0
        &&& size_of::<T>() % align_of::<T>() == 0
        &&& self.base.addr() as int % align_of::<T>() as int == 0
        &&& self.base.addr() + self.n * size_of::<T>() <= usize::MAX + 1
        &&& self.base@.metadata == ()
        &&& forall|i: int|
            #![trigger self.m.dom().contains(i)]
            #![trigger self.m[i]]
            0 <= i < self.n ==> self.m.dom().contains(i) && self.m[i].ptr() == elem(self.base, i)
    }

    #[verifier::inline]
    pub open spec fn init(&self, i: int) -> bool {
        self.m[i].is_init()
    }

    #[verifier::inline]
    pub open spec fn val(&self, i: int) -> T {
        self.m[i].value()
    }
}

proof fn lemma_aligned(b: int, i: int, s: int, a: int)
    requires
        a > 0,
        i >= 0,
        b % a == 0,
        s % a == 0,
    ensures
        (b + i * s) % a == 0,
{
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(s, a);
    let q = i * (s / a);
    assert(i * s == a * q) by (nonlinear_arith)
        requires
            s == a * (s / a),
            q == i * (s / a),
    ;
    vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(q, b, a);
}

/// Turns the raw bytes [base, base + n * size_of::<T>()) into n uninitialized typed cells.
pub proof fn carve<T>(tracked raw: PointsToRaw, base: *mut T, n: nat) -> (tracked a: Arr<T>)
    requires
        size_of::<T>() > 0,
        align_of::<T>() > 0,
        size_of::<T>() % align_of::<T>() == 0,
        base.addr() as int % align_of::<T>() as int == 0,
        base.addr() + n * size_of::<T>() <= usize::MAX + 1,
        base@.metadata == (),
        raw.is_range(base.addr() as int, (n * size_of::<T>()) as int),
        raw.provenance() == base@.provenance,
    ensures
        a.wf(),
        a.base == base,
        a.n == n,
        forall|i: int| 0 <= i < n ==> !(#[trigger] a.m[i]).is_init(),
    decreases n,
{
    if n == 0 {
        Arr { m: Map::tracked_empty(), base, n }
    } else {
        let s = size_of::<T>() as int;
        let last: int = base.addr() + (n - 1) * s;
        assert(last + s == base.addr() + n * s) by (nonlinear_arith)
            requires
                last == base.addr() + (n - 1) * s,
        ;
        assert((n - 1) * s >= 0) by (nonlinear_arith)
            requires
                n >= 1,
                s > 0,
        ;
        let tracked (hi, lo) = raw.split(Set::range(last, last + s));
        assert(lo.dom() =~= Set::range(base.addr() as int, base.addr() + (n - 1) * s));
        let tracked mut a = carve(lo, base, (n - 1) as nat);
        lemma_aligned(base.addr() as int, n - 1, s, align_of::<T>() as int);
        let tracked pt = hi.into_typed::<T>(last as usize);
        a.m.tracked_insert(n - 1, pt);
        Arr { m: a.m, base, n }
    }
}

/// Gives the bytes back. The values die with the allocation (C `free`), so
/// each cell is made uninitialized first (`leak_contents`, a no-op at run time).
pub proof fn uncarve<T>(tracked a: Arr<T>) -> (tracked raw: PointsToRaw)
    requires
        a.wf(),
    ensures
        raw.is_range(a.base.addr() as int, (a.n * size_of::<T>()) as int),
        raw.provenance() == a.base@.provenance,
    decreases a.n,
{
    let tracked mut a = a;
    if a.n == 0 {
        PointsToRaw::empty(a.base@.provenance)
    } else {
        let n = a.n;
        let s = size_of::<T>() as int;
        let last: int = a.base.addr() + (n - 1) * s;
        assert(last + s == a.base.addr() + n * s) by (nonlinear_arith)
            requires
                last == a.base.addr() + (n - 1) * s,
        ;
        assert((n - 1) * s >= 0) by (nonlinear_arith)
            requires
                n >= 1,
                s > 0,
        ;
        let tracked mut pt = a.m.tracked_remove(n - 1);
        pt.leak_contents();
        let tracked hi = pt.into_raw();
        let tracked rest = Arr { m: a.m, base: a.base, n: (n - 1) as nat };
        let tracked lo = uncarve(rest);
        let tracked raw = lo.join(hi);
        assert(raw.dom() =~= Set::range(a.base.addr() as int, a.base.addr() + n * s));
        raw
    }
}

/// Releases the cells [k, n) of `a` (their values die) and returns their bytes.
pub proof fn truncate<T>(tracked a: &mut Arr<T>, k: nat) -> (tracked raw: PointsToRaw)
    requires
        old(a).wf(),
        k <= old(a).n,
    ensures
        final(a).wf(),
        final(a).base == old(a).base,
        final(a).n == k,
        forall|i: int| 0 <= i < k ==> #[trigger] final(a).m[i] == old(a).m[i],
        raw.is_range(
            old(a).base.addr() + k * size_of::<T>(),
            ((old(a).n - k) * size_of::<T>()) as int,
        ),
        raw.provenance() == old(a).base@.provenance,
    decreases old(a).n - k,
{
    let n = a.n;
    let s = size_of::<T>() as int;
    if n == k {
        let tracked raw = PointsToRaw::empty(a.base@.provenance);
        assert((n - k) * s == 0) by (nonlinear_arith)
            requires
                n == k,
        ;
        assert(raw.dom() =~= Set::range(a.base.addr() + k * s, a.base.addr() + k * s));
        raw
    } else {
        let last: int = a.base.addr() + (n - 1) * s;
        assert(last + s == a.base.addr() + n * s) by (nonlinear_arith)
            requires
                last == a.base.addr() + (n - 1) * s,
        ;
        assert(k * s <= (n - 1) * s) by (nonlinear_arith)
            requires
                k <= n - 1,
                s > 0,
        ;
        assert((n - 1 - k) * s + s == (n - k) * s) by (nonlinear_arith);
        assert(a.base.addr() + k * s + (n - 1 - k) * s == last) by (nonlinear_arith)
            requires
                last == a.base.addr() + (n - 1) * s,
        ;
        let tracked mut pt = a.m.tracked_remove(n - 1);
        pt.leak_contents();
        let tracked hi = pt.into_raw();
        a.n = (n - 1) as nat;
        let tracked lo = truncate(a, k);
        let tracked raw = lo.join(hi);
        assert(raw.dom() =~= Set::range(a.base.addr() + k * s, a.base.addr() + k * s + (n - k) * s));
        raw
    }
}

/// C: `p[i] = v;`
#[inline(always)]
pub fn wr<T>(p: *mut T, i: usize, v: T, Tracked(a): Tracked<&mut Arr<T>>)
    requires
        old(a).wf(),
        old(a).base == p,
        i < old(a).n,
    ensures
        final(a).wf(),
        final(a).base == old(a).base,
        final(a).n == old(a).n,
        final(a).m == old(a).m.insert(i as int, final(a).m[i as int]),
        final(a).init(i as int),
        final(a).val(i as int) == v,
{
    assert(i * size_of::<T>() < a.n * size_of::<T>()) by (nonlinear_arith)
        requires
            i < a.n,
            size_of::<T>() > 0,
    ;
    let q = p.with_addr(p.addr() + i * core::mem::size_of::<T>());
    ptr_mut_write(q, Tracked(a.m.tracked_borrow_mut(i as int)), v);
}

/// C: `v = p[i];` (rejected unless p[i] was written before)
#[inline(always)]
pub fn rd<T: Copy>(p: *mut T, i: usize, Tracked(a): Tracked<&Arr<T>>) -> (v: T)
    requires
        a.wf(),
        a.base == p,
        i < a.n,
        a.init(i as int),
    ensures
        v == a.val(i as int),
{
    assert(i * size_of::<T>() < a.n * size_of::<T>()) by (nonlinear_arith)
        requires
            i < a.n,
            size_of::<T>() > 0,
    ;
    let q = p.with_addr(p.addr() + i * core::mem::size_of::<T>());
    *ptr_ref(q, Tracked(a.m.tracked_borrow(i as int)))
}

} // verus!
