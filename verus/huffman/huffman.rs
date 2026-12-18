// BZ2_hbMakeCodeLengths, BZ2_hbAssignCodes, and BZ2_hbCreateDecodeTables, with
// the macros WEIGHTOF, DEPTHOF, MYMAX, ADDWEIGHTS, UPHEAP and DOWNHEAP
// (huffman.c:24-200 of build/huffman/src, the patched tree), translated
// statement by statement.
// The C is in the comments, with file:line, above the Rust that translates it.
use crate::arr::{self, rd, wr, Arr};
use crate::sum::*;
use core::mem::MaybeUninit;
use vstd::arithmetic::power2::{lemma2_to64, pow2};
use vstd::prelude::*;
use vstd::std_specs::maybe_uninit::MaybeUninitAdditionalSpecFns;

verus! {

broadcast use {vstd::raw_ptr::group_raw_ptr_axioms, vstd::layout::layout_of_primitives};

// ---------------------------------------------------------------------------
// Objects and the statement
// ---------------------------------------------------------------------------

/// The cell was written.
pub open spec fn ini<T>(m: MaybeUninit<T>) -> bool {
    m.mem_contents().is_init()
}

/// The value last written to the cell.
pub open spec fn val<T>(m: MaybeUninit<T>) -> T {
    m.mem_contents().value()
}

/// `Int32 heap[BZ_MAX_ALPHA_SIZE + 2]` (huffman.c:75)
pub type Heap = [MaybeUninit<i32>; 260];

/// `Int32 weight[BZ_MAX_ALPHA_SIZE * 2]`, `Int32 parent[BZ_MAX_ALPHA_SIZE * 2]`
/// (huffman.c:76-77)
pub type Nodes = [MaybeUninit<i32>; 516];

/// What BZ2_hbMakeCodeLengths needs of freq: alphaSize written cells,
/// none negative, and sum(freq[i] + 2) <= 2^23. The bound keeps every tree
/// weight below 2^31 (see NOTES.md, "Interface changes").
pub open spec fn fterm(fp: Arr<i32>) -> spec_fn(int) -> int {
    |x: int| fp.val(x - 1) as int + 2
}

pub open spec fn freq_ok(fp: Arr<i32>, alphaSize: int) -> bool {
    &&& forall|i: int| #![trigger fp.m[i]] 0 <= i < alphaSize ==> fp.init(i) && 0 <= fp.val(i)
    &&& sumf(fterm(fp), alphaSize) <= 0x80_0000
}

/// weight[0 ..= n] written and >= 0; weight[0] == 0 (the sentinel).
pub open spec fn weights_ok(weight: Nodes, n: int) -> bool {
    &&& 0 <= n < 516
    &&& forall|x: int| #![trigger weight[x]] 0 <= x <= n ==> ini(weight[x]) && val(weight[x]) >= 0
    &&& val(weight[0]) == 0
}

/// The leaves 1 ..= A have weights u << 8 with u >= 1.
pub open spec fn leaves_ok(weight: Nodes, A: int) -> bool {
    forall|x: int|
        #![trigger weight[x]]
        1 <= x <= A ==> ini(weight[x]) && val(weight[x]) >= 256 && val(weight[x]) % 256 == 0
}

/// (weight[x] >> 8) + 1
pub open spec fn lt(weight: Nodes) -> spec_fn(int) -> int {
    |x: int| val(weight[x]) as int / 256 + 1
}

/// (weight[x] >> 8) + 1 for a node not merged yet (parent -1), else 0.
pub open spec fn tw(parent: Nodes, weight: Nodes) -> spec_fn(int) -> int {
    |x: int|
        if val(parent[x]) == -1 {
            val(weight[x]) as int / 256 + 1
        } else {
            0
        }
}

/// 1 for a node not merged yet, else 0.
pub open spec fn tc(parent: Nodes) -> spec_fn(int) -> int {
    |x: int|
        if val(parent[x]) == -1 {
            1int
        } else {
            0
        }
}

/// parent[1 ..= n] written; each node is not merged yet (-1) or its parent
/// is a later node.
pub open spec fn parents_ok(parent: Nodes, n: int) -> bool {
    &&& 0 <= n < 516
    &&& forall|x: int|
        #![trigger parent[x]]
        1 <= x <= n ==> ini(parent[x]) && (val(parent[x]) == -1 || x < val(parent[x]) <= n)
}

/// heap[0 ..= nh] written, heap[0] == 0 (the sentinel), heap[1 ..= nh]
/// distinct nodes of 1 ..= n that satisfy P.
pub open spec fn heap_ok(heap: Heap, nh: int, n: int, P: spec_fn(int) -> bool) -> bool {
    &&& 0 <= nh <= 259
    &&& forall|p: int| #![trigger heap[p]] 0 <= p <= nh ==> ini(heap[p])
    &&& val(heap[0]) == 0
    &&& forall|p: int|
        #![trigger heap[p]]
        1 <= p <= nh ==> 1 <= val(heap[p]) <= n && P(val(heap[p]) as int)
    &&& forall|p: int, q: int|
        #![trigger heap[p], heap[q]]
        1 <= p <= nh && 1 <= q <= nh && p != q ==> val(heap[p]) != val(heap[q])
}

/// The heap as UPHEAP and DOWNHEAP see it: tmp in place of heap[zz].
pub open spec fn hv(heap: Heap, zz: int, tmp: i32, p: int) -> i32 {
    if p == zz {
        tmp
    } else {
        val(heap[p])
    }
}

/// heap_ok of the heap with tmp in place of heap[zz].
pub open spec fn hole_ok(
    heap: Heap,
    zz: int,
    tmp: i32,
    nh: int,
    n: int,
    P: spec_fn(int) -> bool,
) -> bool {
    &&& 0 <= nh <= 259
    &&& forall|p: int| #![trigger heap[p]] 0 <= p <= nh ==> ini(heap[p])
    &&& val(heap[0]) == 0
    &&& forall|p: int|
        #![trigger hv(heap, zz, tmp, p)]
        1 <= p <= nh ==> 1 <= hv(heap, zz, tmp, p) <= n && P(hv(heap, zz, tmp, p) as int)
    &&& forall|p: int, q: int|
        #![trigger hv(heap, zz, tmp, p), hv(heap, zz, tmp, q)]
        1 <= p <= nh && 1 <= q <= nh && p != q ==> hv(heap, zz, tmp, p) != hv(heap, zz, tmp, q)
}

/// The transposition of a and b.
pub open spec fn sw(p: int, a: int, b: int) -> int {
    if p == a {
        b
    } else if p == b {
        a
    } else {
        p
    }
}

/// C `zz >> 1` for zz >= 0.
pub broadcast proof fn lemma_shr1(zz: i32)
    requires
        0 <= zz,
    ensures
        #[trigger] (zz >> 1i32) == zz / 2,
{
    assert((zz >> 1i32) == zz / 2) by (bit_vector)
        requires
            0 <= zz,
    ;
}

/// AssertH(cond,errcode) (bzlib_private.h:59-60):
/// `{ if (!(cond)) BZ2_bz__AssertH__fail ( errcode ); }`.
/// The precondition is the proof that the failure call is unreachable; the
/// call is left out.
#[inline(always)]
pub fn AssertH(cond: bool, errcode: i32)
    requires
        cond,
{
}

// ---------------------------------------------------------------------------
// The macros
// ---------------------------------------------------------------------------

/* C, huffman.c:25
#define WEIGHTOF(zz0)  ((zz0) & 0xffffff00)
*/
// 0xffffff00 does not fit an int: it is an unsigned int, and zz0 is
// converted to unsigned int (C11 6.4.4.1, 6.3.1.8).
#[inline(always)]
pub fn WEIGHTOF(zz0: i32) -> (r: u32)
    ensures
        0 <= zz0 ==> r == (zz0 as int / 256) * 256,
{
    let r = (zz0 as u32) & 0xffffff00u32;
    proof {
        if 0 <= zz0 {
            let u = zz0 as u32;
            assert(r == (u / 256) * 256) by (bit_vector)
                requires
                    r == u & 0xffffff00u32,
            ;
        }
    }
    r
}

/* C, huffman.c:26
#define DEPTHOF(zz1)   ((zz1) & 0x000000ff)
*/
#[inline(always)]
pub fn DEPTHOF(zz1: i32) -> (r: i32)
    ensures
        0 <= zz1 ==> r == zz1 % 256,
{
    let r = zz1 & 0x000000ff;
    proof {
        if 0 <= zz1 {
            assert(r == zz1 % 256) by (bit_vector)
                requires
                    r == zz1 & 0xffi32,
                    0 <= zz1,
            ;
        }
    }
    r
}

/* C, huffman.c:27
#define MYMAX(zz2,zz3) ((zz2) > (zz3) ? (zz2) : (zz3))
*/
#[inline(always)]
pub fn MYMAX(zz2: i32, zz3: i32) -> (r: i32)
    ensures
        r == if zz2 > zz3 {
            zz2
        } else {
            zz3
        },
{
    if zz2 > zz3 {
        zz2
    } else {
        zz3
    }
}

proof fn lemma_or_depth(a: u32, e: u32)
    requires
        a % 256 == 0,
        a <= 0x7fff_fe00,
        1 <= e <= 256,
    ensures
        (a | e) < 0x8000_0000,
        (a | e) / 256 <= a / 256 + 1,
{
    assert((a | e) < 0x8000_0000 && (a | e) / 256 <= a / 256 + 1) by (bit_vector)
        requires
            a % 256 == 0,
            a <= 0x7fff_fe00,
            1 <= e <= 256,
    ;
}

/* C, huffman.c:29-31
#define ADDWEIGHTS(zw1,zw2)                           \
   (WEIGHTOF(zw1)+WEIGHTOF(zw2)) |                    \
   (1 + MYMAX(DEPTHOF(zw1),DEPTHOF(zw2)))
*/
// The sum is unsigned (it may wrap in C; here it does not); the int
// 1 + MYMAX(..) is converted to unsigned for the |.
#[inline(always)]
pub fn ADDWEIGHTS(zw1: i32, zw2: i32) -> (r: u32)
    requires
        0 <= zw1,
        0 <= zw2,
        zw1 / 256 + zw2 / 256 + 2 <= 0x80_0000,
    ensures
        r < 0x8000_0000,
        r / 256 <= zw1 / 256 + zw2 / 256 + 1,
{
    let a = WEIGHTOF(zw1).wrapping_add(WEIGHTOF(zw2));
    let d1 = DEPTHOF(zw1);
    let d2 = DEPTHOF(zw2);
    let e = 1 + MYMAX(d1, d2);
    proof {
        assert(a == (zw1 / 256 + zw2 / 256) * 256);
        lemma_or_depth(a, e as u32);
    }
    a | (e as u32)
}

/* C, huffman.c:33-42
#define UPHEAP(z)                                     \
{                                                     \
   Int32 zz, tmp;                                     \
   zz = z; tmp = heap[zz];                            \
   while (weight[tmp] < weight[heap[zz >> 1]]) {      \
      heap[zz] = heap[zz >> 1];                       \
      zz >>= 1;                                       \
   }                                                  \
   heap[zz] = tmp;                                    \
}
*/
// The macro reads heap and weight of BZ2_hbMakeCodeLengths; here they are
// passed by reference. nh (nHeap) and n (the last node) are ghost.
pub fn UPHEAP(
    heap: &mut Heap,
    weight: &Nodes,
    z: i32,
    Ghost(nh): Ghost<int>,
    Ghost(n): Ghost<int>,
    Ghost(P): Ghost<spec_fn(int) -> bool>,
)
    requires
        1 <= z <= nh,
        heap_ok(*old(heap), nh, n, P),
        weights_ok(*weight, n),
    ensures
        heap_ok(*final(heap), nh, n, P),
{
    broadcast use lemma_shr1;

    let mut zz: i32;
    let mut tmp: i32;
    zz = z;
    tmp = unsafe { heap[zz as usize].assume_init() };
    proof {
        assert forall|p: int| 0 <= p <= nh implies hv(*heap, zz as int, tmp, p) == val(
            #[trigger] heap[p],
        ) by {}
    }
    while unsafe { weight[tmp as usize].assume_init() } < unsafe {
        weight[heap[(zz >> 1) as usize].assume_init() as usize].assume_init()
    }
        invariant
            1 <= zz <= nh,
            (zz >> 1) == zz / 2,
            weights_ok(*weight, n),
            hole_ok(*heap, zz as int, tmp, nh, n, P),
            1 <= tmp <= n,
            forall|p: int| #![trigger heap[p]] 1 <= p <= nh && p != zz ==> 1 <= val(heap[p]) <= n,
        decreases zz,
    {
        let ghost h0 = *heap;
        let ghost z0 = zz as int;
        heap[zz as usize] = MaybeUninit::new(
            unsafe { heap[(zz >> 1) as usize].assume_init() },
        );
        zz >>= 1;
        proof {
            lemma_shr1(zz);
            assert forall|p: int| 1 <= p <= nh implies #[trigger] hv(*heap, zz as int, tmp, p)
                == hv(h0, z0, tmp, sw(p, z0, zz as int)) by {}
        }
    }
    let ghost h0 = *heap;
    heap[zz as usize] = MaybeUninit::new(tmp);
    proof {
        assert forall|p: int| 0 <= p <= nh implies val(#[trigger] heap[p]) == hv(
            h0,
            zz as int,
            tmp,
            p,
        ) by {}
    }
}

/* C, huffman.c:44-59
#define DOWNHEAP(z)                                   \
{                                                     \
   Int32 zz, yy, tmp;                                 \
   zz = z; tmp = heap[zz];                            \
   while (True) {                                     \
      yy = zz << 1;                                   \
      if (yy > nHeap) break;                          \
      if (yy < nHeap &&                               \
          weight[heap[yy+1]] < weight[heap[yy]])      \
         yy++;                                        \
      if (weight[tmp] < weight[heap[yy]]) break;      \
      heap[zz] = heap[yy];                            \
      zz = yy;                                        \
   }                                                  \
   heap[zz] = tmp;                                    \
}
*/
// The macro reads heap, weight and nHeap of BZ2_hbMakeCodeLengths; here they
// are parameters. It is only used with z == 1. With nHeap == 0 it reads
// heap[1] (written) and writes it back.
pub fn DOWNHEAP(
    heap: &mut Heap,
    weight: &Nodes,
    z: i32,
    nHeap: i32,
    Ghost(n): Ghost<int>,
    Ghost(P): Ghost<spec_fn(int) -> bool>,
)
    requires
        z == 1,
        0 <= nHeap <= 259,
        ini(old(heap)[1]),
        heap_ok(*old(heap), nHeap as int, n, P),
        weights_ok(*weight, n),
    ensures
        ini(final(heap)[1]),
        heap_ok(*final(heap), nHeap as int, n, P),
{
    let mut zz: i32;
    let mut yy: i32;
    let mut tmp: i32;
    zz = z;
    tmp = unsafe { heap[zz as usize].assume_init() };
    proof {
        assert forall|p: int| 0 <= p <= nHeap implies hv(*heap, zz as int, tmp, p) == val(
            #[trigger] heap[p],
        ) by {}
    }
    loop
        invariant
            1 <= zz,
            zz <= nHeap || zz == 1,
            ini(heap[1]),
            weights_ok(*weight, n),
            hole_ok(*heap, zz as int, tmp, nHeap as int, n, P),
            nHeap >= 1 ==> 1 <= tmp <= n,
            forall|p: int|
                #![trigger heap[p]]
                1 <= p <= nHeap && p != zz ==> 1 <= val(heap[p]) <= n,
        ensures
            1 <= zz,
            zz <= nHeap || zz == 1,
            ini(heap[1]),
            hole_ok(*heap, zz as int, tmp, nHeap as int, n, P),
        decreases 260 - zz,
    {
        // C: zz << 1 on an int; no shift into the sign bit
        assert(0 <= zz <= 0x3fff_ffff);
        assert((zz << 1i32) == zz * 2) by (bit_vector)
            requires
                0 <= zz <= 0x3fff_ffff,
        ;
        yy = zz << 1;
        if yy > nHeap {
            break ;
        }
        if yy < nHeap && unsafe {
            weight[heap[(yy + 1) as usize].assume_init() as usize].assume_init()
        } < unsafe { weight[heap[yy as usize].assume_init() as usize].assume_init() } {
            yy += 1;
        }
        assert(hv(*heap, zz as int, tmp, zz as int) == tmp);
        if unsafe { weight[tmp as usize].assume_init() } < unsafe {
            weight[heap[yy as usize].assume_init() as usize].assume_init()
        } {
            break ;
        }
        let ghost h0 = *heap;
        let ghost z0 = zz as int;
        heap[zz as usize] = MaybeUninit::new(unsafe { heap[yy as usize].assume_init() });
        zz = yy;
        proof {
            assert forall|p: int| 1 <= p <= nHeap implies #[trigger] hv(*heap, zz as int, tmp, p)
                == hv(h0, z0, tmp, sw(p, z0, zz as int)) by {}
        }
    }
    let ghost h0 = *heap;
    heap[zz as usize] = MaybeUninit::new(tmp);
    proof {
        assert forall|p: int| 1 <= p <= nHeap implies val(#[trigger] heap[p]) == hv(
            h0,
            zz as int,
            tmp,
            p,
        ) by {}
    }
}

// ---------------------------------------------------------------------------
// Lemmas for one step of the tree-building loop (huffman.c:100-110)
// ---------------------------------------------------------------------------

/// `heap[1] = heap[nHeap]; nHeap--;` keeps the heap a set of distinct nodes,
/// without the old heap[1].
pub proof fn lemma_heap_remove(h0: Heap, h1: Heap, H: int, N: int, P: spec_fn(int) -> bool)
    requires
        1 <= H,
        heap_ok(h0, H, N, P),
        ini(h1[1]),
        val(h1[1]) == val(h0[H]),
        forall|p: int| 0 <= p < 260 && p != 1 ==> #[trigger] h1[p] == h0[p],
    ensures
        heap_ok(h1, H - 1, N, |x: int| P(x) && x != val(h0[1]) as int),
        1 <= val(h0[1]) <= N,
        P(val(h0[1]) as int),
{
    assert(h0[1] == h0[1]);
    assert forall|p: int| 1 <= p <= H - 1 implies val(#[trigger] h1[p]) == val(
        h0[if p == 1 {
            H
        } else {
            p
        }],
    ) && val(h1[p]) != val(h0[1]) by {
        if p == 1 {
            assert(h0[H] == h0[H]);
        } else {
            assert(h0[p] == h0[p]);
        }
    }
    assert forall|p: int, q: int|
        1 <= p <= H - 1 && 1 <= q <= H - 1 && p != q implies val(#[trigger] h1[p]) != val(
        #[trigger] h1[q],
    ) by {
        let pp = if p == 1 {
            H
        } else {
            p
        };
        let qq = if q == 1 {
            H
        } else {
            q
        };
        assert(h0[pp] == h0[pp] && h0[qq] == h0[qq]);
    }
}

/// `heap[nHeap+1] = N+1` adds a new node to the heap.
pub proof fn lemma_heap_insert(
    h: Heap,
    h2: Heap,
    nh: int,
    N: int,
    P: spec_fn(int) -> bool,
    Q: spec_fn(int) -> bool,
)
    requires
        0 <= nh <= 258,
        0 <= N,
        heap_ok(h, nh, N, P),
        ini(h2[nh + 1]),
        val(h2[nh + 1]) == N + 1,
        forall|p: int| 0 <= p < 260 && p != nh + 1 ==> #[trigger] h2[p] == h[p],
        forall|x: int| 1 <= x <= N && #[trigger] P(x) ==> Q(x),
        Q(N + 1),
    ensures
        heap_ok(h2, nh + 1, N + 1, Q),
{
    assert forall|p: int| 1 <= p <= nh implies #[trigger] h2[p] == h[p] && P(val(h[p]) as int)
        && 1 <= val(h[p]) <= N by {}
    assert forall|p: int| 1 <= p <= nh + 1 implies 1 <= val(#[trigger] h2[p]) <= N + 1 && Q(
        val(h2[p]) as int,
    ) by {
        if p <= nh {
            assert(h2[p] == h[p] && P(val(h[p]) as int) && 1 <= val(h[p]) <= N);
        }
    }
    assert forall|p: int, q: int|
        1 <= p <= nh + 1 && 1 <= q <= nh + 1 && p != q implies val(#[trigger] h2[p]) != val(
        #[trigger] h2[q],
    ) by {
        if p <= nh {
            assert(h2[p] == h[p] && 1 <= val(h[p]) <= N);
        }
        if q <= nh {
            assert(h2[q] == h[q] && 1 <= val(h[q]) <= N);
        }
    }
    assert forall|p: int| 0 <= p <= nh + 1 implies ini(#[trigger] h2[p]) by {
        if p <= nh {
            assert(h2[p] == h[p]);
        }
    }
    assert(h2[0] == h[0]);
}

/// The counts and weight sums after node N+1 replaces n1 and n2.
pub proof fn lemma_merge_sums(
    pa0: Nodes,
    we0: Nodes,
    pa: Nodes,
    we: Nodes,
    N: int,
    n1: int,
    n2: int,
)
    requires
        1 <= n1 <= N,
        1 <= n2 <= N,
        n1 != n2,
        val(pa0[n1]) == -1,
        val(pa0[n2]) == -1,
        forall|x: int|
            #![trigger pa[x]]
            1 <= x <= N && x != n1 && x != n2 ==> pa[x] == pa0[x] && we[x] == we0[x],
        val(pa[n1]) != -1,
        val(pa[n2]) != -1,
        val(pa[N + 1]) == -1,
    ensures
        sumf(tc(pa), N + 1) == sumf(tc(pa0), N) - 1,
        sumf(tw(pa, we), N + 1) == sumf(tw(pa0, we0), N) - tw(pa0, we0)(n1) - tw(pa0, we0)(n2)
            + val(we[N + 1]) as int / 256 + 1,
{
    let c1 = |x: int|
        if x == n1 {
            0
        } else {
            tc(pa0)(x)
        };
    assert forall|x: int| 1 <= x <= N && x != n1 implies #[trigger] tc(pa0)(x) == c1(x) by {}
    lemma_sum_upd(tc(pa0), c1, N, n1);
    assert forall|x: int| 1 <= x <= N && x != n2 implies #[trigger] c1(x) == tc(pa)(x) by {
        if x != n1 {
            assert(pa[x] == pa0[x]);
        }
    }
    lemma_sum_upd(c1, tc(pa), N, n2);
    let w1 = |x: int|
        if x == n1 {
            0
        } else {
            tw(pa0, we0)(x)
        };
    assert forall|x: int| 1 <= x <= N && x != n1 implies #[trigger] tw(pa0, we0)(x) == w1(x) by {}
    lemma_sum_upd(tw(pa0, we0), w1, N, n1);
    assert forall|x: int| 1 <= x <= N && x != n2 implies #[trigger] w1(x) == tw(pa, we)(x) by {
        if x != n1 {
            assert(pa[x] == pa0[x]);
            assert(we[x] == we0[x]);
        }
    }
    lemma_sum_upd(w1, tw(pa, we), N, n2);
}

// ---------------------------------------------------------------------------
// BZ2_hbMakeCodeLengths
// ---------------------------------------------------------------------------

/* C, huffman.c:62-77
/*---------------------------------------------------*/
void BZ2_hbMakeCodeLengths ( UChar *len,
                             Int32 *freq,
                             Int32 alphaSize,
                             Int32 maxLen )
{
   /*--
      Nodes and heap entries run from 1.  Entry 0
      for both the heap and nodes is a sentinel.
   --*/
   Int32 nNodes, nHeap, n1, n2, i, j, k;
   Bool  tooLong;

   Int32 heap   [ BZ_MAX_ALPHA_SIZE + 2 ];
   Int32 weight [ BZ_MAX_ALPHA_SIZE * 2 ];
   Int32 parent [ BZ_MAX_ALPHA_SIZE * 2 ];
*/
// The outer `while (True)` (huffman.c:82) has no termination proof (NOTES.md):
// the function is proved partially correct, everything else terminates.
#[verifier::exec_allows_no_decreases_clause]
pub fn BZ2_hbMakeCodeLengths(
    len: *mut u8,
    freq: *mut i32,
    alphaSize: i32,
    maxLen: i32,
    Tracked(lp): Tracked<&mut Arr<u8>>,
    Tracked(fp): Tracked<&Arr<i32>>,
)
    requires
        2 <= alphaSize <= 258,
        1 <= maxLen <= 20,
        old(lp).wf(),
        old(lp).base == len,
        alphaSize <= old(lp).n,
        fp.wf(),
        fp.base == freq,
        alphaSize <= fp.n,
        freq_ok(*fp, alphaSize as int),
    ensures
        final(lp).wf(),
        final(lp).base == len,
        final(lp).n == old(lp).n,
        forall|q: int|
            #![trigger final(lp).m[q]]
            0 <= q < alphaSize ==> final(lp).init(q) && 1 <= final(lp).val(q) <= maxLen,
        forall|q: int|
            #![trigger final(lp).m[q]]
            alphaSize <= q < final(lp).n ==> final(lp).m[q] == old(lp).m[q],
{
    broadcast use lemma_shr1;

    let mut nNodes: i32;
    let mut nHeap: i32;
    let mut n1: i32;
    let mut n2: i32;
    let mut i: i32;
    let mut j: i32;
    let mut k: i32;
    let mut tooLong: u8;
    let mut heap: Heap = [MaybeUninit::uninit(); 260];
    let mut weight: Nodes = [MaybeUninit::uninit(); 516];
    let mut parent: Nodes = [MaybeUninit::uninit(); 516];
    let ghost A = alphaSize as int;

    /* C, huffman.c:79-80
   for (i = 0; i < alphaSize; i++)
      weight[i+1] = (freq[i] == 0 ? 1 : freq[i]) << 8;
    */
    i = 0;
    while i < alphaSize
        invariant
            2 <= alphaSize <= 258,
            A == alphaSize,
            0 <= i <= alphaSize,
            fp.wf(),
            fp.base == freq,
            alphaSize <= fp.n,
            freq_ok(*fp, A),
            forall|x: int|
                #![trigger weight[x]]
                1 <= x <= i ==> ini(weight[x]) && val(weight[x]) >= 256 && val(weight[x]) % 256
                    == 0 && val(weight[x]) as int / 256 + 1 <= fterm(*fp)(x),
        decreases alphaSize - i,
    {
        proof {
            lemma_sum_ge1(fterm(*fp), A, i + 1);
        }
        let v: i32 = if rd(freq, i as usize, Tracked(fp)) == 0 {
            1
        } else {
            rd(freq, i as usize, Tracked(fp))
        };
        // C: v << 8 on an int; no shift into or past the sign bit
        assert(0 <= v < 0x80_0000);
        assert((v << 8i32) == v * 256) by (bit_vector)
            requires
                0 <= v < 0x80_0000,
        ;
        weight[(i + 1) as usize] = MaybeUninit::new(v << 8);
        i = i + 1;
    }
    proof {
        lemma_sum_le(lt(weight), fterm(*fp), A);
    }

    /* C, huffman.c:82
   while (True) {
    */
    loop
        invariant
            2 <= alphaSize <= 258,
            A == alphaSize,
            1 <= maxLen <= 20,
            lp.wf(),
            lp.base == len,
            lp.n == old(lp).n,
            alphaSize <= lp.n,
            forall|q: int|
                #![trigger lp.m[q]]
                alphaSize <= q < lp.n ==> lp.m[q] == old(lp).m[q],
            leaves_ok(weight, A),
            sumf(lt(weight), A) <= 0x80_0000,
        ensures
            lp.wf(),
            lp.base == len,
            lp.n == old(lp).n,
            forall|q: int|
                #![trigger lp.m[q]]
                alphaSize <= q < lp.n ==> lp.m[q] == old(lp).m[q],
            forall|q: int|
                #![trigger lp.m[q]]
                0 <= q < alphaSize ==> lp.init(q) && 1 <= lp.val(q) <= maxLen,
    {
        /* C, huffman.c:84-89
      nNodes = alphaSize;
      nHeap = 0;

      heap[0] = 0;
      weight[0] = 0;
      parent[0] = -2;
        */
        let ghost wh = weight;
        nNodes = alphaSize;
        nHeap = 0;
        heap[0] = MaybeUninit::new(0);
        weight[0] = MaybeUninit::new(0);
        parent[0] = MaybeUninit::new(-2);
        let ghost w0 = weight;
        proof {
            assert forall|x: int| 1 <= x <= A implies #[trigger] lt(wh)(x) == lt(w0)(x) by {
                assert(wh[x] == w0[x]);
            }
            lemma_sum_ext(lt(wh), lt(w0), A);
        }

        /* C, huffman.c:91-96
      for (i = 1; i <= alphaSize; i++) {
         parent[i] = -1;
         nHeap++;
         heap[nHeap] = i;
         UPHEAP(nHeap);
      }
        */
        i = 1;
        while i <= alphaSize
            invariant
                2 <= alphaSize <= 258,
                A == alphaSize,
                nNodes == alphaSize,
                1 <= i <= alphaSize + 1,
                nHeap == i - 1,
                weight == w0,
                weights_ok(weight, A),
                forall|x: int|
                    #![trigger parent[x]]
                    1 <= x < i ==> ini(parent[x]) && val(parent[x]) == -1,
                heap_ok(heap, nHeap as int, nHeap as int, |x: int| true),
            decreases alphaSize + 1 - i,
        {
            parent[i as usize] = MaybeUninit::new(-1);
            nHeap += 1;
            heap[nHeap as usize] = MaybeUninit::new(i);
            UPHEAP(&mut heap, &weight, nHeap, Ghost(nHeap as int), Ghost(i as int), Ghost(|x: int| true));
            i += 1;
        }

        /* C, huffman.c:98
      AssertH( nHeap < (BZ_MAX_ALPHA_SIZE+2), 2001 );
        */
        AssertH(nHeap < (258 + 2), 2001);

        proof {
            assert forall|x: int| 1 <= x <= A implies #[trigger] lt(weight)(x) == tw(parent, weight)(x)
                && tc(parent)(x) == 1 by {
                assert(ini(parent[x]) && val(parent[x]) == -1);
            }
            lemma_sum_ext(lt(weight), tw(parent, weight), A);
            lemma_sum_ones(tc(parent), A);
            assert(heap_ok(heap, nHeap as int, nNodes as int, |x: int| val(parent[x]) == -1));
        }

        /* C, huffman.c:100-110
      while (nHeap > 1) {
         n1 = heap[1]; heap[1] = heap[nHeap]; nHeap--; DOWNHEAP(1);
         n2 = heap[1]; heap[1] = heap[nHeap]; nHeap--; DOWNHEAP(1);
         nNodes++;
         parent[n1] = parent[n2] = nNodes;
         weight[nNodes] = ADDWEIGHTS(weight[n1], weight[n2]);
         parent[nNodes] = -1;
         nHeap++;
         heap[nHeap] = nNodes;
         UPHEAP(nHeap);
      }
        */
        while nHeap > 1
            invariant
                2 <= alphaSize <= 258,
                A == alphaSize,
                alphaSize <= nNodes,
                nNodes + nHeap == 2 * alphaSize,
                1 <= nHeap,
                weights_ok(weight, nNodes as int),
                forall|x: int| #![trigger weight[x]] 1 <= x <= A ==> weight[x] == w0[x],
                parents_ok(parent, nNodes as int),
                heap_ok(heap, nHeap as int, nNodes as int, |x: int| val(parent[x]) == -1),
                sumf(tc(parent), nNodes as int) == nHeap,
                sumf(tw(parent, weight), nNodes as int) <= 0x80_0000,
                alphaSize < nNodes ==> val(parent[nNodes as int]) == -1,
            decreases nHeap,
        {
            let ghost pa0 = parent;
            let ghost we0 = weight;
            let ghost N = nNodes as int;

            let ghost h0 = heap;
            n1 = unsafe { heap[1].assume_init() };
            heap[1] = MaybeUninit::new(unsafe { heap[nHeap as usize].assume_init() });
            nHeap -= 1;
            let ghost P0 = |x: int| val(pa0[x]) == -1;
            let ghost P1 = |x: int| P0(x) && x != n1 as int;
            proof {
                lemma_heap_remove(h0, heap, nHeap + 1, N, P0);
            }
            DOWNHEAP(&mut heap, &weight, 1, nHeap, Ghost(N), Ghost(P1));

            let ghost h1 = heap;
            n2 = unsafe { heap[1].assume_init() };
            heap[1] = MaybeUninit::new(unsafe { heap[nHeap as usize].assume_init() });
            nHeap -= 1;
            let ghost P2 = |x: int| P1(x) && x != n2 as int;
            proof {
                if nHeap + 1 >= 1 {
                    lemma_heap_remove(h1, heap, nHeap + 1, N, P1);
                }
                assert(P1(n2 as int));
                lemma_sum_ge2(tw(pa0, we0), N, n1 as int, n2 as int);
            }
            DOWNHEAP(&mut heap, &weight, 1, nHeap, Ghost(N), Ghost(P2));

            nNodes += 1;
            parent[n2 as usize] = MaybeUninit::new(nNodes);
            parent[n1 as usize] = MaybeUninit::new(nNodes);
            weight[nNodes as usize] = MaybeUninit::new(
                ADDWEIGHTS(
                    unsafe { weight[n1 as usize].assume_init() },
                    unsafe { weight[n2 as usize].assume_init() },
                ) as i32,
            );
            parent[nNodes as usize] = MaybeUninit::new(-1);
            let ghost h2 = heap;
            nHeap += 1;
            heap[nHeap as usize] = MaybeUninit::new(nNodes);
            proof {
                lemma_merge_sums(pa0, we0, parent, weight, N, n1 as int, n2 as int);
                lemma_heap_insert(
                    h2,
                    heap,
                    nHeap - 1,
                    N,
                    P2,
                    |x: int| val(parent[x]) == -1,
                );
            }
            UPHEAP(
                &mut heap,
                &weight,
                nHeap,
                Ghost(nHeap as int),
                Ghost(nNodes as int),
                Ghost(|x: int| val(parent[x]) == -1),
            );
        }

        /* C, huffman.c:112
      AssertH( nNodes < (BZ_MAX_ALPHA_SIZE * 2), 2002 );
        */
        AssertH(nNodes < (258 * 2), 2002);

        let ghost wl = weight;
        proof {
            assert forall|x: int| 1 <= x <= A implies #[trigger] lt(weight)(x) == lt(w0)(x) by {
                assert(weight[x] == w0[x]);
            }
            lemma_sum_ext(lt(weight), lt(w0), A);
        }

        /* C, huffman.c:114-121
      tooLong = False;
      for (i = 1; i <= alphaSize; i++) {
         j = 0;
         k = i;
         while (parent[k] >= 0) { k = parent[k]; j++; }
         len[i-1] = j;
         if (j > maxLen) tooLong = True;
      }
        */
        tooLong = 0;
        i = 1;
        while i <= alphaSize
            invariant
                2 <= alphaSize <= 258,
                A == alphaSize,
                1 <= maxLen <= 20,
                1 <= i <= alphaSize + 1,
                nNodes == 2 * alphaSize - 1,
                parents_ok(parent, nNodes as int),
                val(parent[nNodes as int]) == -1,
                sumf(tc(parent), nNodes as int) == 1,
                weight == wl,
                lp.wf(),
                lp.base == len,
                lp.n == old(lp).n,
                alphaSize <= lp.n,
                forall|q: int|
                    #![trigger lp.m[q]]
                    alphaSize <= q < lp.n ==> lp.m[q] == old(lp).m[q],
                forall|q: int| #![trigger lp.m[q]] 0 <= q < i - 1 ==> lp.init(q),
                tooLong == 0 ==> forall|q: int|
                    #![trigger lp.m[q]]
                    0 <= q < i - 1 ==> 1 <= lp.val(q) <= maxLen,
            decreases alphaSize + 1 - i,
        {
            j = 0;
            k = i;
            while unsafe { parent[k as usize].assume_init() } >= 0
                invariant
                    1 <= i <= alphaSize,
                    nNodes == 2 * alphaSize - 1,
                    parents_ok(parent, nNodes as int),
                    i <= k <= nNodes,
                    0 <= j <= k - i,
                    j == 0 ==> k == i,
                decreases nNodes - k,
            {
                k = unsafe { parent[k as usize].assume_init() };
                j += 1;
            }
            proof {
                if j == 0 {
                    // i would be a second node never merged, besides the root
                    lemma_sum_ge2(tc(parent), nNodes as int, i as int, nNodes as int);
                }
            }
            // C: len[i-1] = j; converts the int j to UChar
            wr(len, (i - 1) as usize, j as u8, Tracked(lp));
            if j > maxLen {
                tooLong = 1;
            }
            i += 1;
        }

        /* C, huffman.c:123
      if (! tooLong) break;
        */
        if tooLong == 0 {
            break ;
        }
        /* C, huffman.c:142-146
      for (i = 1; i <= alphaSize; i++) {
         j = weight[i] >> 8;
         j = 1 + (j / 2);
         weight[i] = j << 8;
      }
        */
        i = 1;
        while i <= alphaSize
            invariant
                2 <= alphaSize <= 258,
                A == alphaSize,
                1 <= i <= alphaSize + 1,
                leaves_ok(wl, A),
                leaves_ok(weight, A),
                forall|x: int| #![trigger weight[x]] i <= x <= A ==> weight[x] == wl[x],
                forall|x: int| 1 <= x < i ==> #[trigger] lt(weight)(x) <= lt(wl)(x),
            decreases alphaSize + 1 - i,
        {
            let ghost wb = weight;
            let w = unsafe { weight[i as usize].assume_init() };
            // C: right shift of a non-negative int
            assert((w >> 8i32) == w / 256) by (bit_vector)
                requires
                    0 <= w,
            ;
            j = w >> 8;
            j = 1 + (j / 2);
            // C: j << 8 on an int; no shift into or past the sign bit
            assert(0 <= j < 0x80_0000);
            assert((j << 8i32) == j * 256) by (bit_vector)
                requires
                    0 <= j < 0x80_0000,
            ;
            weight[i as usize] = MaybeUninit::new(j << 8);
            proof {
                assert(wb[i as int] == wl[i as int]);
                assert((j * 256) / 256 == j);
                assert(lt(weight)(i as int) <= lt(wl)(i as int));
                assert forall|x: int| 1 <= x < i implies #[trigger] lt(weight)(x) == lt(wb)(x) by {
                    assert(weight[x] == wb[x]);
                }
            }
            i += 1;
        }
        proof {
            lemma_sum_le(lt(weight), lt(wl), A);
        }
    }
    /* C, huffman.c:147-148
   }
}
    */
}

// ---------------------------------------------------------------------------
// BZ2_hbAssignCodes
// ---------------------------------------------------------------------------

/* C, huffman.c:151-158
/*---------------------------------------------------*/
void BZ2_hbAssignCodes ( Int32 *code,
                         UChar *length,
                         Int32 minLen,
                         Int32 maxLen,
                         Int32 alphaSize )
{
   Int32 n, vec, i;
*/
pub fn BZ2_hbAssignCodes(
    code: *mut i32,
    length: *mut u8,
    minLen: i32,
    maxLen: i32,
    alphaSize: i32,
    Tracked(cp): Tracked<&mut Arr<i32>>,
    Tracked(lp): Tracked<&Arr<u8>>,
)
    requires
        1 <= alphaSize <= 258,
        1 <= minLen <= maxLen <= 20,
        old(cp).wf(),
        old(cp).base == code,
        alphaSize <= old(cp).n,
        lp.wf(),
        lp.base == length,
        alphaSize <= lp.n,
        forall|q: int|
            #![trigger lp.m[q]]
            0 <= q < alphaSize ==> lp.init(q) && minLen <= lp.val(q) <= maxLen,
    ensures
        final(cp).wf(),
        final(cp).base == code,
        final(cp).n == old(cp).n,
        forall|q: int|
            #![trigger final(cp).m[q]]
            0 <= q < alphaSize ==> final(cp).init(q) && 0 <= final(cp).val(q) < 0x2000_0000,
        forall|q: int|
            #![trigger final(cp).m[q]]
            alphaSize <= q < final(cp).n ==> final(cp).m[q] == old(cp).m[q],
{
    let mut n: i32;
    let mut vec: i32;
    let mut i: i32;
    // p2 == 2^(n - minLen)
    let ghost mut p2: int = 1;

    /* C, huffman.c:160-165
   vec = 0;
   for (n = minLen; n <= maxLen; n++) {
      for (i = 0; i < alphaSize; i++)
         if (length[i] == n) { code[i] = vec; vec++; };
      vec <<= 1;
   }
    */
    vec = 0;
    n = minLen;
    proof {
        lemma2_to64();
    }
    while n <= maxLen
        invariant
            1 <= alphaSize <= 258,
            1 <= minLen <= n <= maxLen + 1,
            maxLen <= 20,
            p2 == pow2((n - minLen) as nat),
            0 <= vec <= 516 * (p2 - 1),
            cp.wf(),
            cp.base == code,
            cp.n == old(cp).n,
            alphaSize <= cp.n,
            forall|q: int|
                #![trigger cp.m[q]]
                alphaSize <= q < cp.n ==> cp.m[q] == old(cp).m[q],
            lp.wf(),
            lp.base == length,
            alphaSize <= lp.n,
            forall|q: int|
                #![trigger lp.m[q]]
                0 <= q < alphaSize ==> lp.init(q) && minLen <= lp.val(q) <= maxLen,
            forall|q: int|
                #![trigger cp.m[q]]
                0 <= q < alphaSize && lp.val(q) < n ==> cp.init(q) && 0 <= cp.val(q)
                    < 0x2000_0000,
        decreases maxLen + 1 - n,
    {
        proof {
            lemma2_to64();
            assert(1 <= p2 <= 0x8_0000);
        }
        i = 0;
        while i < alphaSize
            invariant
                1 <= alphaSize <= 258,
                1 <= minLen <= n <= maxLen,
                maxLen <= 20,
                1 <= p2 <= 0x8_0000,
                0 <= i <= alphaSize,
                0 <= vec <= 516 * (p2 - 1) + i,
                cp.wf(),
                cp.base == code,
                cp.n == old(cp).n,
                alphaSize <= cp.n,
                forall|q: int|
                    #![trigger cp.m[q]]
                    alphaSize <= q < cp.n ==> cp.m[q] == old(cp).m[q],
                lp.wf(),
                lp.base == length,
                alphaSize <= lp.n,
                forall|q: int|
                    #![trigger lp.m[q]]
                    0 <= q < alphaSize ==> lp.init(q) && minLen <= lp.val(q) <= maxLen,
                forall|q: int|
                    #![trigger cp.m[q]]
                    0 <= q < alphaSize && (lp.val(q) < n || (lp.val(q) == n && q < i))
                        ==> cp.init(q) && 0 <= cp.val(q) < 0x2000_0000,
            decreases alphaSize - i,
        {
            // C: length[i] == n compares the UChar promoted to int
            if rd(length, i as usize, Tracked(lp)) as i32 == n {
                wr(code, i as usize, vec, Tracked(cp));
                vec += 1;
            }
            i += 1;
        }
        // C: vec <<= 1 on an int; no shift into or past the sign bit
        assert(0 <= vec <= 0x3fff_ffff);
        assert((vec << 1i32) == vec * 2) by (bit_vector)
            requires
                0 <= vec <= 0x3fff_ffff,
        ;
        vec <<= 1;
        proof {
            p2 = 2 * p2;
            assert(p2 == pow2((n + 1 - minLen) as nat));
        }
        n += 1;
    }
}

// ---------------------------------------------------------------------------
// BZ2_hbCreateDecodeTables
// ---------------------------------------------------------------------------

pub const BZ_MAX_CODE_LEN: i32 = 23;

/// What the decoder needs of one group's tables: the index into perm that
/// GET_MTF_VAL computes for a code of length zn (minLen <= zn <= 20) whose
/// value is at most limit[zn] stays below alphaSize, and perm[0..alphaSize)
/// holds symbols below alphaSize.
pub open spec fn tables_ok(
    limp: Arr<i32>,
    basep: Arr<i32>,
    permp: Arr<i32>,
    minLen: int,
    alphaSize: int,
) -> bool {
    &&& forall|k: int|
        #![trigger limp.m[k]]
        0 <= k < 23 ==> limp.init(k) && -0x2000_0000 <= limp.val(k) <= 0x2000_0000
    &&& forall|k: int|
        #![trigger basep.m[k]]
        0 <= k < 23 ==> basep.init(k) && -0x2000_0000 <= basep.val(k) <= 0x2000_0000
    &&& forall|zn: int|
        minLen <= zn <= 20 ==> #[trigger] limp.val(zn) - basep.val(zn) < alphaSize
    &&& forall|k: int|
        #![trigger permp.m[k]]
        0 <= k < alphaSize ==> permp.init(k) && 0 <= permp.val(k) < alphaSize
}

#[verifier::opaque]
pub open spec fn lim_step(limp: Arr<i32>, ln: spec_fn(int) -> int, alphaSize: int, k: int) -> bool {
    limp.val(k) + 1 == 2 * (limp.val(k - 1) + 1) + cnt_le(ln, alphaSize, k) - cnt_le(
        ln,
        alphaSize,
        k - 1,
    )
}

proof fn lemma_decode_tables_ok(
    limp: Arr<i32>,
    basep: Arr<i32>,
    permp: Arr<i32>,
    ln: spec_fn(int) -> int,
    minLen: int,
    maxLen: int,
    alphaSize: int,
)
    requires
        1 <= alphaSize <= 258,
        1 <= minLen <= maxLen <= 20,
        forall|k: int| #![trigger basep.m[k]] 0 <= k < 23 ==> basep.init(k),
        forall|k: int|
            #![trigger basep.m[k]]
            (0 <= k <= minLen || maxLen < k < 23) ==> basep.val(k) == cnt_le(ln, alphaSize, k - 1),
        forall|k: int|
            #![trigger basep.m[k]]
            minLen < k <= maxLen ==> basep.val(k) == 2 * (limp.val(k - 1) + 1) - cnt_le(
                ln,
                alphaSize,
                k - 1,
            ),
        forall|k: int| #![trigger limp.m[k]] 0 <= k < 23 ==> limp.init(k),
        forall|k: int|
            #![trigger limp.m[k]]
            (0 <= k < minLen || maxLen < k < 23) ==> limp.val(k) == 0,
        forall|k: int|
            #![trigger limp.m[k]]
            minLen <= k <= maxLen ==> 0 <= limp.val(k) + 1 <= 258 * p2(k - minLen + 1) - 258,
        limp.val(minLen) + 1 == cnt_le(ln, alphaSize, minLen) - cnt_le(ln, alphaSize, minLen - 1),
        forall|k: int| minLen < k <= maxLen ==> #[trigger] lim_step(limp, ln, alphaSize, k),
        forall|k: int|
            #![trigger permp.m[k]]
            0 <= k < alphaSize ==> permp.init(k) && 0 <= permp.val(k) < alphaSize,
    ensures
        tables_ok(limp, basep, permp, minLen, alphaSize),
{
    lemma_p2_bound(19, 20);
    assert forall|zn: int|
        minLen <= zn <= 20 implies #[trigger] limp.val(zn) - basep.val(zn) < alphaSize by {
        lemma_cnt_le_bound(ln, alphaSize, zn);
        lemma_cnt_le_bound(ln, alphaSize, zn - 1);
        if minLen < zn <= maxLen {
            assert(lim_step(limp, ln, alphaSize, zn));
            reveal(lim_step);
        }
    }
    assert forall|k: int|
        #![trigger basep.m[k]]
        0 <= k < 23 implies basep.init(k) && -0x2000_0000 <= basep.val(k) <= 0x2000_0000 by {
        lemma_cnt_le_bound(ln, alphaSize, k - 1);
        if minLen < k <= maxLen {
            lemma_p2_bound(k - 1 - minLen + 1, 19);
        }
    }
    assert forall|k: int|
        #![trigger limp.m[k]]
        0 <= k < 23 implies limp.init(k) && -0x2000_0000 <= limp.val(k) <= 0x2000_0000 by {
        if minLen <= k <= maxLen {
            lemma_p2_bound(k - minLen + 1, 20);
        }
    }
}

/* C, huffman.c:170-200
/*---------------------------------------------------*/
void BZ2_hbCreateDecodeTables ( Int32 *limit,
                                Int32 *base,
                                Int32 *perm,
                                UChar *length,
                                Int32 minLen,
                                Int32 maxLen,
                                Int32 alphaSize )
{
   Int32 pp, i, j, vec;
*/
pub fn BZ2_hbCreateDecodeTables(
    limit: *mut i32,
    base: *mut i32,
    perm: *mut i32,
    length: *mut u8,
    minLen: i32,
    maxLen: i32,
    alphaSize: i32,
    Tracked(limp): Tracked<&mut Arr<i32>>,
    Tracked(basep): Tracked<&mut Arr<i32>>,
    Tracked(permp): Tracked<&mut Arr<i32>>,
    Tracked(lp): Tracked<&Arr<u8>>,
)
    requires
        1 <= alphaSize <= 258,
        1 <= minLen <= maxLen <= 20,
        old(limp).wf(),
        old(limp).base == limit,
        23 <= old(limp).n,
        old(basep).wf(),
        old(basep).base == base,
        23 <= old(basep).n,
        old(permp).wf(),
        old(permp).base == perm,
        alphaSize <= old(permp).n,
        lp.wf(),
        lp.base == length,
        alphaSize <= lp.n,
        forall|q: int|
            #![trigger lp.m[q]]
            0 <= q < alphaSize ==> lp.init(q) && minLen <= lp.val(q) <= maxLen,
    ensures
        final(limp).wf(),
        final(limp).base == limit,
        final(limp).n == old(limp).n,
        final(basep).wf(),
        final(basep).base == base,
        final(basep).n == old(basep).n,
        final(permp).wf(),
        final(permp).base == perm,
        final(permp).n == old(permp).n,
        forall|q: int|
            #![trigger final(limp).m[q]]
            23 <= q < final(limp).n ==> final(limp).m[q] == old(limp).m[q],
        forall|q: int|
            #![trigger final(basep).m[q]]
            23 <= q < final(basep).n ==> final(basep).m[q] == old(basep).m[q],
        forall|q: int|
            #![trigger final(permp).m[q]]
            alphaSize <= q < final(permp).n ==> final(permp).m[q] == old(permp).m[q],
        tables_ok(*final(limp), *final(basep), *final(permp), minLen as int, alphaSize as int),
{
    let ghost ln = |k: int| lp.val(k) as int;
    let mut pp: i32;
    let mut i: i32;
    let mut j: i32;
    let mut vec: i32;

    /* C, huffman.c:180-183
   pp = 0;
   for (i = minLen; i <= maxLen; i++)
      for (j = 0; j < alphaSize; j++)
         if (length[j] == i) { perm[pp] = j; pp++; };
    */
    pp = 0;
    proof {
        lemma_cnt_le_all(ln, alphaSize as int, minLen as int, maxLen as int);
    }
    i = minLen;
    while i <= maxLen
        invariant
            1 <= alphaSize <= 258,
            1 <= minLen <= i <= maxLen + 1,
            maxLen <= 20,
            lp.wf(),
            lp.base == length,
            alphaSize <= lp.n,
            forall|q: int|
                #![trigger lp.m[q]]
                0 <= q < alphaSize ==> lp.init(q) && minLen <= lp.val(q) <= maxLen,
            ln == (|k: int| lp.val(k) as int),
            permp.wf(),
            permp.base == perm,
            permp.n == old(permp).n,
            alphaSize <= permp.n,
            forall|q: int|
                #![trigger permp.m[q]]
                alphaSize <= q < permp.n ==> permp.m[q] == old(permp).m[q],
            pp == cnt_le(ln, alphaSize as int, i - 1),
            0 <= pp <= alphaSize,
            forall|k: int|
                #![trigger permp.m[k]]
                0 <= k < pp ==> permp.init(k) && 0 <= permp.val(k) < alphaSize,
        decreases maxLen + 1 - i,
    {
        proof {
            lemma_cnt_le_bound(ln, alphaSize as int, i as int);
            lemma_cnt_le_step(ln, alphaSize as int, i as int);
            lemma_cnt_eq_bound(ln, alphaSize as int, i as int);
        }
        j = 0;
        while j < alphaSize
            invariant
                1 <= alphaSize <= 258,
                1 <= minLen <= i <= maxLen,
                maxLen <= 20,
                0 <= j <= alphaSize,
                lp.wf(),
                lp.base == length,
                alphaSize <= lp.n,
                forall|q: int|
                    #![trigger lp.m[q]]
                    0 <= q < alphaSize ==> lp.init(q) && minLen <= lp.val(q) <= maxLen,
                ln == (|k: int| lp.val(k) as int),
                permp.wf(),
                permp.base == perm,
                permp.n == old(permp).n,
                alphaSize <= permp.n,
                forall|q: int|
                    #![trigger permp.m[q]]
                    alphaSize <= q < permp.n ==> permp.m[q] == old(permp).m[q],
                pp == cnt_le(ln, alphaSize as int, i - 1) + cnt_eq(ln, j as int, i as int),
                cnt_le(ln, alphaSize as int, i - 1) + cnt_eq(ln, alphaSize as int, i as int)
                    == cnt_le(ln, alphaSize as int, i as int),
                cnt_le(ln, alphaSize as int, i as int) <= alphaSize,
                0 <= pp <= alphaSize,
                forall|k: int|
                    #![trigger permp.m[k]]
                    0 <= k < pp ==> permp.init(k) && 0 <= permp.val(k) < alphaSize,
            decreases alphaSize - j,
        {
            proof {
                lemma_cnt_eq_mono(ln, j as int + 1, alphaSize as int, i as int);
            }
            if rd(length, j as usize, Tracked(lp)) as i32 == i {
                assert(ln(j as int) == i);
                assert(cnt_eq(ln, j + 1, i as int) == cnt_eq(ln, j as int, i as int) + 1);
                wr(perm, pp as usize, j, Tracked(permp));
                pp = pp + 1;
            }
            j = j + 1;
        }
        i = i + 1;
    }
    proof {
        lemma_cnt_le_all(ln, alphaSize as int, minLen as int, maxLen as int);
    }

    /* C, huffman.c:185
   for (i = 0; i < BZ_MAX_CODE_LEN; i++) base[i] = 0;
    */
    i = 0;
    while i < BZ_MAX_CODE_LEN
        invariant
            0 <= i <= 23,
            basep.wf(),
            basep.base == base,
            basep.n == old(basep).n,
            23 <= basep.n,
            forall|q: int|
                #![trigger basep.m[q]]
                23 <= q < basep.n ==> basep.m[q] == old(basep).m[q],
            forall|k: int| #![trigger basep.m[k]] 0 <= k < i ==> basep.init(k) && basep.val(k) == 0,
        decreases 23 - i,
    {
        wr(base, i as usize, 0, Tracked(basep));
        i = i + 1;
    }

    /* C, huffman.c:186
   for (i = 0; i < alphaSize; i++) base[length[i]+1]++;
    */
    i = 0;
    while i < alphaSize
        invariant
            1 <= alphaSize <= 258,
            0 <= i <= alphaSize,
            1 <= minLen <= maxLen <= 20,
            lp.wf(),
            lp.base == length,
            alphaSize <= lp.n,
            forall|q: int|
                #![trigger lp.m[q]]
                0 <= q < alphaSize ==> lp.init(q) && minLen <= lp.val(q) <= maxLen,
            ln == (|k: int| lp.val(k) as int),
            basep.wf(),
            basep.base == base,
            basep.n == old(basep).n,
            23 <= basep.n,
            forall|q: int|
                #![trigger basep.m[q]]
                23 <= q < basep.n ==> basep.m[q] == old(basep).m[q],
            forall|k: int| #![trigger basep.m[k]] 0 <= k < 23 ==> basep.init(k),
            basep.val(0) == 0,
            forall|k: int|
                #![trigger basep.m[k]]
                1 <= k < 23 ==> basep.val(k) == cnt_eq(ln, i as int, k - 1),
        decreases alphaSize - i,
    {
        let li = rd(length, i as usize, Tracked(lp)) as i32;
        let b = rd(base, (li + 1) as usize, Tracked(basep));
        proof {
            lemma_cnt_eq_bound(ln, i as int, li as int);
        }
        wr(base, (li + 1) as usize, b + 1, Tracked(basep));
        i = i + 1;
    }

    /* C, huffman.c:188
   for (i = 1; i < BZ_MAX_CODE_LEN; i++) base[i] += base[i-1];
    */
    proof {
        lemma_cnt_le_mono(ln, alphaSize as int, -1, minLen - 1);
        lemma_cnt_le_bound(ln, alphaSize as int, -1);
    }
    i = 1;
    while i < BZ_MAX_CODE_LEN
        invariant
            1 <= alphaSize <= 258,
            1 <= i <= 23,
            1 <= minLen <= maxLen <= 20,
            lp.wf(),
            lp.base == length,
            alphaSize <= lp.n,
            forall|q: int|
                #![trigger lp.m[q]]
                0 <= q < alphaSize ==> lp.init(q) && minLen <= lp.val(q) <= maxLen,
            ln == (|k: int| lp.val(k) as int),
            basep.wf(),
            basep.base == base,
            basep.n == old(basep).n,
            23 <= basep.n,
            forall|q: int|
                #![trigger basep.m[q]]
                23 <= q < basep.n ==> basep.m[q] == old(basep).m[q],
            forall|k: int| #![trigger basep.m[k]] 0 <= k < 23 ==> basep.init(k),
            forall|k: int|
                #![trigger basep.m[k]]
                0 <= k < i ==> basep.val(k) == cnt_le(ln, alphaSize as int, k - 1),
            forall|k: int|
                #![trigger basep.m[k]]
                i <= k < 23 ==> basep.val(k) == cnt_eq(ln, alphaSize as int, k - 1),
        decreases 23 - i,
    {
        proof {
            lemma_cnt_le_step(ln, alphaSize as int, i - 1);
            lemma_cnt_le_bound(ln, alphaSize as int, i as int - 1);
            lemma_cnt_le_bound(ln, alphaSize as int, i as int - 2);
        }
        let b = rd(base, i as usize, Tracked(basep));
        let b1 = rd(base, (i - 1) as usize, Tracked(basep));
        wr(base, i as usize, b + b1, Tracked(basep));
        i = i + 1;
    }

    /* C, huffman.c:190-191
   for (i = 0; i < BZ_MAX_CODE_LEN; i++) limit[i] = 0;
   vec = 0;
    */
    i = 0;
    while i < BZ_MAX_CODE_LEN
        invariant
            0 <= i <= 23,
            limp.wf(),
            limp.base == limit,
            limp.n == old(limp).n,
            23 <= limp.n,
            forall|q: int|
                #![trigger limp.m[q]]
                23 <= q < limp.n ==> limp.m[q] == old(limp).m[q],
            forall|k: int| #![trigger limp.m[k]] 0 <= k < i ==> limp.init(k) && limp.val(k) == 0,
        decreases 23 - i,
    {
        wr(limit, i as usize, 0, Tracked(limp));
        i = i + 1;
    }
    vec = 0;
    proof {
        reveal_with_fuel(p2, 2);
    }

    /* C, huffman.c:193-197
   for (i = minLen; i <= maxLen; i++) {
      vec += (base[i+1] - base[i]);
      limit[i] = vec-1;
      vec <<= 1;
   }
    */
    i = minLen;
    while i <= maxLen
        invariant
            1 <= alphaSize <= 258,
            1 <= minLen <= i <= maxLen + 1,
            maxLen <= 20,
            lp.wf(),
            lp.base == length,
            alphaSize <= lp.n,
            forall|q: int|
                #![trigger lp.m[q]]
                0 <= q < alphaSize ==> lp.init(q) && minLen <= lp.val(q) <= maxLen,
            ln == (|k: int| lp.val(k) as int),
            basep.wf(),
            basep.base == base,
            basep.n == old(basep).n,
            23 <= basep.n,
            forall|q: int|
                #![trigger basep.m[q]]
                23 <= q < basep.n ==> basep.m[q] == old(basep).m[q],
            forall|k: int| #![trigger basep.m[k]] 0 <= k < 23 ==> basep.init(k),
            forall|k: int|
                #![trigger basep.m[k]]
                0 <= k < 23 ==> basep.val(k) == cnt_le(ln, alphaSize as int, k - 1),
            limp.wf(),
            limp.base == limit,
            limp.n == old(limp).n,
            23 <= limp.n,
            forall|q: int|
                #![trigger limp.m[q]]
                23 <= q < limp.n ==> limp.m[q] == old(limp).m[q],
            forall|k: int| #![trigger limp.m[k]] 0 <= k < 23 ==> limp.init(k),
            forall|k: int|
                #![trigger limp.m[k]]
                (0 <= k < minLen || i <= k < 23) ==> limp.val(k) == 0,
            i == minLen ==> vec == 0,
            i > minLen ==> vec == 2 * (limp.val(i - 1) + 1),
            0 <= vec <= 258 * p2(i - minLen + 1) - 516,
            forall|k: int|
                #![trigger limp.m[k]]
                minLen <= k < i ==> 0 <= limp.val(k) + 1 <= 258 * p2(k - minLen + 1) - 258,
            limp.val(minLen as int) + 1 == cnt_le(ln, alphaSize as int, minLen as int)
                - cnt_le(ln, alphaSize as int, minLen - 1) || i == minLen,
            forall|k: int|
                minLen < k < i ==> #[trigger] lim_step(*limp, ln, alphaSize as int, k),
        decreases maxLen + 1 - i,
    {
        let ghost lim0 = *limp;
        proof {
            lemma_cnt_le_step(ln, alphaSize as int, i as int);
            lemma_cnt_le_bound(ln, alphaSize as int, i as int);
            lemma_cnt_le_bound(ln, alphaSize as int, i as int - 1);
            lemma_cnt_le_mono(ln, alphaSize as int, i as int - 1, i as int);
            lemma_p2_step(i - minLen + 1);
            lemma_p2_bound(i - minLen + 1, 20);
        }
        let b1 = rd(base, (i + 1) as usize, Tracked(basep));
        let b0 = rd(base, i as usize, Tracked(basep));
        vec = vec + (b1 - b0);
        wr(limit, i as usize, vec - 1, Tracked(limp));
        proof {
            assert forall|k: int| minLen < k < i + 1 implies #[trigger] lim_step(
                *limp,
                ln,
                alphaSize as int,
                k,
            ) by {
                reveal(lim_step);
                if k < i {
                    assert(lim_step(lim0, ln, alphaSize as int, k));
                }
            }
        }
        // vec <<= 1: a signed shift; C UB if vec * 2 does not fit
        assert(0 <= vec * 2 <= i32::MAX);
        proof {
            lemma_shl1(vec);
        }
        vec = vec << 1u32;
        i = i + 1;
    }

    /* C, huffman.c:198-199
   for (i = minLen + 1; i <= maxLen; i++)
      base[i] = ((limit[i-1] + 1) << 1) - base[i];
    */
    i = minLen + 1;
    while i <= maxLen
        invariant
            1 <= alphaSize <= 258,
            1 <= minLen < i <= maxLen + 1,
            maxLen <= 20,
            lp.wf(),
            lp.base == length,
            alphaSize <= lp.n,
            forall|q: int|
                #![trigger lp.m[q]]
                0 <= q < alphaSize ==> lp.init(q) && minLen <= lp.val(q) <= maxLen,
            ln == (|k: int| lp.val(k) as int),
            basep.wf(),
            basep.base == base,
            basep.n == old(basep).n,
            23 <= basep.n,
            forall|q: int|
                #![trigger basep.m[q]]
                23 <= q < basep.n ==> basep.m[q] == old(basep).m[q],
            forall|k: int| #![trigger basep.m[k]] 0 <= k < 23 ==> basep.init(k),
            forall|k: int|
                #![trigger basep.m[k]]
                (0 <= k <= minLen || i <= k < 23) ==> basep.val(k) == cnt_le(ln, alphaSize as int, k - 1),
            forall|k: int|
                #![trigger basep.m[k]]
                minLen < k < i ==> basep.val(k) == 2 * (limp.val(k - 1) + 1) - cnt_le(
                    ln,
                    alphaSize as int,
                    k - 1,
                ),
            limp.wf(),
            limp.base == limit,
            limp.n == old(limp).n,
            23 <= limp.n,
            forall|q: int|
                #![trigger limp.m[q]]
                23 <= q < limp.n ==> limp.m[q] == old(limp).m[q],
            forall|k: int| #![trigger limp.m[k]] 0 <= k < 23 ==> limp.init(k),
            forall|k: int|
                #![trigger limp.m[k]]
                (0 <= k < minLen || maxLen < k < 23) ==> limp.val(k) == 0,
            forall|k: int|
                #![trigger limp.m[k]]
                minLen <= k <= maxLen ==> 0 <= limp.val(k) + 1 <= 258 * p2(k - minLen + 1) - 258,
            limp.val(minLen as int) + 1 == cnt_le(ln, alphaSize as int, minLen as int)
                - cnt_le(ln, alphaSize as int, minLen - 1),
            forall|k: int|
                minLen < k <= maxLen ==> #[trigger] lim_step(*limp, ln, alphaSize as int, k),
        decreases maxLen + 1 - i,
    {
        proof {
            lemma_p2_bound(i - 1 - minLen + 1, 20);
            lemma_cnt_le_bound(ln, alphaSize as int, i as int - 1);
        }
        let l1 = rd(limit, (i - 1) as usize, Tracked(limp));
        // (limit[i-1] + 1) << 1: a signed shift
        assert(0 <= (l1 + 1) * 2 <= i32::MAX);
        proof {
            lemma_shl1((l1 + 1) as i32);
        }
        let sh = (l1 + 1) << 1u32;
        let b = rd(base, i as usize, Tracked(basep));
        wr(base, i as usize, sh - b, Tracked(basep));
        i = i + 1;
    }
    proof {
        lemma_decode_tables_ok(*limp, *basep, *permp, ln, minLen as int, maxLen as int, alphaSize as int);
    }
}

} // verus!
