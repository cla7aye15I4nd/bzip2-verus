// mainGtU (blocksort.c:344-469 of the patched tree build/blocksort/src),
// translated statement by statement. The C is in the comments, with
// file:line, above the Rust that translates it.
use crate::arr::*;
use crate::spec::*;
use vstd::prelude::*;
use vstd::raw_ptr::*;

verus! {

broadcast use {vstd::raw_ptr::group_raw_ptr_axioms, vstd::layout::layout_of_primitives};

/// The most that one call of mainGtU takes off the budget: the number of
/// rounds of its do-while loop, k = nblock + 8, nblock, ..., while k >= 0.
pub open spec fn gtu_cost(nblock: int) -> int {
    (nblock + 8) / 8 + 1
}

pub open spec fn gtu_step_pos(pos: int, nblock: int) -> int {
    if pos + 8 >= nblock {
        pos + 8 - nblock
    } else {
        pos + 8
    }
}

pub open spec fn gtu_round_pos(i: int, nblock: int, t: nat) -> int
    decreases t,
{
    if t == 0 {
        i + 12
    } else {
        gtu_step_pos(gtu_round_pos(i, nblock, (t - 1) as nat), nblock)
    }
}

pub open spec fn gtu_pair(ba: Arr<u8>, qa: Arr<u16>, nblock: int, i: int, idx: int) -> (u8, u16) {
    if idx < 12 {
        (ba.val(i + idx), 0u16)
    } else {
        let t = ((idx - 12) / 8) as nat;
        let s = (idx - 12) % 8;
        let p = gtu_round_pos(i, nblock, t);
        (ba.val(p + s), qa.val(p + s))
    }
}

pub open spec fn gtu_len(nblock: int) -> int {
    12 + 8 * gtu_cost(nblock)
}

pub open spec fn pair_gt(a: (u8, u16), b: (u8, u16)) -> bool {
    a.0 > b.0 || (a.0 == b.0 && a.1 > b.1)
}

#[verifier::opaque]
pub open spec fn lex_gt_from(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    i1: int,
    i2: int,
    k: int,
) -> bool
    decreases (if k < gtu_len(nblock) { gtu_len(nblock) - k } else { 0 }),
{
    if k >= gtu_len(nblock) {
        false
    } else {
        let a = gtu_pair(ba, qa, nblock, i1, k);
        let b = gtu_pair(ba, qa, nblock, i2, k);
        if a != b {
            pair_gt(a, b)
        } else {
            lex_gt_from(ba, qa, nblock, i1, i2, k + 1)
        }
    }
}

/// The strict weak ordering computed by mainGtU for fixed block, quadrant, nblock.
pub open spec fn gtu_gt(ba: Arr<u8>, qa: Arr<u16>, nblock: int, i1: int, i2: int) -> bool {
    lex_gt_from(ba, qa, nblock, i1, i2, 0)
}

proof fn lemma_lex_step_12(ba: Arr<u8>, qa: Arr<u16>, nblock: int, i1: int, i2: int, s: int)
    requires
        0 <= s < 12,
        nb_ok(nblock),
    ensures
        ba.val(i1 + s) != ba.val(i2 + s) ==> lex_gt_from(ba, qa, nblock, i1, i2, s) == (ba.val(i1 + s) > ba.val(i2 + s)),
        ba.val(i1 + s) == ba.val(i2 + s) ==> lex_gt_from(ba, qa, nblock, i1, i2, s) == lex_gt_from(ba, qa, nblock, i1, i2, s + 1),
{
    reveal(lex_gt_from);
}

proof fn lemma_lex_step_loop(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    i1: int,
    i2: int,
    t: nat,
    s: int,
    p1: int,
    p2: int,
)
    requires
        0 <= s < 8,
        nb_ok(nblock),
        t < gtu_cost(nblock),
        p1 == gtu_round_pos(i1, nblock, t),
        p2 == gtu_round_pos(i2, nblock, t),
    ensures
        ba.val(p1 + s) != ba.val(p2 + s) ==> lex_gt_from(ba, qa, nblock, i1, i2, 12 + 8 * t + s) == (ba.val(p1 + s) > ba.val(p2 + s)),
        ba.val(p1 + s) == ba.val(p2 + s) && qa.val(p1 + s) != qa.val(p2 + s) ==> lex_gt_from(ba, qa, nblock, i1, i2, 12 + 8 * t + s) == (qa.val(p1 + s) > qa.val(p2 + s)),
        ba.val(p1 + s) == ba.val(p2 + s) && qa.val(p1 + s) == qa.val(p2 + s) ==> lex_gt_from(ba, qa, nblock, i1, i2, 12 + 8 * t + s) == lex_gt_from(ba, qa, nblock, i1, i2, 12 + 8 * t + s + 1),
{
    reveal(lex_gt_from);
    let idx = 12 + 8 * t + s;
    assert((idx - 12) / 8 == t && (idx - 12) % 8 == s);
}

proof fn lemma_lex_end(ba: Arr<u8>, qa: Arr<u16>, nblock: int, i1: int, i2: int)
    ensures
        !lex_gt_from(ba, qa, nblock, i1, i2, gtu_len(nblock)),
{
    reveal(lex_gt_from);
}

pub proof fn lemma_lex_le_trans(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    i1: int,
    i2: int,
    i3: int,
    k: int,
)
    requires
        !lex_gt_from(ba, qa, nblock, i1, i2, k),
        !lex_gt_from(ba, qa, nblock, i2, i3, k),
    ensures
        !lex_gt_from(ba, qa, nblock, i1, i3, k),
    decreases (if k < gtu_len(nblock) { gtu_len(nblock) - k } else { 0 }),
{
    reveal(lex_gt_from);
    if k < gtu_len(nblock) {
        let a = gtu_pair(ba, qa, nblock, i1, k);
        let b = gtu_pair(ba, qa, nblock, i2, k);
        let c = gtu_pair(ba, qa, nblock, i3, k);
        if a == b && b == c {
            lemma_lex_le_trans(ba, qa, nblock, i1, i2, i3, k + 1);
        }
    }
}

pub proof fn lemma_gtu_le_trans(
    ba: Arr<u8>,
    qa: Arr<u16>,
    nblock: int,
    i1: int,
    i2: int,
    i3: int,
)
    requires
        !gtu_gt(ba, qa, nblock, i1, i2),
        !gtu_gt(ba, qa, nblock, i2, i3),
    ensures
        !gtu_gt(ba, qa, nblock, i1, i3),
{
    lemma_lex_le_trans(ba, qa, nblock, i1, i2, i3, 0);
}

pub proof fn lemma_lex_irrefl(ba: Arr<u8>, qa: Arr<u16>, nblock: int, i: int, k: int)
    ensures
        !lex_gt_from(ba, qa, nblock, i, i, k),
    decreases (if k < gtu_len(nblock) { gtu_len(nblock) - k } else { 0 }),
{
    reveal(lex_gt_from);
    if k < gtu_len(nblock) {
        lemma_lex_irrefl(ba, qa, nblock, i, k + 1);
    }
}

pub proof fn lemma_gtu_irrefl(ba: Arr<u8>, qa: Arr<u16>, nblock: int, i: int)
    ensures
        !gtu_gt(ba, qa, nblock, i, i),
{
    lemma_lex_irrefl(ba, qa, nblock, i, 0);
}

pub proof fn lemma_lex_asym(ba: Arr<u8>, qa: Arr<u16>, nblock: int, i1: int, i2: int, k: int)
    requires
        lex_gt_from(ba, qa, nblock, i1, i2, k),
    ensures
        !lex_gt_from(ba, qa, nblock, i2, i1, k),
    decreases (if k < gtu_len(nblock) { gtu_len(nblock) - k } else { 0 }),
{
    reveal(lex_gt_from);
    if k < gtu_len(nblock) {
        let a = gtu_pair(ba, qa, nblock, i1, k);
        let b = gtu_pair(ba, qa, nblock, i2, k);
        if a == b {
            lemma_lex_asym(ba, qa, nblock, i1, i2, k + 1);
        }
    }
}

pub proof fn lemma_gtu_asym(ba: Arr<u8>, qa: Arr<u16>, nblock: int, i1: int, i2: int)
    requires
        gtu_gt(ba, qa, nblock, i1, i2),
    ensures
        !gtu_gt(ba, qa, nblock, i2, i1),
{
    lemma_lex_asym(ba, qa, nblock, i1, i2, 0);
}

/* C, blocksort.c:344-356
/*---------------------------------------------*/
static
__inline__
Bool mainGtU ( UInt32  i1,
               UInt32  i2,
               UChar*  block,
               UInt16* quadrant,
               UInt32  nblock,
               Int32*  budget )
{
   Int32  k;
   UChar  c1, c2;
   UInt16 s1, s2;
*/
// `Int32* budget` points to a local of BZ2_blockSort: `&mut i32`. The result
// `Bool` (unsigned char, 0 or 1) is `bool`.
#[verifier::rlimit(30)]
pub fn mainGtU(
    i1_in: u32,
    i2_in: u32,
    block: *mut u8,
    quadrant: *mut u16,
    nblock: u32,
    budget: &mut i32,
    Tracked(ba): Tracked<&Arr<u8>>,
    Tracked(qa): Tracked<&Arr<u16>>,
) -> (r: bool)
    requires
        bq_ok(*ba, block, *qa, quadrant, nblock as int),
        nb_ok(nblock as int),
        i1_in <= nblock + 14,
        i2_in <= nblock + 14,
        i1_in != i2_in,
        *old(budget) >= i32::MIN + gtu_cost(nblock as int),
    ensures
        *old(budget) - gtu_cost(nblock as int) <= *final(budget) <= *old(budget),
        r == gtu_gt(*ba, *qa, nblock as int, i1_in as int, i2_in as int),
{
    let ghost i1_0: int = i1_in as int;
    let ghost i2_0: int = i2_in as int;
    let mut i1: u32 = i1_in;
    let mut i2: u32 = i2_in;
    let mut k: i32;
    let mut c1: u8;
    let mut c2: u8;
    let mut s1: u16;
    let mut s2: u16;

    /* C, blocksort.c:358
   AssertD ( i1 != i2, "mainGtU" );
    */
    assert(i1 != i2);
    /* C, blocksort.c:359-362
   /* 1 */
   c1 = block[i1]; c2 = block[i2];
   if (c1 != c2) return (c1 > c2);
   i1++; i2++;
    */
    c1 = rd(block, i1 as usize, Tracked(ba));
    c2 = rd(block, i2 as usize, Tracked(ba));
    proof { lemma_lex_step_12(*ba, *qa, nblock as int, i1_0, i2_0, 0); }
    if c1 != c2 {
        return c1 > c2;
    }
    i1 = i1 + 1;
    i2 = i2 + 1;
    /* C, blocksort.c:363-366
   /* 2 */
   c1 = block[i1]; c2 = block[i2];
   if (c1 != c2) return (c1 > c2);
   i1++; i2++;
    */
    c1 = rd(block, i1 as usize, Tracked(ba));
    c2 = rd(block, i2 as usize, Tracked(ba));
    proof { lemma_lex_step_12(*ba, *qa, nblock as int, i1_0, i2_0, 1); }
    if c1 != c2 {
        return c1 > c2;
    }
    i1 = i1 + 1;
    i2 = i2 + 1;
    /* C, blocksort.c:367-370
   /* 3 */
   c1 = block[i1]; c2 = block[i2];
   if (c1 != c2) return (c1 > c2);
   i1++; i2++;
    */
    c1 = rd(block, i1 as usize, Tracked(ba));
    c2 = rd(block, i2 as usize, Tracked(ba));
    proof { lemma_lex_step_12(*ba, *qa, nblock as int, i1_0, i2_0, 2); }
    if c1 != c2 {
        return c1 > c2;
    }
    i1 = i1 + 1;
    i2 = i2 + 1;
    /* C, blocksort.c:371-374
   /* 4 */
   c1 = block[i1]; c2 = block[i2];
   if (c1 != c2) return (c1 > c2);
   i1++; i2++;
    */
    c1 = rd(block, i1 as usize, Tracked(ba));
    c2 = rd(block, i2 as usize, Tracked(ba));
    proof { lemma_lex_step_12(*ba, *qa, nblock as int, i1_0, i2_0, 3); }
    if c1 != c2 {
        return c1 > c2;
    }
    i1 = i1 + 1;
    i2 = i2 + 1;
    /* C, blocksort.c:375-378
   /* 5 */
   c1 = block[i1]; c2 = block[i2];
   if (c1 != c2) return (c1 > c2);
   i1++; i2++;
    */
    c1 = rd(block, i1 as usize, Tracked(ba));
    c2 = rd(block, i2 as usize, Tracked(ba));
    proof { lemma_lex_step_12(*ba, *qa, nblock as int, i1_0, i2_0, 4); }
    if c1 != c2 {
        return c1 > c2;
    }
    i1 = i1 + 1;
    i2 = i2 + 1;
    /* C, blocksort.c:379-382
   /* 6 */
   c1 = block[i1]; c2 = block[i2];
   if (c1 != c2) return (c1 > c2);
   i1++; i2++;
    */
    c1 = rd(block, i1 as usize, Tracked(ba));
    c2 = rd(block, i2 as usize, Tracked(ba));
    proof { lemma_lex_step_12(*ba, *qa, nblock as int, i1_0, i2_0, 5); }
    if c1 != c2 {
        return c1 > c2;
    }
    i1 = i1 + 1;
    i2 = i2 + 1;
    /* C, blocksort.c:383-386
   /* 7 */
   c1 = block[i1]; c2 = block[i2];
   if (c1 != c2) return (c1 > c2);
   i1++; i2++;
    */
    c1 = rd(block, i1 as usize, Tracked(ba));
    c2 = rd(block, i2 as usize, Tracked(ba));
    proof { lemma_lex_step_12(*ba, *qa, nblock as int, i1_0, i2_0, 6); }
    if c1 != c2 {
        return c1 > c2;
    }
    i1 = i1 + 1;
    i2 = i2 + 1;
    /* C, blocksort.c:387-390
   /* 8 */
   c1 = block[i1]; c2 = block[i2];
   if (c1 != c2) return (c1 > c2);
   i1++; i2++;
    */
    c1 = rd(block, i1 as usize, Tracked(ba));
    c2 = rd(block, i2 as usize, Tracked(ba));
    proof { lemma_lex_step_12(*ba, *qa, nblock as int, i1_0, i2_0, 7); }
    if c1 != c2 {
        return c1 > c2;
    }
    i1 = i1 + 1;
    i2 = i2 + 1;
    /* C, blocksort.c:391-394
   /* 9 */
   c1 = block[i1]; c2 = block[i2];
   if (c1 != c2) return (c1 > c2);
   i1++; i2++;
    */
    c1 = rd(block, i1 as usize, Tracked(ba));
    c2 = rd(block, i2 as usize, Tracked(ba));
    proof { lemma_lex_step_12(*ba, *qa, nblock as int, i1_0, i2_0, 8); }
    if c1 != c2 {
        return c1 > c2;
    }
    i1 = i1 + 1;
    i2 = i2 + 1;
    /* C, blocksort.c:395-398
   /* 10 */
   c1 = block[i1]; c2 = block[i2];
   if (c1 != c2) return (c1 > c2);
   i1++; i2++;
    */
    c1 = rd(block, i1 as usize, Tracked(ba));
    c2 = rd(block, i2 as usize, Tracked(ba));
    proof { lemma_lex_step_12(*ba, *qa, nblock as int, i1_0, i2_0, 9); }
    if c1 != c2 {
        return c1 > c2;
    }
    i1 = i1 + 1;
    i2 = i2 + 1;
    /* C, blocksort.c:399-402
   /* 11 */
   c1 = block[i1]; c2 = block[i2];
   if (c1 != c2) return (c1 > c2);
   i1++; i2++;
    */
    c1 = rd(block, i1 as usize, Tracked(ba));
    c2 = rd(block, i2 as usize, Tracked(ba));
    proof { lemma_lex_step_12(*ba, *qa, nblock as int, i1_0, i2_0, 10); }
    if c1 != c2 {
        return c1 > c2;
    }
    i1 = i1 + 1;
    i2 = i2 + 1;
    /* C, blocksort.c:403-406
   /* 12 */
   c1 = block[i1]; c2 = block[i2];
   if (c1 != c2) return (c1 > c2);
   i1++; i2++;
    */
    c1 = rd(block, i1 as usize, Tracked(ba));
    c2 = rd(block, i2 as usize, Tracked(ba));
    proof { lemma_lex_step_12(*ba, *qa, nblock as int, i1_0, i2_0, 11); }
    if c1 != c2 {
        return c1 > c2;
    }
    i1 = i1 + 1;
    i2 = i2 + 1;
    /* C, blocksort.c:408
   k = nblock + 8;
    */
    // UInt32 nblock + 8 (no wrap: nblock <= 899986), then converted to Int32.
    k = (nblock + 8) as i32;

    /* C, blocksort.c:410, 463-466
   do {
      ...
      k -= 8;
      (*budget)--;
   }
      while (k >= 0);
    */
    // Ghost: t rounds done; i1 and i2 at most nblock + 26 at the top.
    let ghost K = k as int;
    let ghost b0 = *budget as int;
    let ghost mut t: int = 0;
    assert(gtu_gt(*ba, *qa, nblock as int, i1_0, i2_0) == lex_gt_from(*ba, *qa, nblock as int, i1_0, i2_0, 12));
    loop
        invariant_except_break
            k >= 0,
        invariant
            bq_ok(*ba, block, *qa, quadrant, nblock as int),
            nb_ok(nblock as int),
            i1 <= nblock + 26,
            i2 <= nblock + 26,
            K == nblock + 8,
            b0 == *old(budget),
            b0 >= i32::MIN + gtu_cost(nblock as int),
            0 <= t <= gtu_cost(nblock as int),
            k == K - 8 * t,
            *budget == b0 - t,
            i1_0 == i1_in as int,
            i2_0 == i2_in as int,
            i1 as int == gtu_round_pos(i1_0, nblock as int, t as nat),
            i2 as int == gtu_round_pos(i2_0, nblock as int, t as nat),
            gtu_gt(*ba, *qa, nblock as int, i1_0, i2_0) == lex_gt_from(*ba, *qa, nblock as int, i1_0, i2_0, 12 + 8 * t),
        ensures
            t == gtu_cost(nblock as int),
        decreases k + 8,
    {
        let ghost base_idx: int = 12 + 8 * t;
        let ghost p1: int = i1 as int;
        let ghost p2: int = i2 as int;
        assert(base_idx + 7 < gtu_len(nblock as int));
        /* C, blocksort.c:411-416
      /* 1 */
      c1 = block[i1]; c2 = block[i2];
      if (c1 != c2) return (c1 > c2);
      s1 = quadrant[i1]; s2 = quadrant[i2];
      if (s1 != s2) return (s1 > s2);
      i1++; i2++;
        */
        proof { lemma_lex_step_loop(*ba, *qa, nblock as int, i1_0, i2_0, t as nat, 0, p1, p2); }
        c1 = rd(block, i1 as usize, Tracked(ba));
        c2 = rd(block, i2 as usize, Tracked(ba));
        if c1 != c2 {
            return c1 > c2;
        }
        s1 = rd(quadrant, i1 as usize, Tracked(qa));
        s2 = rd(quadrant, i2 as usize, Tracked(qa));
        if s1 != s2 {
            return s1 > s2;
        }
        i1 = i1 + 1;
        i2 = i2 + 1;
        /* C, blocksort.c:417-422
      /* 2 */
      c1 = block[i1]; c2 = block[i2];
      if (c1 != c2) return (c1 > c2);
      s1 = quadrant[i1]; s2 = quadrant[i2];
      if (s1 != s2) return (s1 > s2);
      i1++; i2++;
        */
        proof { lemma_lex_step_loop(*ba, *qa, nblock as int, i1_0, i2_0, t as nat, 1, p1, p2); }
        c1 = rd(block, i1 as usize, Tracked(ba));
        c2 = rd(block, i2 as usize, Tracked(ba));
        if c1 != c2 {
            return c1 > c2;
        }
        s1 = rd(quadrant, i1 as usize, Tracked(qa));
        s2 = rd(quadrant, i2 as usize, Tracked(qa));
        if s1 != s2 {
            return s1 > s2;
        }
        i1 = i1 + 1;
        i2 = i2 + 1;
        /* C, blocksort.c:423-428
      /* 3 */
      c1 = block[i1]; c2 = block[i2];
      if (c1 != c2) return (c1 > c2);
      s1 = quadrant[i1]; s2 = quadrant[i2];
      if (s1 != s2) return (s1 > s2);
      i1++; i2++;
        */
        proof { lemma_lex_step_loop(*ba, *qa, nblock as int, i1_0, i2_0, t as nat, 2, p1, p2); }
        c1 = rd(block, i1 as usize, Tracked(ba));
        c2 = rd(block, i2 as usize, Tracked(ba));
        if c1 != c2 {
            return c1 > c2;
        }
        s1 = rd(quadrant, i1 as usize, Tracked(qa));
        s2 = rd(quadrant, i2 as usize, Tracked(qa));
        if s1 != s2 {
            return s1 > s2;
        }
        i1 = i1 + 1;
        i2 = i2 + 1;
        /* C, blocksort.c:429-434
      /* 4 */
      c1 = block[i1]; c2 = block[i2];
      if (c1 != c2) return (c1 > c2);
      s1 = quadrant[i1]; s2 = quadrant[i2];
      if (s1 != s2) return (s1 > s2);
      i1++; i2++;
        */
        proof { lemma_lex_step_loop(*ba, *qa, nblock as int, i1_0, i2_0, t as nat, 3, p1, p2); }
        c1 = rd(block, i1 as usize, Tracked(ba));
        c2 = rd(block, i2 as usize, Tracked(ba));
        if c1 != c2 {
            return c1 > c2;
        }
        s1 = rd(quadrant, i1 as usize, Tracked(qa));
        s2 = rd(quadrant, i2 as usize, Tracked(qa));
        if s1 != s2 {
            return s1 > s2;
        }
        i1 = i1 + 1;
        i2 = i2 + 1;
        /* C, blocksort.c:435-440
      /* 5 */
      c1 = block[i1]; c2 = block[i2];
      if (c1 != c2) return (c1 > c2);
      s1 = quadrant[i1]; s2 = quadrant[i2];
      if (s1 != s2) return (s1 > s2);
      i1++; i2++;
        */
        proof { lemma_lex_step_loop(*ba, *qa, nblock as int, i1_0, i2_0, t as nat, 4, p1, p2); }
        c1 = rd(block, i1 as usize, Tracked(ba));
        c2 = rd(block, i2 as usize, Tracked(ba));
        if c1 != c2 {
            return c1 > c2;
        }
        s1 = rd(quadrant, i1 as usize, Tracked(qa));
        s2 = rd(quadrant, i2 as usize, Tracked(qa));
        if s1 != s2 {
            return s1 > s2;
        }
        i1 = i1 + 1;
        i2 = i2 + 1;
        /* C, blocksort.c:441-446
      /* 6 */
      c1 = block[i1]; c2 = block[i2];
      if (c1 != c2) return (c1 > c2);
      s1 = quadrant[i1]; s2 = quadrant[i2];
      if (s1 != s2) return (s1 > s2);
      i1++; i2++;
        */
        proof { lemma_lex_step_loop(*ba, *qa, nblock as int, i1_0, i2_0, t as nat, 5, p1, p2); }
        c1 = rd(block, i1 as usize, Tracked(ba));
        c2 = rd(block, i2 as usize, Tracked(ba));
        if c1 != c2 {
            return c1 > c2;
        }
        s1 = rd(quadrant, i1 as usize, Tracked(qa));
        s2 = rd(quadrant, i2 as usize, Tracked(qa));
        if s1 != s2 {
            return s1 > s2;
        }
        i1 = i1 + 1;
        i2 = i2 + 1;
        /* C, blocksort.c:447-452
      /* 7 */
      c1 = block[i1]; c2 = block[i2];
      if (c1 != c2) return (c1 > c2);
      s1 = quadrant[i1]; s2 = quadrant[i2];
      if (s1 != s2) return (s1 > s2);
      i1++; i2++;
        */
        proof { lemma_lex_step_loop(*ba, *qa, nblock as int, i1_0, i2_0, t as nat, 6, p1, p2); }
        c1 = rd(block, i1 as usize, Tracked(ba));
        c2 = rd(block, i2 as usize, Tracked(ba));
        if c1 != c2 {
            return c1 > c2;
        }
        s1 = rd(quadrant, i1 as usize, Tracked(qa));
        s2 = rd(quadrant, i2 as usize, Tracked(qa));
        if s1 != s2 {
            return s1 > s2;
        }
        i1 = i1 + 1;
        i2 = i2 + 1;
        /* C, blocksort.c:453-458
      /* 8 */
      c1 = block[i1]; c2 = block[i2];
      if (c1 != c2) return (c1 > c2);
      s1 = quadrant[i1]; s2 = quadrant[i2];
      if (s1 != s2) return (s1 > s2);
      i1++; i2++;
        */
        proof { lemma_lex_step_loop(*ba, *qa, nblock as int, i1_0, i2_0, t as nat, 7, p1, p2); }
        c1 = rd(block, i1 as usize, Tracked(ba));
        c2 = rd(block, i2 as usize, Tracked(ba));
        if c1 != c2 {
            return c1 > c2;
        }
        s1 = rd(quadrant, i1 as usize, Tracked(qa));
        s2 = rd(quadrant, i2 as usize, Tracked(qa));
        if s1 != s2 {
            return s1 > s2;
        }
        i1 = i1 + 1;
        i2 = i2 + 1;
        /* C, blocksort.c:460-461
      if (i1 >= nblock) i1 -= nblock;
      if (i2 >= nblock) i2 -= nblock;
        */
        if i1 >= nblock {
            i1 = i1 - nblock;
        }
        if i2 >= nblock {
            i2 = i2 - nblock;
        }
        /* C, blocksort.c:463-466
      k -= 8;
      (*budget)--;
   }
      while (k >= 0);
        */
        k = k - 8;
        assert(t + 1 <= gtu_cost(nblock as int));
        *budget = *budget - 1;
        proof {
            t = t + 1;
            assert(gtu_round_pos(i1_0, nblock as int, t as nat) == i1 as int);
            assert(gtu_round_pos(i2_0, nblock as int, t as nat) == i2 as int);
        }
        if !(k >= 0) {
            assert(t == gtu_cost(nblock as int));
            break;
        }
    }
    /* C, blocksort.c:468
   return False;
    */
    proof { lemma_lex_end(*ba, *qa, nblock as int, i1_0, i2_0); }
    false
}

} // verus!
