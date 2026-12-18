// BZ2_hbMakeCodeLengths, BZ2_hbAssignCodes, and BZ2_hbCreateDecodeTables of
// bzip2 huffman.c in Verus: the crate root, the checked entries, and the
// extern "C" boundary (the only trusted code; NOTES.md).
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

pub use verus_common::arr;
pub mod huffman;
pub mod sum;

use arr::*;
use huffman::*;
use sum::*;
use vstd::prelude::*;

verus! {

broadcast use {vstd::raw_ptr::group_raw_ptr_axioms, vstd::layout::layout_of_primitives};

/// What the C boundary hands over (assumed, see NOTES.md): `p` points to a C
/// array of 258 cells (as `s->len[t]`, `s->rfreq[t]`, `s->code[t]` of
/// EState), of which the first `w` are written.
pub open spec fn boundary<T>(p: *mut T, a: Arr<T>, w: int) -> bool {
    &&& a.wf()
    &&& a.base == p
    &&& a.n == 258
    &&& forall|k: int| #![trigger a.m[k]] 0 <= k < w && k < 258 ==> a.init(k)
}

/// Checks at run time the value part of the precondition of
/// BZ2_hbMakeCodeLengths (alphaSize, maxLen, alphaSize <= 2^maxLen, freq[i]
/// >= 0, sum of freq[i] + 2 at most 2^23), then calls it.
/// 0: done; -1: the arguments do not meet the precondition, nothing done.
#[verifier::exec_allows_no_decreases_clause]
pub fn hbMakeCodeLengths_checked(
    len: *mut u8,
    freq: *mut i32,
    alphaSize: i32,
    maxLen: i32,
    Tracked(lp): Tracked<&mut Arr<u8>>,
    Tracked(fp): Tracked<&Arr<i32>>,
) -> (r: i32)
    requires
        boundary(len, *old(lp), 0),
        boundary(freq, *fp, alphaSize as int),
    ensures
        r == 0 || r == -1,
        r == 0 ==> forall|q: int|
            #![trigger final(lp).m[q]]
            0 <= q < alphaSize ==> final(lp).init(q) && 1 <= final(lp).val(q) <= maxLen,
{
    if alphaSize < 2 || alphaSize > 258 || maxLen < 1 || maxLen > 20 {
        return -1;
    }
    assert((1i32 << maxLen as u32) >= 2) by (bit_vector)
        requires
            1 <= maxLen <= 20,
    ;
    if alphaSize > (1i32 << maxLen as u32) {
        return -1;
    }
    let mut s: i32 = 0;
    let mut k: i32 = 0;
    while k < alphaSize
        invariant
            2 <= alphaSize <= 258,
            0 <= k <= alphaSize,
            boundary(freq, *fp, alphaSize as int),
            s == sumf(fterm(*fp), k as int),
            0 <= s <= 0x80_0000,
            forall|q: int| #![trigger fp.m[q]] 0 <= q < k ==> 0 <= fp.val(q),
        decreases alphaSize - k,
    {
        let f = rd(freq, k as usize, Tracked(fp));
        if f < 0 || f > 0x80_0000 - 2 - s {
            return -1;
        }
        s = s + f + 2;
        k = k + 1;
    }
    BZ2_hbMakeCodeLengths(len, freq, alphaSize, maxLen, Tracked(lp), Tracked(fp));
    0
}

/// Checks at run time the value part of the precondition of
/// BZ2_hbAssignCodes (alphaSize, minLen, maxLen, every length[i] in
/// minLen ..= maxLen), then calls it. 0: done; -1: nothing done.
pub fn hbAssignCodes_checked(
    code: *mut i32,
    length: *mut u8,
    minLen: i32,
    maxLen: i32,
    alphaSize: i32,
    Tracked(cp): Tracked<&mut Arr<i32>>,
    Tracked(lp): Tracked<&Arr<u8>>,
) -> (r: i32)
    requires
        boundary(code, *old(cp), 0),
        boundary(length, *lp, alphaSize as int),
    ensures
        r == 0 || r == -1,
        r == 0 ==> forall|q: int|
            #![trigger final(cp).m[q]]
            0 <= q < alphaSize ==> final(cp).init(q) && 0 <= final(cp).val(q) < 0x2000_0000,
{
    if alphaSize < 1 || alphaSize > 258 || minLen < 1 || minLen > maxLen || maxLen > 20 {
        return -1;
    }
    let mut k: i32 = 0;
    while k < alphaSize
        invariant
            1 <= alphaSize <= 258,
            0 <= k <= alphaSize,
            boundary(length, *lp, alphaSize as int),
            forall|q: int| #![trigger lp.m[q]] 0 <= q < k ==> minLen <= lp.val(q) <= maxLen,
        decreases alphaSize - k,
    {
        let v = rd(length, k as usize, Tracked(lp)) as i32;
        if v < minLen || v > maxLen {
            return -1;
        }
        k = k + 1;
    }
    BZ2_hbAssignCodes(code, length, minLen, maxLen, alphaSize, Tracked(cp), Tracked(lp));
    0
}

/// Checks at run time the value part of the precondition of
/// BZ2_hbCreateDecodeTables (alphaSize, minLen, maxLen, every length[i] in
/// minLen ..= maxLen), then calls it. 0: done; -1: nothing done.
pub fn hbCreateDecodeTables_checked(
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
) -> (r: i32)
    requires
        boundary(limit, *old(limp), 0),
        boundary(base, *old(basep), 0),
        boundary(perm, *old(permp), 0),
        boundary(length, *lp, alphaSize as int),
    ensures
        r == 0 || r == -1,
        r == 0 ==> tables_ok(
            *final(limp),
            *final(basep),
            *final(permp),
            minLen as int,
            alphaSize as int,
        ),
{
    if alphaSize < 1 || alphaSize > 258 || minLen < 1 || minLen > maxLen || maxLen > 20 {
        return -1;
    }
    let mut k: i32 = 0;
    while k < alphaSize
        invariant
            1 <= alphaSize <= 258,
            0 <= k <= alphaSize,
            boundary(length, *lp, alphaSize as int),
            forall|q: int| #![trigger lp.m[q]] 0 <= q < k ==> minLen <= lp.val(q) <= maxLen,
        decreases alphaSize - k,
    {
        let v = rd(length, k as usize, Tracked(lp)) as i32;
        if v < minLen || v > maxLen {
            return -1;
        }
        k = k + 1;
    }
    BZ2_hbCreateDecodeTables(
        limit,
        base,
        perm,
        length,
        minLen,
        maxLen,
        alphaSize,
        Tracked(limp),
        Tracked(basep),
        Tracked(permp),
        Tracked(lp),
    );
    0
}

} // verus!

/// TRUSTED (the C boundary, not verified): `BZ2_hbMakeCodeLengths` with a
/// status. The C caller passes `len` and `freq` pointing to arrays of 258
/// cells (as `&(s->len[t][0])`, `&(s->rfreq[t][0])`), with freq[0 ..
/// alphaSize) written, and does not touch them during the call. The
/// permissions are made out of nothing here.
#[unsafe(no_mangle)]
pub extern "C" fn verus_hbMakeCodeLengths(len: *mut u8, freq: *mut i32, alphaSize: i32, maxLen: i32) -> i32 {
    hbMakeCodeLengths_checked(len, freq, alphaSize, maxLen, Tracked::assume_new(), Tracked::assume_new())
}

/// TRUSTED (the C boundary, not verified): `BZ2_hbAssignCodes` with a status.
/// `code` and `length` point to arrays of 258 cells (as `&(s->code[t][0])`,
/// `&(s->len[t][0])`), with length[0 .. alphaSize) written.
#[unsafe(no_mangle)]
pub extern "C" fn verus_hbAssignCodes(code: *mut i32, length: *mut u8, minLen: i32, maxLen: i32, alphaSize: i32) -> i32 {
    hbAssignCodes_checked(code, length, minLen, maxLen, alphaSize, Tracked::assume_new(), Tracked::assume_new())
}

/// TRUSTED (the C boundary, not verified): `BZ2_hbCreateDecodeTables` with a
/// status. `limit`, `base`, `perm`, and `length` point to arrays of 258 cells
/// (as `&(s->limit[t][0])`, `&(s->base[t][0])`, `&(s->perm[t][0])`,
/// `&(s->len[t][0])` of DState), with length[0 .. alphaSize) written.
#[unsafe(no_mangle)]
pub extern "C" fn verus_hbCreateDecodeTables(
    limit: *mut i32,
    base: *mut i32,
    perm: *mut i32,
    length: *mut u8,
    minLen: i32,
    maxLen: i32,
    alphaSize: i32,
) -> i32 {
    hbCreateDecodeTables_checked(
        limit,
        base,
        perm,
        length,
        minLen,
        maxLen,
        alphaSize,
        Tracked::assume_new(),
        Tracked::assume_new(),
        Tracked::assume_new(),
        Tracked::assume_new(),
    )
}
