// BZ2_hbCreateDecodeTables (huffman.c:170-200).
// The C takes Int32* pointers to rows of DState's limit, base and perm, and a
// UChar* to a row of len; here they are Rust references to those rows.
use crate::lemmas::*;
use crate::types::*;
use core::mem::MaybeUninit;
use vstd::prelude::*;

verus! {

/// What the decoder needs of one group's tables: the index into perm that
/// GET_MTF_VAL computes for a code of length zn (minLen <= zn <= 20) whose
/// value is at most limit[zn] stays below alphaSize, and perm[0..alphaSize)
/// holds symbols below alphaSize.
pub open spec fn tables_ok(
    limit: [MaybeUninit<i32>; 258],
    base: [MaybeUninit<i32>; 258],
    perm: [MaybeUninit<i32>; 258],
    minLen: int,
    alphaSize: int,
) -> bool {
    &&& forall|k: int|
        0 <= k < 23 ==> ini(#[trigger] limit[k]) && -0x2000_0000 <= val(limit[k]) <= 0x2000_0000
    &&& forall|k: int|
        0 <= k < 23 ==> ini(#[trigger] base[k]) && -0x2000_0000 <= val(base[k]) <= 0x2000_0000
    &&& forall|zn: int|
        minLen <= zn <= 20 ==> val(#[trigger] limit[zn]) - val(base[zn]) < alphaSize
    &&& forall|k: int|
        0 <= k < alphaSize ==> ini(#[trigger] perm[k]) && 0 <= val(perm[k]) < alphaSize
}

pub open spec fn lens_in(length: [MaybeUninit<u8>; 258], alphaSize: int, lo: int, hi: int) -> bool {
    forall|k: int|
        0 <= k < alphaSize ==> ini(#[trigger] length[k]) && lo <= val(length[k]) <= hi
}

/// C huffman.c:170-200
pub fn BZ2_hbCreateDecodeTables(
    limit: &mut [MaybeUninit<i32>; 258],
    base: &mut [MaybeUninit<i32>; 258],
    perm: &mut [MaybeUninit<i32>; 258],
    length: &[MaybeUninit<u8>; 258],
    minLen: i32,
    maxLen: i32,
    alphaSize: i32,
)
    requires
        3 <= alphaSize <= 258,
        1 <= minLen <= maxLen <= 20,
        lens_in(*length, alphaSize as int, minLen as int, maxLen as int),
    ensures
        tables_ok(*final(limit), *final(base), *final(perm), minLen as int, alphaSize as int),
{
    let ghost ln = |k: int| val(length[k]) as int;
    // Int32 pp, i, j, vec;
    let mut pp: i32;
    let mut i: i32;
    let mut j: i32;
    let mut vec: i32;
    // pp = 0;
    // for (i = minLen; i <= maxLen; i++)
    //    for (j = 0; j < alphaSize; j++)
    //       if (length[j] == i) { perm[pp] = j; pp++; };
    pp = 0;
    proof {
        lemma_cnt_le_all(ln, alphaSize as int, minLen as int, maxLen as int);
    }
    i = minLen;
    while i <= maxLen
        invariant
            3 <= alphaSize <= 258,
            1 <= minLen <= i <= maxLen + 1,
            maxLen <= 20,
            lens_in(*length, alphaSize as int, minLen as int, maxLen as int),
            ln == (|k: int| val(length[k]) as int),
            pp == cnt_le(ln, alphaSize as int, i - 1),
            0 <= pp <= alphaSize,
            forall|k: int| 0 <= k < pp ==> ini(#[trigger] perm[k]) && 0 <= val(perm[k]) < alphaSize,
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
                3 <= alphaSize <= 258,
                1 <= minLen <= i <= maxLen,
                maxLen <= 20,
                0 <= j <= alphaSize,
                lens_in(*length, alphaSize as int, minLen as int, maxLen as int),
                ln == (|k: int| val(length[k]) as int),
                pp == cnt_le(ln, alphaSize as int, i - 1) + cnt_eq(ln, j as int, i as int),
                cnt_le(ln, alphaSize as int, i - 1) + cnt_eq(ln, alphaSize as int, i as int)
                    == cnt_le(ln, alphaSize as int, i as int),
                cnt_le(ln, alphaSize as int, i as int) <= alphaSize,
                0 <= pp <= alphaSize,
                forall|k: int| 0 <= k < pp ==> ini(#[trigger] perm[k]) && 0 <= val(perm[k]) < alphaSize,
            decreases alphaSize - j,
        {
            proof {
                lemma_cnt_eq_mono(ln, j as int + 1, alphaSize as int, i as int);
            }
            if ga(length, j as usize) as i32 == i {
                assert(ln(j as int) == i);
                assert(cnt_eq(ln, j + 1, i as int) == cnt_eq(ln, j as int, i as int) + 1);
                perm[pp as usize] = mk(j);
                pp = pp + 1;
            }
            j = j + 1;
        }
        i = i + 1;
    }
    proof {
        lemma_cnt_le_all(ln, alphaSize as int, minLen as int, maxLen as int);
    }
    // for (i = 0; i < BZ_MAX_CODE_LEN; i++) base[i] = 0;
    i = 0;
    while i < BZ_MAX_CODE_LEN
        invariant
            0 <= i <= 23,
            forall|k: int| 0 <= k < i ==> ini(#[trigger] base[k]) && val(base[k]) == 0,
        decreases 23 - i,
    {
        base[i as usize] = mk(0);
        i = i + 1;
    }
    // for (i = 0; i < alphaSize; i++) base[length[i]+1]++;
    i = 0;
    while i < alphaSize
        invariant
            3 <= alphaSize <= 258,
            0 <= i <= alphaSize,
            1 <= minLen <= maxLen <= 20,
            lens_in(*length, alphaSize as int, minLen as int, maxLen as int),
            ln == (|k: int| val(length[k]) as int),
            forall|k: int| 0 <= k < 23 ==> ini(#[trigger] base[k]),
            val(base[0]) == 0,
            forall|k: int| 1 <= k < 23 ==> val(#[trigger] base[k]) == cnt_eq(ln, i as int, k - 1),
        decreases alphaSize - i,
    {
        let li = ga(length, i as usize) as i32;
        let b = ga(base, (li + 1) as usize);
        proof {
            lemma_cnt_eq_bound(ln, i as int, li as int);
        }
        base[(li + 1) as usize] = mk(b + 1);
        i = i + 1;
    }
    // for (i = 1; i < BZ_MAX_CODE_LEN; i++) base[i] += base[i-1];
    proof {
        lemma_cnt_le_mono(ln, alphaSize as int, -1, minLen - 1);
        lemma_cnt_le_bound(ln, alphaSize as int, -1);
    }
    i = 1;
    while i < BZ_MAX_CODE_LEN
        invariant
            3 <= alphaSize <= 258,
            1 <= i <= 23,
            1 <= minLen <= maxLen <= 20,
            lens_in(*length, alphaSize as int, minLen as int, maxLen as int),
            ln == (|k: int| val(length[k]) as int),
            forall|k: int| 0 <= k < 23 ==> ini(#[trigger] base[k]),
            forall|k: int| 0 <= k < i ==> val(#[trigger] base[k]) == cnt_le(ln, alphaSize as int, k - 1),
            forall|k: int| i <= k < 23 ==> val(#[trigger] base[k]) == cnt_eq(ln, alphaSize as int, k - 1),
        decreases 23 - i,
    {
        proof {
            lemma_cnt_le_step(ln, alphaSize as int, i - 1);
            lemma_cnt_le_bound(ln, alphaSize as int, i as int - 1);
            lemma_cnt_le_bound(ln, alphaSize as int, i as int - 2);
        }
        let b = ga(base, i as usize);
        let b1 = ga(base, (i - 1) as usize);
        base[i as usize] = mk(b + b1);
        i = i + 1;
    }
    // for (i = 0; i < BZ_MAX_CODE_LEN; i++) limit[i] = 0;
    i = 0;
    while i < BZ_MAX_CODE_LEN
        invariant
            0 <= i <= 23,
            forall|k: int| 0 <= k < i ==> ini(#[trigger] limit[k]) && val(limit[k]) == 0,
        decreases 23 - i,
    {
        limit[i as usize] = mk(0);
        i = i + 1;
    }
    // vec = 0;
    vec = 0;
    proof {
        reveal_with_fuel(p2, 2);
    }
    // for (i = minLen; i <= maxLen; i++) {
    //    vec += (base[i+1] - base[i]);
    //    limit[i] = vec-1;
    //    vec <<= 1;
    // }
    i = minLen;
    while i <= maxLen
        invariant
            3 <= alphaSize <= 258,
            1 <= minLen <= i <= maxLen + 1,
            maxLen <= 20,
            lens_in(*length, alphaSize as int, minLen as int, maxLen as int),
            ln == (|k: int| val(length[k]) as int),
            forall|k: int| 0 <= k < 23 ==> ini(#[trigger] base[k]),
            forall|k: int| 0 <= k < 23 ==> val(#[trigger] base[k]) == cnt_le(ln, alphaSize as int, k - 1),
            forall|k: int| 0 <= k < 23 ==> ini(#[trigger] limit[k]),
            forall|k: int| (0 <= k < minLen || i <= k < 23) ==> val(#[trigger] limit[k]) == 0,
            i == minLen ==> vec == 0,
            i > minLen ==> vec == 2 * (val(limit[i - 1]) + 1),
            0 <= vec <= 258 * p2(i - minLen + 1) - 516,
            forall|k: int| minLen <= k < i ==> 0 <= #[trigger] val(limit[k]) + 1 <= 258 * p2(k - minLen + 1) - 258,
            val(limit[minLen as int]) + 1 == cnt_le(ln, alphaSize as int, minLen as int)
                - cnt_le(ln, alphaSize as int, minLen - 1) || i == minLen,
            forall|k: int|
                minLen < k < i ==> #[trigger] val(limit[k]) + 1 == 2 * (val(limit[k - 1]) + 1) + cnt_le(
                    ln,
                    alphaSize as int,
                    k,
                ) - cnt_le(ln, alphaSize as int, k - 1),
        decreases maxLen + 1 - i,
    {
        proof {
            lemma_cnt_le_step(ln, alphaSize as int, i as int);
            lemma_cnt_le_bound(ln, alphaSize as int, i as int);
            lemma_cnt_le_bound(ln, alphaSize as int, i as int - 1);
            lemma_cnt_le_mono(ln, alphaSize as int, i as int - 1, i as int);
            lemma_p2_step(i - minLen + 1);
            lemma_p2_bound(i - minLen + 1, 20);
        }
        let b1 = ga(base, (i + 1) as usize);
        let b0 = ga(base, i as usize);
        vec = vec + (b1 - b0);
        limit[i as usize] = mk(vec - 1);
        // vec <<= 1: a signed shift; C UB if vec * 2 does not fit
        assert(0 <= vec * 2 <= i32::MAX);
        proof {
            lemma_shl1(vec);
        }
        vec = vec << 1u32;
        i = i + 1;
    }
    // for (i = minLen + 1; i <= maxLen; i++)
    //    base[i] = ((limit[i-1] + 1) << 1) - base[i];
    i = minLen + 1;
    while i <= maxLen
        invariant
            3 <= alphaSize <= 258,
            1 <= minLen < i <= maxLen + 1,
            maxLen <= 20,
            ln == (|k: int| val(length[k]) as int),
            lens_in(*length, alphaSize as int, minLen as int, maxLen as int),
            forall|k: int| 0 <= k < 23 ==> ini(#[trigger] base[k]),
            forall|k: int|
                (0 <= k <= minLen || i <= k < 23) ==> val(#[trigger] base[k]) == cnt_le(ln, alphaSize as int, k - 1),
            forall|k: int|
                minLen < k < i ==> val(#[trigger] base[k]) == 2 * (val(limit[k - 1]) + 1) - cnt_le(
                    ln,
                    alphaSize as int,
                    k - 1,
                ),
            forall|k: int| 0 <= k < 23 ==> ini(#[trigger] limit[k]),
            forall|k: int| (0 <= k < minLen || maxLen < k < 23) ==> val(#[trigger] limit[k]) == 0,
            forall|k: int| minLen <= k <= maxLen ==> 0 <= #[trigger] val(limit[k]) + 1 <= 258 * p2(k - minLen + 1) - 258,
            val(limit[minLen as int]) + 1 == cnt_le(ln, alphaSize as int, minLen as int)
                - cnt_le(ln, alphaSize as int, minLen - 1),
            forall|k: int|
                minLen < k <= maxLen ==> #[trigger] val(limit[k]) + 1 == 2 * (val(limit[k - 1]) + 1) + cnt_le(
                    ln,
                    alphaSize as int,
                    k,
                ) - cnt_le(ln, alphaSize as int, k - 1),
        decreases maxLen + 1 - i,
    {
        proof {
            lemma_p2_bound(i - 1 - minLen + 1, 20);
            lemma_cnt_le_bound(ln, alphaSize as int, i as int - 1);
        }
        let l1 = ga(limit, (i - 1) as usize);
        // (limit[i-1] + 1) << 1: a signed shift
        assert(0 <= (l1 + 1) * 2 <= i32::MAX);
        proof {
            lemma_shl1((l1 + 1) as i32);
        }
        let sh = (l1 + 1) << 1u32;
        let b = ga(base, i as usize);
        base[i as usize] = mk(sh - b);
        i = i + 1;
    }
    proof {
        lemma_p2_bound(19, 20);
        assert forall|zn: int| minLen <= zn <= 20 implies val(#[trigger] limit[zn]) - val(base[zn]) < alphaSize by {
            lemma_cnt_le_bound(ln, alphaSize as int, zn);
            lemma_cnt_le_bound(ln, alphaSize as int, zn - 1);
        }
        assert forall|k: int| 0 <= k < 23 implies ini(#[trigger] base[k]) && -0x2000_0000 <= val(base[k]) <= 0x2000_0000 by {
            lemma_cnt_le_bound(ln, alphaSize as int, k - 1);
            if minLen < k <= maxLen {
                lemma_p2_bound(k - 1 - minLen + 1, 19);
            }
        }
        assert forall|k: int| 0 <= k < 23 implies ini(#[trigger] limit[k]) && -0x2000_0000 <= val(limit[k]) <= 0x2000_0000 by {
            if minLen <= k <= maxLen {
                lemma_p2_bound(k - minLen + 1, 20);
            }
        }
    }
}

} // verus!
