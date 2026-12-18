// 64-bit unsigned integer utilities from bzip2.c (lines 240-322):
// UInt64, uInt64_from_UInt32s, uInt64_to_u64, uInt64_isZero, uInt64_qrm10, uInt64_toAscii.
// All functions inside `verus!` are fully verified with `--no-cheating`.
use vstd::prelude::*;

verus! {

#[repr(C)]
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct UInt64 {
    pub b: [u8; 8],
}

/// Mathematical value of a little-endian 8-byte `UInt64`.
pub open spec fn uint64_val(n: UInt64) -> nat {
    (n.b[0] as nat)
        + (n.b[1] as nat) * 0x100nat
        + (n.b[2] as nat) * 0x1_0000nat
        + (n.b[3] as nat) * 0x100_0000nat
        + (n.b[4] as nat) * 0x1_0000_0000nat
        + (n.b[5] as nat) * 0x100_0000_0000nat
        + (n.b[6] as nat) * 0x1_0000_0000_0000nat
        + (n.b[7] as nat) * 0x100_0000_0000_0000nat
}

/// Prefix value of bytes `b[k..8]` interpreted as a big-endian base-256 number.
pub open spec fn prefix_val(b: [u8; 8], k: int) -> nat
    decreases 8 - k,
{
    if k >= 8 {
        0nat
    } else if k < 0 {
        prefix_val(b, 0)
    } else {
        (b[k] as nat) + 256nat * prefix_val(b, k + 1)
    }
}

proof fn lemma_prefix_val_zero(n: UInt64)
    ensures
        prefix_val(n.b, 0) == uint64_val(n),
{
    reveal_with_fuel(prefix_val, 10);
}

/// Powers of 10 in spec.
pub open spec fn pow10(k: nat) -> nat
    decreases k,
{
    if k == 0 {
        1nat
    } else {
        10nat * pow10((k - 1) as nat)
    }
}

/// Value of `len` decimal digits stored least-significant-first in `buf[0..len]`.
pub open spec fn rev_digits_val(buf: Seq<u8>, len: nat) -> nat
    decreases len,
{
    if len == 0 {
        0nat
    } else {
        let d = (buf[(len - 1) as int] - b'0') as nat;
        d * pow10((len - 1) as nat) + rev_digits_val(buf, (len - 1) as nat)
    }
}

/// Value of `len` decimal digits stored most-significant-first in `s[0..len]`.
pub open spec fn fwd_digits_val(s: Seq<u8>, len: nat) -> nat
    decreases len,
{
    if len == 0 {
        0nat
    } else {
        let d = (s[(len - 1) as int] - b'0') as nat;
        10nat * fwd_digits_val(s, (len - 1) as nat) + d
    }
}

proof fn lemma_pow10_20_gt_u64_max()
    ensures
        pow10(20) > 0xFFFF_FFFF_FFFF_FFFFnat,
{
    reveal_with_fuel(pow10, 21);
}

proof fn lemma_uint64_val_bound(n: UInt64)
    ensures
        uint64_val(n) <= 0xFFFF_FFFF_FFFF_FFFFnat,
{
}

proof fn lemma_u32_bytes(x: u32)
    ensures
        (((x & 0xFF) as u8) as nat)
            + ((((x >> 8) & 0xFF) as u8) as nat) * 0x100nat
            + ((((x >> 16) & 0xFF) as u8) as nat) * 0x1_0000nat
            + ((((x >> 24) & 0xFF) as u8) as nat) * 0x100_0000nat
            == x as nat,
{
    let b0: u32 = x & 0xFF;
    let b1: u32 = (x >> 8) & 0xFF;
    let b2: u32 = (x >> 16) & 0xFF;
    let b3: u32 = (x >> 24) & 0xFF;
    assert(b0 <= 0xFF && b1 <= 0xFF && b2 <= 0xFF && b3 <= 0xFF) by (bit_vector)
        requires
            b0 == (x & 0xFF),
            b1 == ((x >> 8) & 0xFF),
            b2 == ((x >> 16) & 0xFF),
            b3 == ((x >> 24) & 0xFF),
    ;
    assert((b0 as u64) + (b1 as u64) * 0x100u64 + (b2 as u64) * 0x1_0000u64 + (b3 as u64) * 0x100_0000u64 == x as u64)
        by (bit_vector)
        requires
            b0 == (x & 0xFF),
            b1 == ((x >> 8) & 0xFF),
            b2 == ((x >> 16) & 0xFF),
            b3 == ((x >> 24) & 0xFF),
    ;
}

/// C: `uInt64_from_UInt32s(UInt64* n, UInt32 lo32, UInt32 hi32)` (bzip2.c:248-259).
pub fn uInt64_from_UInt32s(n: &mut UInt64, lo32: u32, hi32: u32)
    ensures
        uint64_val(*final(n)) == (lo32 as nat) + (hi32 as nat) * 0x1_0000_0000nat,
{
    n.b[7] = ((hi32 >> 24) & 0xFF) as u8;
    n.b[6] = ((hi32 >> 16) & 0xFF) as u8;
    n.b[5] = ((hi32 >> 8) & 0xFF) as u8;
    n.b[4] = (hi32 & 0xFF) as u8;
    n.b[3] = ((lo32 >> 24) & 0xFF) as u8;
    n.b[2] = ((lo32 >> 16) & 0xFF) as u8;
    n.b[1] = ((lo32 >> 8) & 0xFF) as u8;
    n.b[0] = (lo32 & 0xFF) as u8;
    proof {
        lemma_u32_bytes(lo32);
        lemma_u32_bytes(hi32);
    }
}

/// Verified exact integer conversion corresponding to `uInt64_to_double`
/// (Verus does not model IEEE-754 `f64` arithmetic; see `uInt64_to_double` outside `verus!`).
pub fn uInt64_to_u64(n: &UInt64) -> (r: u64)
    ensures
        r as nat == uint64_val(*n),
{
    let r: u64 = (n.b[0] as u64)
        + (n.b[1] as u64) * 0x100u64
        + (n.b[2] as u64) * 0x1_0000u64
        + (n.b[3] as u64) * 0x100_0000u64
        + (n.b[4] as u64) * 0x1_0000_0000u64
        + (n.b[5] as u64) * 0x100_0000_0000u64
        + (n.b[6] as u64) * 0x1_0000_0000_0000u64
        + (n.b[7] as u64) * 0x100_0000_0000_0000u64;
    r
}

/// C: `uInt64_isZero(UInt64* n)` (bzip2.c:277-284).
pub fn uInt64_isZero(n: &UInt64) -> (r: bool)
    ensures
        r <==> (uint64_val(*n) == 0),
{
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            forall|k: int| 0 <= k < i ==> n.b[k] == 0u8,
        decreases 8 - i,
    {
        if n.b[i] != 0 {
            return false;
        }
        i = i + 1;
    }
    true
}

/// C: `uInt64_qrm10(UInt64* n)` (bzip2.c:288-301).
/// Divides `*n` by 10 in place and returns the remainder in `0..10`.
pub fn uInt64_qrm10(n: &mut UInt64) -> (rem: i32)
    ensures
        0 <= rem < 10,
        uint64_val(*old(n)) == uint64_val(*final(n)) * 10nat + (rem as nat),
        uint64_val(*final(n)) == uint64_val(*old(n)) / 10nat,
        rem as nat == uint64_val(*old(n)) % 10nat,
{
    let ghost orig = *n;
    let mut rem: u32 = 0;
    let mut i: usize = 8;
    while i > 0
        invariant
            0 <= i <= 8,
            rem < 10,
            forall|k: int| 0 <= k < i ==> n.b[k] == orig.b[k],
            prefix_val(orig.b, i as int) == 10nat * prefix_val(n.b, i as int) + (rem as nat),
        decreases i,
    {
        i = i - 1;
        let ghost old_rem = rem;
        let ghost old_nb = n.b;
        let bi: u32 = n.b[i] as u32;
        let tmp: u32 = rem * 256u32 + bi;
        let q: u32 = tmp / 10u32;
        let r: u32 = tmp % 10u32;
        n.b[i] = q as u8;
        rem = r;
        proof {
            // prefix_val(orig.b, i) = orig.b[i] + 256 * prefix_val(orig.b, i + 1)
            //                       = bi + 256 * (10 * prefix_val(old_nb, i + 1) + old_rem)
            //                       = 2560 * prefix_val(old_nb, i + 1) + tmp
            //                       = 2560 * prefix_val(old_nb, i + 1) + 10 * q + r
            //                       = 10 * (q + 256 * prefix_val(old_nb, i + 1)) + r
            // Since n.b agrees with old_nb on indices > i, prefix_val(n.b, i + 1) == prefix_val(old_nb, i + 1).
            lemma_prefix_val_eq_above(old_nb, n.b, (i + 1) as int);
            assert(prefix_val(orig.b, i as int) == (orig.b[i as int] as nat) + 256nat * prefix_val(orig.b, (i + 1) as int));
            assert(prefix_val(n.b, i as int) == (n.b[i as int] as nat) + 256nat * prefix_val(n.b, (i + 1) as int));
        }
    }
    proof {
        lemma_prefix_val_zero(orig);
        lemma_prefix_val_zero(*n);
    }
    rem as i32
}

proof fn lemma_prefix_val_eq_above(a: [u8; 8], b: [u8; 8], k: int)
    requires
        0 <= k <= 8,
        forall|j: int| k <= j < 8 ==> a[j] == b[j],
    ensures
        prefix_val(a, k) == prefix_val(b, k),
    decreases 8 - k,
{
    if k < 8 {
        lemma_prefix_val_eq_above(a, b, k + 1);
    }
}

proof fn lemma_rev_digits_push(buf: Seq<u8>, buf2: Seq<u8>, len: nat, d: u8)
    requires
        buf.len() == 32,
        buf2.len() == 32,
        len < 32,
        b'0' <= d <= b'9',
        forall|k: int| 0 <= k < len ==> buf2[k] == buf[k],
        buf2[len as int] == d,
    ensures
        rev_digits_val(buf2, len + 1) == ((d - b'0') as nat) * pow10(len) + rev_digits_val(buf, len),
{
    lemma_rev_digits_eq(buf, buf2, len);
}

proof fn lemma_rev_digits_eq(a: Seq<u8>, b: Seq<u8>, len: nat)
    requires
        len <= a.len(),
        len <= b.len(),
        forall|k: int| 0 <= k < len ==> a[k] == b[k],
    ensures
        rev_digits_val(a, len) == rev_digits_val(b, len),
    decreases len,
{
    if len > 0 {
        lemma_rev_digits_eq(a, b, (len - 1) as nat);
    }
}

proof fn lemma_fwd_rev_digits(buf: Seq<u8>, out: Seq<u8>, n: nat, m: nat)
    requires
        m <= n,
        n <= buf.len(),
        n <= out.len(),
        forall|k: int| 0 <= k < n ==> b'0' <= buf[k] && buf[k] <= b'9',
        forall|k: int| 0 <= k < m ==> out[k] == buf[(n - k - 1) as int],
    ensures
        fwd_digits_val(out, m) * pow10((n - m) as nat) + rev_digits_val(buf, (n - m) as nat)
            == rev_digits_val(buf, n),
    decreases m,
{
    if m == 0 {
        assert(fwd_digits_val(out, 0) == 0);
    } else {
        lemma_fwd_rev_digits(buf, out, n, (m - 1) as nat);
        let rem = (n - m) as nat;
        let d = (buf[rem as int] - b'0') as nat;
        assert(out[(m - 1) as int] == buf[rem as int]);
        assert(pow10((n - (m - 1)) as nat) == 10nat * pow10(rem));
        assert(rev_digits_val(buf, (rem + 1) as nat) == d * pow10(rem) + rev_digits_val(buf, rem));
        assert(fwd_digits_val(out, m) == 10nat * fwd_digits_val(out, (m - 1) as nat) + d);
        assert((10nat * fwd_digits_val(out, (m - 1) as nat) + d) * pow10(rem)
            == fwd_digits_val(out, (m - 1) as nat) * (10nat * pow10(rem)) + d * pow10(rem)) by (nonlinear_arith);
    }
}

/// C: `uInt64_toAscii(char* outbuf, UInt64* n)` (bzip2.c:307-322).
/// Formats `*n` as a NUL-terminated decimal ASCII string in `outbuf`.
/// Returns the string length (`1 <= len <= 20`).
pub fn uInt64_toAscii(outbuf: &mut [u8], n: &UInt64) -> (len: usize)
    requires
        old(outbuf).len() >= 21,
    ensures
        1 <= len <= 20,
        final(outbuf).len() == old(outbuf).len(),
        final(outbuf)[len as int] == 0u8,
        forall|k: int| 0 <= k < len ==> b'0' <= final(outbuf)[k] && final(outbuf)[k] <= b'9',
        fwd_digits_val(final(outbuf)@, len as nat) == uint64_val(*n),
        (len > 1) ==> final(outbuf)[0] != b'0',
        (uint64_val(*n) == 0) ==> (len == 1 && final(outbuf)[0] == b'0'),
{
    let mut buf: [u8; 32] = [0u8; 32];
    let mut nBuf: usize = 0;
    let mut n_copy: UInt64 = *n;

    proof {
        lemma_uint64_val_bound(*n);
        lemma_pow10_20_gt_u64_max();
        assert(pow10(0) == 1nat);
        assert(rev_digits_val(buf@, 0) == 0nat);
    }

    loop
        invariant_except_break
            0 <= nBuf <= 20,
            nBuf > 0 ==> uint64_val(n_copy) > 0,
            nBuf == 0 ==> uint64_val(n_copy) == uint64_val(*n),
        invariant
            uint64_val(*n) <= 0xFFFF_FFFF_FFFF_FFFFnat,
            pow10(20) > 0xFFFF_FFFF_FFFF_FFFFnat,
            uint64_val(n_copy) * pow10(nBuf as nat) + rev_digits_val(buf@, nBuf as nat) == uint64_val(*n),
            forall|k: int| 0 <= k < nBuf ==> b'0' <= buf[k] && buf[k] <= b'9',
        ensures
            1 <= nBuf <= 20,
            uint64_val(n_copy) == 0,
            rev_digits_val(buf@, nBuf as nat) == uint64_val(*n),
            (nBuf > 1) ==> buf[(nBuf - 1) as int] != b'0',
            (uint64_val(*n) == 0) ==> (nBuf == 1 && buf[0] == b'0'),
        decreases 20 - nBuf,
    {
        proof {
            if nBuf == 20 {
                // nBuf == 20 implies uint64_val(n_copy) >= 1, so uint64_val(n_copy) * pow10(20) >= pow10(20) > u64::MAX >= uint64_val(*n), contradiction!
                assert(uint64_val(n_copy) * pow10(20) >= pow10(20)) by (nonlinear_arith)
                    requires
                        uint64_val(n_copy) >= 1,
                ;
                assert(false);
            }
        }
        let ghost prev_buf = buf@;
        let ghost prev_val = uint64_val(n_copy);
        let q: i32 = uInt64_qrm10(&mut n_copy);
        let digit: u8 = (q as u8) + b'0';
        buf[nBuf] = digit;
        proof {
            lemma_rev_digits_push(prev_buf, buf@, nBuf as nat, digit);
            assert(pow10((nBuf + 1) as nat) == 10nat * pow10(nBuf as nat));
            assert(uint64_val(n_copy) * (10nat * pow10(nBuf as nat)) + (q as nat) * pow10(nBuf as nat)
                == (uint64_val(n_copy) * 10nat + (q as nat)) * pow10(nBuf as nat)) by (nonlinear_arith);
            assert(uint64_val(n_copy) * pow10((nBuf + 1) as nat) + rev_digits_val(buf@, (nBuf + 1) as nat)
                == uint64_val(*n));
        }
        nBuf = nBuf + 1;
        if uInt64_isZero(&n_copy) {
            proof {
                assert(uint64_val(n_copy) == 0);
                assert(uint64_val(n_copy) * pow10(nBuf as nat) == 0);
                if nBuf > 1 {
                    assert(prev_val == (q as nat));
                    assert(q > 0);
                    assert(pow10((nBuf - 1) as nat) >= 1) by {
                        lemma_pow10_pos((nBuf - 1) as nat);
                    };
                    assert(prev_val * pow10((nBuf - 1) as nat) >= 1) by (nonlinear_arith)
                        requires
                            prev_val >= 1,
                            pow10((nBuf - 1) as nat) >= 1,
                    ;
                    assert(uint64_val(*n) > 0);
                } else {
                    assert(nBuf == 1);
                    if uint64_val(*n) == 0 {
                        assert(prev_val == 0);
                        assert(q == 0);
                        assert(buf[0] == b'0');
                    }
                }
            }
            break;
        }
    }

    outbuf[nBuf] = 0u8;
    let mut i: usize = 0;
    while i < nBuf
        invariant
            1 <= nBuf <= 20,
            0 <= i <= nBuf,
            outbuf.len() == old(outbuf).len(),
            outbuf.len() >= 21,
            outbuf[nBuf as int] == 0u8,
            forall|k: int| 0 <= k < nBuf ==> b'0' <= buf[k] && buf[k] <= b'9',
            forall|k: int| 0 <= k < i ==> outbuf[k] == buf[(nBuf - k - 1) as int],
            rev_digits_val(buf@, nBuf as nat) == uint64_val(*n),
            (nBuf > 1) ==> buf[(nBuf - 1) as int] != b'0',
            (uint64_val(*n) == 0) ==> (nBuf == 1 && buf[0] == b'0'),
        decreases nBuf - i,
    {
        outbuf[i] = buf[nBuf - i - 1];
        i = i + 1;
    }

    proof {
        lemma_fwd_rev_digits(buf@, outbuf@, nBuf as nat, nBuf as nat);
        assert(pow10(0) == 1nat);
        assert(rev_digits_val(buf@, 0) == 0nat);
        assert(fwd_digits_val(outbuf@, nBuf as nat) * 1nat == fwd_digits_val(outbuf@, nBuf as nat));
    }

    nBuf
}

proof fn lemma_pow10_pos(k: nat)
    ensures
        pow10(k) >= 1,
    decreases k,
{
    if k > 0 {
        lemma_pow10_pos((k - 1) as nat);
    }
}

} // verus!

/// C: `uInt64_to_double(UInt64* n)` (bzip2.c:262-273).
/// Kept outside `verus!` because Verus does not support IEEE-754 `f64` arithmetic;
/// see `uInt64_to_u64` above for the verified exact integer value.
pub fn uInt64_to_double(n: &UInt64) -> f64 {
    let mut base: f64 = 1.0;
    let mut sum: f64 = 0.0;
    let mut i: usize = 0;
    while i < 8 {
        sum += base * (n.b[i] as f64);
        base *= 256.0;
        i += 1;
    }
    sum
}
