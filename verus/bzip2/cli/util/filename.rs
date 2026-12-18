// Filename, suffix, C-string, and exit/padding utilities from bzip2.c:
// setExit, pad, copyFileName, containsDubiousChars, zSuffix/unzSuffix, hasSuffix, mapSuffix.
// All functions are fully verified with `--no-cheating`.
use libc_io::{c_exit, c_write_stderr_bytes};
use vstd::prelude::*;

verus! {

pub const FILE_NAME_LEN: usize = 1034;
pub const FILE_NAME_MAX: usize = 1024; // FILE_NAME_LEN - 10
pub const BZ_N_SUFFIX_PAIRS: usize = 4;

/// A byte slice containing at least one NUL byte.
pub open spec fn cstr_slice_valid(s: Seq<u8>) -> bool {
    exists|z: int| 0 <= z < s.len() && s[z] == 0u8
}

/// Index of the first NUL byte in a valid NUL-terminated byte sequence.
pub open spec fn cstr_len_spec(s: Seq<u8>) -> nat
    recommends
        cstr_slice_valid(s),
{
    cstr_len_from(s, 0)
}

pub open spec fn cstr_len_from(s: Seq<u8>, i: nat) -> nat
    decreases s.len() - i,
{
    if i >= s.len() {
        0nat
    } else if s[i as int] == 0u8 {
        0nat
    } else {
        1nat + cstr_len_from(s, i + 1)
    }
}

/// Logical string bytes before the first NUL terminator.
pub open spec fn cstr_bytes(s: Seq<u8>) -> Seq<u8> {
    s.subrange(0, cstr_len_spec(s) as int)
}

pub proof fn lemma_cstr_len_props(s: Seq<u8>)
    requires
        cstr_slice_valid(s),
    ensures
        cstr_len_spec(s) < s.len(),
        s[cstr_len_spec(s) as int] == 0u8,
        forall|k: int| 0 <= k < cstr_len_spec(s) ==> s[k] != 0u8,
{
    lemma_cstr_len_from_props(s, 0);
}

proof fn lemma_cstr_len_from_props(s: Seq<u8>, i: nat)
    requires
        exists|z: int| i <= z < s.len() && s[z] == 0u8,
    ensures
        i + cstr_len_from(s, i) < s.len(),
        s[(i + cstr_len_from(s, i)) as int] == 0u8,
        forall|k: int| i <= k < i + cstr_len_from(s, i) ==> s[k] != 0u8,
    decreases s.len() - i,
{
    if s[i as int] != 0u8 {
        lemma_cstr_len_from_props(s, i + 1);
    }
}

pub proof fn lemma_cstr_len_unique(s: Seq<u8>, len: nat)
    requires
        len < s.len(),
        s[len as int] == 0u8,
        forall|k: int| 0 <= k < len ==> s[k] != 0u8,
    ensures
        cstr_slice_valid(s),
        cstr_len_spec(s) == len,
{
    assert(s[len as int] == 0u8);
    lemma_cstr_len_props(s);
    let l = cstr_len_spec(s);
    if l < len {
        assert(s[l as int] != 0u8);
    } else if len < l {
        assert(s[len as int] != 0u8);
    }
}

/// Verified `strlen` on a NUL-terminated byte slice.
pub fn cstr_len(s: &[u8]) -> (len: usize)
    requires
        cstr_slice_valid(s@),
    ensures
        len as nat == cstr_len_spec(s@),
        len < s.len(),
        s[len as int] == 0u8,
        forall|k: int| 0 <= k < len ==> s[k] != 0u8,
{
    proof {
        lemma_cstr_len_props(s@);
    }
    let ghost target = cstr_len_spec(s@);
    let mut i: usize = 0;
    while i < s.len() && s[i] != 0u8
        invariant
            0 <= i <= target,
            target < s.len(),
            s[target as int] == 0u8,
            forall|k: int| 0 <= k < i ==> s[k] != 0u8,
        decreases target - i,
    {
        i = i + 1;
    }
    i
}

/// Verified `strcmp(a, b) == 0` on NUL-terminated byte slices (used by `ISFLAG` and `hasSuffix`).
pub fn cstr_eq(a: &[u8], b: &[u8]) -> (eq: bool)
    requires
        cstr_slice_valid(a@),
        cstr_slice_valid(b@),
    ensures
        eq <==> (cstr_bytes(a@) =~= cstr_bytes(b@)),
{
    proof {
        lemma_cstr_len_props(a@);
        lemma_cstr_len_props(b@);
    }
    let ghost la = cstr_len_spec(a@);
    let ghost lb = cstr_len_spec(b@);
    let mut i: usize = 0;
    loop
        invariant
            0 <= i <= la,
            0 <= i <= lb,
            la == cstr_len_spec(a@),
            lb == cstr_len_spec(b@),
            la < a.len(),
            lb < b.len(),
            a[la as int] == 0u8,
            b[lb as int] == 0u8,
            forall|k: int| 0 <= k < la ==> a[k] != 0u8,
            forall|k: int| 0 <= k < lb ==> b[k] != 0u8,
            forall|k: int| 0 <= k < i ==> a[k] == b[k] && a[k] != 0u8,
        decreases a.len() - i,
    {
        let ca = a[i];
        let cb = b[i];
        if ca != cb {
            proof {
                if cstr_bytes(a@) =~= cstr_bytes(b@) {
                    assert(cstr_bytes(a@).len() == cstr_bytes(b@).len());
                    assert(la == lb);
                    if i < la {
                        assert(cstr_bytes(a@)[i as int] == cstr_bytes(b@)[i as int]);
                    }
                }
            }
            return false;
        }
        if ca == 0u8 {
            proof {
                assert(i == la && i == lb);
            }
            return true;
        }
        i = i + 1;
    }
}

/// Verified `strncmp(s, prefix, strlen(prefix)) == 0`.
pub fn cstr_starts_with(s: &[u8], prefix: &[u8]) -> (r: bool)
    requires
        cstr_slice_valid(s@),
        cstr_slice_valid(prefix@),
    ensures
        r <==> (cstr_len_spec(s@) >= cstr_len_spec(prefix@)
            && forall|k: int| 0 <= k < cstr_len_spec(prefix@) ==> s[k] == prefix[k]),
{
    let ns = cstr_len(s);
    let np = cstr_len(prefix);
    if ns < np {
        return false;
    }
    let mut i: usize = 0;
    while i < np
        invariant
            0 <= i <= np <= ns,
            ns as nat == cstr_len_spec(s@),
            np as nat == cstr_len_spec(prefix@),
            ns < s.len(),
            np < prefix.len(),
            forall|k: int| 0 <= k < i ==> s[k] == prefix[k],
        decreases np - i,
    {
        if s[i] != prefix[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Spec helper for substring match at `pos`.
pub open spec fn cstr_match_at(haystack: Seq<u8>, needle: Seq<u8>, pos: int) -> bool {
    let nn = cstr_len_spec(needle);
    forall|k: int| 0 <= k < nn ==> haystack[pos + k] == needle[k]
}

/// Spec for substring containment (`strstr(haystack, needle) != NULL`).
pub open spec fn cstr_contains_spec(haystack: Seq<u8>, needle: Seq<u8>) -> bool {
    let nh = cstr_len_spec(haystack);
    let nn = cstr_len_spec(needle);
    exists|pos: int| 0 <= pos <= nh - nn && #[trigger] cstr_match_at(haystack, needle, pos)
}

/// Verified `strstr(haystack, needle) != NULL` (used for `bunzip2`/`bzcat` progName detection).
pub fn cstr_contains(haystack: &[u8], needle: &[u8]) -> (r: bool)
    requires
        cstr_slice_valid(haystack@),
        cstr_slice_valid(needle@),
    ensures
        r == cstr_contains_spec(haystack@, needle@),
{
    let nh = cstr_len(haystack);
    let nn = cstr_len(needle);
    if nn == 0 {
        proof {
            assert(cstr_match_at(haystack@, needle@, 0));
        }
        return true;
    }
    if nh < nn {
        return false;
    }
    let limit = nh - nn;
    let mut pos: usize = 0;
    while pos <= limit
        invariant
            0 <= pos <= limit + 1,
            limit == nh - nn,
            nh as nat == cstr_len_spec(haystack@),
            nn as nat == cstr_len_spec(needle@),
            nh < haystack.len(),
            nn < needle.len(),
            forall|p: int| 0 <= p < pos ==> !#[trigger] cstr_match_at(haystack@, needle@, p),
        decreases limit + 1 - pos,
    {
        let mut j: usize = 0;
        let mut matched: bool = true;
        while j < nn
            invariant
                0 <= j <= nn,
                pos <= limit,
                limit == nh - nn,
                nh < haystack.len(),
                nn < needle.len(),
                nn as nat == cstr_len_spec(needle@),
                matched ==> forall|k: int| 0 <= k < j ==> haystack[pos + k] == needle[k],
                !matched ==> !cstr_match_at(haystack@, needle@, pos as int),
            ensures
                matched ==> j == nn,
            decreases nn - j,
        {
            if haystack[pos + j] != needle[j] {
                matched = false;
                break;
            }
            j = j + 1;
        }
        if matched {
            proof {
                assert(j == nn);
                assert(forall|k: int| 0 <= k < nn ==> haystack[pos + k] == needle[k]);
                assert(cstr_match_at(haystack@, needle@, pos as int));
            }
            return true;
        }
        pos = pos + 1;
    }
    false
}

/// C: `setExit(Int32 v)` (bzip2.c:697-701).
pub fn setExit(exit_value: &mut i32, v: i32)
    ensures
        *final(exit_value) == if v > *old(exit_value) { v } else { *old(exit_value) },
{
    if v > *exit_value {
        *exit_value = v;
    }
}

/// C: `pad(Char *s)` (bzip2.c:914-921).
pub fn pad(s: &[u8], longest_file_name: i32)
    requires
        cstr_slice_valid(s@),
        cstr_len_spec(s@) <= i32::MAX as nat,
{
    let slen: i32 = cstr_len(s) as i32;
    if slen >= longest_file_name {
        return;
    }
    let diff: i32 = longest_file_name - slen;
    let mut i: i32 = 0;
    while i < diff
        invariant
            0 <= i <= diff,
        decreases diff - i,
    {
        c_write_stderr_bytes(b" ");
        i = i + 1;
    }
}

/// Checked core of `copyFileName(Char* to, Char* from)` (bzip2.c:925-942).
/// Returns `false` if `strlen(from) > FILE_NAME_LEN - 10` (1024).
/// Otherwise copies `from` into `to` and NUL-pads `to[len..=1024]`, matching
/// `strncpy(to, from, FILE_NAME_LEN - 10); to[FILE_NAME_LEN - 10] = '\0';` byte-for-byte.
pub fn copyFileName_checked(to: &mut [u8], from: &[u8]) -> (ok: bool)
    requires
        old(to).len() >= FILE_NAME_LEN,
        cstr_slice_valid(from@),
    ensures
        final(to).len() == old(to).len(),
        ok <==> cstr_len_spec(from@) <= FILE_NAME_MAX,
        ok ==> {
            &&& cstr_slice_valid(final(to)@)
            &&& cstr_len_spec(final(to)@) == cstr_len_spec(from@)
            &&& cstr_len_spec(final(to)@) <= FILE_NAME_MAX
            &&& cstr_bytes(final(to)@) =~= cstr_bytes(from@)
            &&& forall|k: int| 0 <= k < cstr_len_spec(from@) ==> final(to)[k] == from[k]
            &&& forall|k: int| cstr_len_spec(from@) <= k <= FILE_NAME_MAX ==> final(to)[k] == 0u8
        },
        !ok ==> final(to)@ == old(to)@,
{
    let len = cstr_len(from);
    if len > FILE_NAME_MAX {
        return false;
    }
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len <= FILE_NAME_MAX,
            FILE_NAME_MAX < FILE_NAME_LEN <= to.len(),
            to.len() == old(to).len(),
            len as nat == cstr_len_spec(from@),
            len < from.len(),
            forall|k: int| 0 <= k < len ==> from[k] != 0u8,
            forall|k: int| 0 <= k < i ==> to[k] == from[k],
        decreases len - i,
    {
        to[i] = from[i];
        i = i + 1;
    }
    // Zero-fill indices len..=FILE_NAME_MAX (matching strncpy(..., 1024) + to[1024] = '\0')
    let mut j: usize = len;
    while j <= FILE_NAME_MAX
        invariant
            len <= j <= FILE_NAME_MAX + 1,
            FILE_NAME_MAX < FILE_NAME_LEN <= to.len(),
            to.len() == old(to).len(),
            len < from.len(),
            forall|k: int| 0 <= k < len ==> #[trigger] to[k] == from[k] && to[k] != 0u8,
            forall|k: int| len <= k < j ==> #[trigger] to[k] == 0u8,
        decreases FILE_NAME_MAX + 1 - j,
    {
        to[j] = 0u8;
        j = j + 1;
    }
    proof {
        assert(forall|k: int| 0 <= k < len ==> to@[k] != 0u8);
        lemma_cstr_len_unique(to@, len as nat);
    }
    true
}

/// C: `copyFileName(Char* to, Char* from)` (bzip2.c:925-942).
/// On overlong filename (`> 1024` bytes), prints diagnostic to stderr, calls `setExit(1)`,
/// and exits with `*exit_value`.
pub fn copyFileName(to: &mut [u8], from: &[u8], exit_value: &mut i32)
    requires
        old(to).len() >= FILE_NAME_LEN,
        cstr_slice_valid(from@),
    ensures
        final(to).len() == old(to).len(),
        cstr_slice_valid(final(to)@),
        cstr_len_spec(final(to)@) == cstr_len_spec(from@),
        cstr_len_spec(final(to)@) <= FILE_NAME_MAX,
        cstr_bytes(final(to)@) =~= cstr_bytes(from@),
        forall|k: int| cstr_len_spec(from@) <= k <= FILE_NAME_MAX ==> final(to)[k] == 0u8,
{
    if !copyFileName_checked(to, from) {
        let len = cstr_len(from);
        c_write_stderr_bytes(b"bzip2: file name\n`");
        c_write_stderr_bytes(&from[0..len]);
        c_write_stderr_bytes(
            b"'\nis suspiciously (more than 1024 chars) long.\nTry using a reasonable file name instead.  Sorry! :-)\n",
        );
        setExit(exit_value, 1);
        c_exit(*exit_value);
    }
}

/// C: `containsDubiousChars(Char* name)` (bzip2.c:1079-1093).
/// On Unix (`BZ_UNIX = 1`), filenames can contain any character, so this always returns `false`.
pub fn containsDubiousChars(_name: &[u8]) -> (r: bool)
    requires
        cstr_slice_valid(_name@),
    ensures
        r == false,
{
    false
}

/// Suffix table `zSuffix` from bzip2.c:1098-1099: `{ ".bz2", ".bz", ".tbz2", ".tbz" }`.
pub fn z_suffix(i: usize) -> (r: &'static [u8])
    requires
        i < BZ_N_SUFFIX_PAIRS,
    ensures
        cstr_slice_valid(r@),
        i == 0 ==> cstr_len_spec(r@) == 4,
        i == 1 ==> cstr_len_spec(r@) == 3,
        i == 2 ==> cstr_len_spec(r@) == 5,
        i == 3 ==> cstr_len_spec(r@) == 4,
        3 <= cstr_len_spec(r@) <= 5,
{
    if i == 0 {
        let r: &'static [u8] = &[b'.', b'b', b'z', b'2', 0u8];
        proof { lemma_cstr_len_unique(r@, 4); }
        r
    } else if i == 1 {
        let r: &'static [u8] = &[b'.', b'b', b'z', 0u8];
        proof { lemma_cstr_len_unique(r@, 3); }
        r
    } else if i == 2 {
        let r: &'static [u8] = &[b'.', b't', b'b', b'z', b'2', 0u8];
        proof { lemma_cstr_len_unique(r@, 5); }
        r
    } else {
        let r: &'static [u8] = &[b'.', b't', b'b', b'z', 0u8];
        proof { lemma_cstr_len_unique(r@, 4); }
        r
    }
}

/// Suffix table `unzSuffix` from bzip2.c:1100-1101: `{ "", "", ".tar", ".tar" }`.
pub fn unz_suffix(i: usize) -> (r: &'static [u8])
    requires
        i < BZ_N_SUFFIX_PAIRS,
    ensures
        cstr_slice_valid(r@),
        i == 0 ==> cstr_len_spec(r@) == 0,
        i == 1 ==> cstr_len_spec(r@) == 0,
        i == 2 ==> cstr_len_spec(r@) == 4,
        i == 3 ==> cstr_len_spec(r@) == 4,
        cstr_len_spec(r@) <= 4,
{
    if i == 0 || i == 1 {
        let r: &'static [u8] = &[0u8];
        proof { lemma_cstr_len_unique(r@, 0); }
        r
    } else {
        let r: &'static [u8] = &[b'.', b't', b'a', b'r', 0u8];
        proof { lemma_cstr_len_unique(r@, 4); }
        r
    }
}

/// Spec predicate for `hasSuffix(s, suffix)`.
pub open spec fn has_suffix_spec(s: Seq<u8>, suffix: Seq<u8>) -> bool {
    let ns = cstr_len_spec(s);
    let nx = cstr_len_spec(suffix);
    ns >= nx && forall|k: int| 0 <= k < nx ==> s[(ns - nx) + k] == suffix[k]
}

/// C: `hasSuffix(Char* s, const Char* suffix)` (bzip2.c:1103-1111).
pub fn hasSuffix(s: &[u8], suffix: &[u8]) -> (r: bool)
    requires
        cstr_slice_valid(s@),
        cstr_slice_valid(suffix@),
    ensures
        r == has_suffix_spec(s@, suffix@),
{
    let ns = cstr_len(s);
    let nx = cstr_len(suffix);
    if ns < nx {
        return false;
    }
    let start = ns - nx;
    let mut k: usize = 0;
    while k < nx
        invariant
            0 <= k <= nx <= ns,
            start == ns - nx,
            ns as nat == cstr_len_spec(s@),
            nx as nat == cstr_len_spec(suffix@),
            ns < s.len(),
            nx < suffix.len(),
            forall|j: int| 0 <= j < k ==> s[start + j] == suffix[j],
        decreases nx - k,
    {
        if s[start + k] != suffix[k] {
            return false;
        }
        k = k + 1;
    }
    true
}

/// C: `mapSuffix(Char* name, const Char* oldSuffix, const Char* newSuffix)` (bzip2.c:1113-1122).
/// Proves absence of buffer overflow whenever the resulting string fits in `name`.
pub fn mapSuffix(name: &mut [u8], oldSuffix: &[u8], newSuffix: &[u8]) -> (r: bool)
    requires
        cstr_slice_valid(old(name)@),
        cstr_slice_valid(oldSuffix@),
        cstr_slice_valid(newSuffix@),
        has_suffix_spec(old(name)@, oldSuffix@) ==>
            (cstr_len_spec(old(name)@) - cstr_len_spec(oldSuffix@) + cstr_len_spec(newSuffix@) + 1
                <= old(name).len()),
    ensures
        final(name).len() == old(name).len(),
        r == has_suffix_spec(old(name)@, oldSuffix@),
        !r ==> final(name)@ == old(name)@,
        r ==> {
            let ns = cstr_len_spec(old(name)@);
            let nx = cstr_len_spec(oldSuffix@);
            let ny = cstr_len_spec(newSuffix@);
            let stem = (ns - nx) as nat;
            &&& cstr_slice_valid(final(name)@)
            &&& cstr_len_spec(final(name)@) == stem + ny
            &&& forall|k: int| 0 <= k < stem ==> final(name)[k] == old(name)[k]
            &&& forall|k: int| 0 <= k < ny ==> final(name)[stem + k] == newSuffix[k]
            &&& final(name)[(stem + ny) as int] == 0u8
        },
{
    if !hasSuffix(name, oldSuffix) {
        return false;
    }
    let ns = cstr_len(name);
    let nx = cstr_len(oldSuffix);
    let ny = cstr_len(newSuffix);
    let stem = ns - nx;
    name[stem] = 0u8;
    let mut k: usize = 0;
    while k < ny
        invariant
            0 <= k <= ny,
            stem == ns - nx,
            stem + ny + 1 <= name.len(),
            name.len() == old(name).len(),
            ns as nat == cstr_len_spec(old(name)@),
            nx as nat == cstr_len_spec(oldSuffix@),
            ny as nat == cstr_len_spec(newSuffix@),
            ny < newSuffix.len(),
            forall|j: int| 0 <= j < stem ==> name[j] == old(name)[j] && name[j] != 0u8,
            forall|j: int| 0 <= j < ny ==> newSuffix[j] != 0u8,
            forall|j: int| 0 <= j < k ==> name[stem + j] == newSuffix[j] && name[stem + j] != 0u8,
        decreases ny - k,
    {
        name[stem + k] = newSuffix[k];
        k = k + 1;
    }
    name[stem + ny] = 0u8;
    proof {
        assert forall|j: int| 0 <= j < stem + ny implies name@[j] != 0u8 by {
            if j < stem {
                assert(name[j] != 0u8);
            } else {
                let d = j - stem;
                assert(0 <= d < ny);
                assert(name[stem + d] == newSuffix[d]);
                assert(newSuffix[d] != 0u8);
            }
        };
        lemma_cstr_len_unique(name@, (stem + ny) as nat);
    }
    true
}

/// Applies the `zSuffix -> unzSuffix` mapping loop from `bzip2.c::uncompress` (lines 1344-1346).
/// Proves that any filename with `len <= FILE_NAME_MAX` in a `FILE_NAME_LEN` buffer never overflows
/// because every `unzSuffix[i]` is no longer than `zSuffix[i]`.
pub fn map_bz2_suffix(out_name: &mut [u8]) -> (mapped: bool)
    requires
        old(out_name).len() >= FILE_NAME_LEN,
        cstr_slice_valid(old(out_name)@),
        cstr_len_spec(old(out_name)@) <= FILE_NAME_MAX,
    ensures
        final(out_name).len() == old(out_name).len(),
        cstr_slice_valid(final(out_name)@),
        cstr_len_spec(final(out_name)@) <= FILE_NAME_MAX,
{
    let mut i: usize = 0;
    while i < BZ_N_SUFFIX_PAIRS
        invariant
            0 <= i <= BZ_N_SUFFIX_PAIRS,
            out_name.len() == old(out_name).len(),
            out_name.len() >= FILE_NAME_LEN,
            cstr_slice_valid(out_name@),
            cstr_len_spec(out_name@) <= FILE_NAME_MAX,
        decreases BZ_N_SUFFIX_PAIRS - i,
    {
        let old_suf = z_suffix(i);
        let new_suf = unz_suffix(i);
        if mapSuffix(out_name, old_suf, new_suf) {
            return true;
        }
        i = i + 1;
    }
    false
}

/// Verified `strcat` with explicit buffer-capacity proof.
pub fn cstr_append(dst: &mut [u8], src: &[u8])
    requires
        cstr_slice_valid(old(dst)@),
        cstr_slice_valid(src@),
        cstr_len_spec(old(dst)@) + cstr_len_spec(src@) + 1 <= old(dst).len(),
    ensures
        final(dst).len() == old(dst).len(),
        cstr_slice_valid(final(dst)@),
        cstr_len_spec(final(dst)@) == cstr_len_spec(old(dst)@) + cstr_len_spec(src@),
        forall|k: int| 0 <= k < cstr_len_spec(old(dst)@) ==> final(dst)[k] == old(dst)[k],
        forall|k: int| 0 <= k < cstr_len_spec(src@) ==> final(dst)[cstr_len_spec(old(dst)@) + k] == src[k],
        final(dst)[(cstr_len_spec(old(dst)@) + cstr_len_spec(src@)) as int] == 0u8,
{
    let nd = cstr_len(dst);
    let ns = cstr_len(src);
    let mut k: usize = 0;
    while k < ns
        invariant
            0 <= k <= ns,
            nd + ns + 1 <= dst.len(),
            dst.len() == old(dst).len(),
            nd as nat == cstr_len_spec(old(dst)@),
            ns as nat == cstr_len_spec(src@),
            ns < src.len(),
            forall|j: int| 0 <= j < nd ==> dst[j] == old(dst)[j] && dst[j] != 0u8,
            forall|j: int| 0 <= j < ns ==> src[j] != 0u8,
            forall|j: int| 0 <= j < k ==> dst[nd + j] == src[j] && dst[nd + j] != 0u8,
        decreases ns - k,
    {
        dst[nd + k] = src[k];
        k = k + 1;
    }
    dst[nd + ns] = 0u8;
    proof {
        assert forall|j: int| 0 <= j < nd + ns implies dst@[j] != 0u8 by {
            if j < nd {
                assert(dst[j] != 0u8);
            } else {
                let d = j - nd;
                assert(0 <= d < ns);
                assert(dst[nd + d] == src[d]);
                assert(src[d] != 0u8);
            }
        };
        lemma_cstr_len_unique(dst@, (nd + ns) as nat);
    }
}

} // verus!
