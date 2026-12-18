# bzip2-verus

A trial: two bzip2 functions, `generateMTFValues` (compress.c) and
`BZ2_decompress` (decompress.c), translated almost line by line into
[Verus](https://github.com/verus-lang/verus) with raw pointers and permission
tokens (`vstd::raw_ptr`), and verified free of undefined behaviour, including
reads of uninitialized memory.

The same two functions translated into Lean are in the companion repository
`bzip2-lean`.

Status on 2026-12-18: `generateMTFValues` (with `makeMaps_e`) is translated
and verified; `BZ2_decompress` is in progress.

## generateMTFValues

Under `pre` (the Lean pilot's `Pre`, stated over the permissions of the two
allocations `arr1` and `arr2`), the translation has no signed overflow, no
index or pointer offset out of bounds, and no read of a cell that was never
written (`yy`, `unseqToSeq`, `mtfFreq`, `nInUse`, `arr1`, `arr2`). Both
`AssertD` checks hold, and every write of `mtfv` lands on a `ptr` cell of
`arr1` that was already read. The trusted code is the `extern "C"` entry (3
lines) that creates the permissions for memory the C allocated, plus Verus,
vstd and rustc. `--no-cheating` reports nothing. Details:
[verus/compress/NOTES.md](verus/compress/NOTES.md).

The compiled translation was run against the C on the 76 inputs of
`tests/corpus/c` (9,099,824 MTF symbols, blocks up to 899,986 bytes): 0
mismatches with gcc -O2 and 0 under ASan+UBSan.

Measured on 2026-12-18. Lines are non-blank lines outside comments (for Verus,
lines holding only braces are not counted either); the shared `arr.rs`, 11
executable and 167 ghost lines, is not included.

| | Lean pilot | Verus |
|---|---|---|
| Time, from reading to tests passing | 23 min | 19.7 min |
| Translation | 189 lines | 188 executable lines |
| Statement and proof | 482 lines | 338 ghost lines |
| Checking | | 1.92 s |

## Layout

| Path | Contents |
|---|---|
| `bzip2/` | upstream bzip2 at f5dfc96, a shallow submodule |
| `patches/` | the six patches applied before translation ([patches/README.md](patches/README.md)) |
| `verus/common/arr.rs` | permissions for a C array behind a raw pointer, one per cell |
| `verus/compress/` | `makeMaps_e` and `generateMTFValues` |
| `tests/` | differential tests and the minimized inputs (`tests/corpus/`, from bzip2-lean) |
