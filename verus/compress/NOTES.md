# generateMTFValues in Verus

`makeMaps_e` and `generateMTFValues` of bzip2 compress.c (lines 105-231 of
the patched tree `build/src`), translated statement by statement into Verus,
with raw pointers and permissions for the C pointers, and verified free of
undefined behaviour, including reads of uninitialized memory.

| File | Contents |
|---|---|
| `../common/estate.rs` | `EState` of bzlib_private.h:196-267, `#[repr(C)]`, C field order and types |
| `compress.rs` | the statement (`pre`, `post`, `compress_block_pre`) and the translation, the C as comments with file:line |
| `mem.rs` | arr1 as two element types: `retype` of a dead u32 cell into two u16 cells |
| `lib.rs` | crate root, the checked entry, the extern "C" boundary (trusted) |
| `../common/arr.rs` | the shared array library, used as is |
| `../../tests/compress/` | the differential test (`diff.c`, `run.sh`) |

## What is verified

`generateMTFValues(s, sp, a1, a2)` (compress.rs) with

- `requires pre(old(sp).value(), a1, *a2)`: the `Pre` of the Lean pilot
  (Spec/compress.lean) with permissions. `0 <= nblock <= 2^30`; `a1` holds
  the `n` u32 cells of arr1, with `ptr` and `mtfv` the same address and
  provenance, 4-aligned; Lean's `ptr.size >= nblock` and
  `mtfv.size >= nblock + 1` become `nblock <= n` and `nblock + 1 <= 2n`;
  `a2` holds the bytes of arr2, `nblock <= a2.n`; `ptr[0 .. nblock)` is
  written with values below `nblock`; `block[0 .. nblock)` is written and
  every byte of it is marked in `inUse`. Nothing is required of `nInUse`,
  `unseqToSeq`, `mtfFreq` or `nMTF`: they may be uninitialized.
- `ensures post(...)`: the fields read are unchanged; `nInUse` is written and
  `unseqToSeq[c]` is written, below `nInUse`, for every byte `c` in use;
  `mtfFreq[0 .. EOB]` and `nMTF` are written, `1 <= nMTF <= nblock + 1`;
  arr1 comes back as the u16 cells `[0, 2k)`, of which `mtfv[0 .. nMTF)` are
  written, and the u32 cells `[k, n)`, `k = max(nblock, 1)`.
- `compress_block_pre` is the Lean `CompressBlockPre` (block size `bs`,
  `n = 100000 * bs`, arr2 of `4 * (n + 34)` bytes, `nblock <= n - 14`,
  `ptr[0 .. nblock)` a permutation of `0 .. nblock-1`, stated as in range and
  injective); `pre_of_compress_block` proves it implies `pre` (empty proof).

Verification of a function in Verus means: no integer overflow of a C
signed type, every index and pointer offset in bounds, every read of a cell
of arr1, arr2, `yy`, `unseqToSeq`, `mtfFreq` or `nInUse` after a write, every
u16 write of `mtfv` on bytes of a `ptr` cell already read (and so `wr <= i`),
both `AssertD`s proved, and the loops terminate.

`makeMaps_e` is verified on its own with no precondition beyond the EState
permission; its postcondition is `mapped`.

## How each C object is represented

| C | Verus |
|---|---|
| `EState* s` | `s: *mut EState` and `Tracked<&mut PointsTo<EState>>`; `ptr_mut_ref` gives the `&mut EState` whose fields are used as values |
| `EState` | `#[repr(C)] struct EState`, every field of bzlib_private.h in order with its C type; fields that may be uninitialized at the call are `MaybeUninit<T>` (same layout); size 55776 and alignment 8 checked by a rustc `const` assert and by the harness |
| `Int32 nblock`, `Bool inUse[256]`, `Int32 blockSize100k` | `i32`, `[u8; 256]`, `i32`: read, initialized before the call |
| `Int32 nInUse`, `Int32 nMTF` | `MaybeUninit<i32>` |
| `UChar unseqToSeq[256]` | `[MaybeUninit<u8>; 256]`; a read is `assume_init`, whose precondition (the entry was written) Verus proves |
| `Int32 mtfFreq[258]` | `[MaybeUninit<i32>; 258]` |
| `UInt32* ptr` (arr1) | `*mut u32`; permission: the u32 cells `[i, n)` of arr1, `Map<int, PointsTo<u32>>` taken from an `Arr<u32>` |
| `UInt16* mtfv` (arr1) | `*mut u16`, same address and provenance; permission: `Arr<u16>` of the u16 cells `[0, 2i)`, made by `retype` from the u32 cells already read |
| `UChar* block` (arr2) | `*mut u8`; permission `&Arr<u8>` (read only) |
| `UChar yy[256]` (local) | `[MaybeUninit<u8>; 256]`, starts `MaybeUninit::uninit()` |
| `UChar* ryy_j` (into `yy`) | `usize`, the index of the cell it points to |
| `Int32 i, j, zPend, wr, EOB` | `i32`; overflow is proved absent |
| `UChar ll_i, rtmp, rll_i, rtmp2` | `u8` |
| `AssertD(c, msg)` | `assert(c)`, proved; no run time code (as in the C without `BZ_DEBUG`) |
| `mtfv[wr] = v`, `block[j]`, `ptr[i]` | `arr::wr`, `arr::rd`, `mem::rd_hi`: `with_addr` on the base, in bounds by the permission |

## Trusted items

1. `verus_generateMTFValues` (lib.rs, outside `verus!`, 3 lines): the
   `extern "C"` entry. It makes the three permissions with
   `Tracked::assume_new()` and calls the verified `generateMTFValues_checked`.
   Reason: there is no other way to obtain a permission for memory that C
   allocated. What it assumes is the `requires` of `generateMTFValues_checked`:
   `s` points to an EState that is a valid Rust value (the plain fields are
   initialized), and `boundary` (lib.rs): for a block size in 1..9, arr1 has
   `100000 * blockSize100k` u32 cells at `s->ptr` (= `s->mtfv`, 4-aligned),
   arr2 has `(n + 34) * 4` bytes at `s->block`, and their first `nblock`
   cells are written; also that nothing else touches the EState, arr1 or arr2
   during the call, and that the C struct layout is the Rust one (only the
   size is checked).
2. Verus, vstd and its axioms (`raw_ptr`, the `MaybeUninit` specifications,
   the layout axioms `layout_of_primitives` and `align_properties`), rustc.

The rest of the value precondition (block size, `nblock` range, `ptr[k] <
nblock`, `inUse[block[k]] != 0`) is checked at run time by the verified
`generateMTFValues_checked`, which returns -1 without calling the
translation when it fails. There is no `assume`, `admit`, `external_body`,
`external` or `assume_specification` in the crate. The `unsafe { x.assume_init() }`
blocks are verified calls (vstd gives `assume_init` the precondition that
the cell is initialized).

## `--no-cheating`

Measured 2026-12-18. The first version flagged four items, the `global
layout` directives (`EState is size == 55776, align == 8`, and `u32`, `u16`,
`u8`), reported as "`external_body`/`assume_specification` not allowed".
They were replaced: the EState size and alignment by a rustc `const` assert
(outside `verus!`, a compile time check), the primitive alignments by
`lemma_align_u16` (mem.rs), which derives from vstd's `align_properties` that
an even address is aligned for u16. Since then `--no-cheating` flags nothing
(`37 verified, 0 errors`). It does not see the trusted entry: code outside
`verus!` is not verified, so its `Tracked::assume_new()` is not flagged.

## Deviations from the C

- `ryy_j` is an index into `yy`, not a pointer: Verus gives no permission for
  a pointer to a local, and `yy` is a `MaybeUninit` array as asked.
  `ryy_j++` keeps an explicit `assert(ryy_j < 256)` for the C rule that the
  pointer stays in its object; `j = ryy_j - &(yy[0])` is `ryy_j as i32`.
- `yy[1] = yy[0]` reads `yy[0]` as a value (`assume_init`), stricter than
  copying the `MaybeUninit`.
- `ll_i = s->unseqToSeq[block[j]]` is two statements (`c = block[j]`, then
  the table read); `j = ptr[i]-1` is three (`p = ptr[i]`, `d =
  p.wrapping_sub(1)`, `j = d as i32` with truncation). The conversion of the
  UInt32 `ptr[i]-1` to Int32 is implementation-defined in C; the translation
  takes gcc's (modulo 2^32), as the Lean pilot (its A4). It gives -1 only for
  `ptr[i] == 0`.
- `generateMTFValues` reads `s->ptr`, `s->block`, `s->mtfv` through
  `ptr_ref`, calls `makeMaps_e` with the raw pointer and the permission, and
  only then takes the `&mut EState`.
- `for` loops are `while` loops; C's implicit conversions and promotions are
  written as casts (`as u8`, `as u16`, `as i32`, `as usize`).
- Both run-flush blocks (compress.c:174-188, 212-226) are kept, with their
  own loop invariants; the Lean pilot shares one function (its A6).
- `generateMTFValues_checked` and the `-1` result exist only at the boundary.
- Ghost only, no run time effect: `retype` after `ptr[i]` is read, and for
  `nblock == 0` a `retype` of the u32 cell 0, whose bytes then hold `mtfv[0]`
  (EOB).
- `generateMTFValues` has `#[verifier::rlimit(30)]` and
  `#[verifier::loop_isolation(false)]`. The default rlimit 10 fails on its
  body; 15 fails, 20 passes (measured 2026-12-18).

## Tests

`tests/compress/run.sh build` makes `build/src`, verifies the crate with
`--no-cheating` and compiles it twice into a staticlib (`-C opt-level=2`;
and `-C opt-level=1` with overflow checks and debug assertions), then links
`tests/compress/diff.c` with gcc `-O2`, and with clang-21 ASan, UBSan and
`-DBZ_DEBUG`. `run.sh diff` runs both on `tests/corpus/c`.

`diff.c` includes the real compress.c, decodes each input as the Lean
pilot's `compress_fuzz.c` does, copies the state into fresh allocations, runs
the C `generateMTFValues` on one copy and `verus_generateMTFValues` on the
other, and compares the whole EState (pointer fields aside), all of arr1,
arr2 and ftab byte for byte, and the return value (0).

Measured 2026-12-18:

| | gcc -O2 | clang-21 ASan+UBSan, `-DBZ_DEBUG` |
|---|---|---|
| Inputs | 76 | 76 |
| MTF symbols written (sum of nMTF) | 9,099,824 | 9,099,824 |
| Largest nblock | 899,986 | 899,986 |
| Mismatches | 0 | 0 |
| Sanitizer reports, AssertD failures, Rust panics | 0 | 0 |

The `-v` dumps of the two runs are equal, and the C part of the dump is
byte-equal to the Lean pilot's `build/test/c_O2.txt`. `run.sh build` took
7.78 s and `run.sh diff` 1.66 s wall.

Checks of the checks (scratch, `build/tmp/mut`, rerun on the final code): 15 mutants of the
translation, the statement and the checked entry, each verified separately.
14 were rejected (no `retype`; `AssertD(wr < i)`; `unseqToSeq[7]` never
written; `yy` initialized one short; no `retype` for `nblock == 0`; `yy[0]`
not written after the shift; `EOB` one too large; `j` one past the block;
`assert(ryy_j < 255)`; `pre` without the mtfv size, without the `inUse`
marks, without the `ptr` range, without the `nblock` bound; the checked entry
without the `inUse` check). One was accepted: `zPend = (zPend - 1) / 2` in
the run loop, which is still safe but wrong; the differential test reports
35 mismatches of 76 on it.

## Numbers

Measured 2026-12-18, from `date` at each step (inner boundaries are the nearest
stamp, within a minute); the minutes are wall clock of
one agent session, all of it active.

| Step | Time | Minutes |
|---|---|---|
| Reading the survey, arr.rs, the Lean pilot, the C | 01:09:31 to 01:18:06 | 8.6 |
| Translation, statement and invariants written in one pass | 01:18:06 to 01:20:00 | 1.9 |
| Proof: from the first `verus` run to 0 errors (one alignment fact, the loop-break rule of `loop_isolation(false)`, the rlimit, the `global layout`s) | 01:20:00 to 01:22:00 | 2.0 |
| Mutation checks of the proof | 01:22:00 to 01:23:02 | 1.0 |
| Tests: compile, harness, runs, mutant run | 01:23:12 to 01:25:00 | 1.8 |
| Clean-up (triggers, promotions as casts), recount, timing | 01:25:00 to 01:27:25 | 2.4 |
| These notes, mutation checks rerun on the final code | 01:27:25 to 01:29:13 | 1.8 |
| Total | 01:09:31 to 01:29:13 | 19.7 |

Lines (a scratch classifier, `build/tmp/count/count.py`; lines of braces only
and blank lines not counted):

| File | Exec | Ghost (spec, proof, clauses) | C in comments | Other comments |
|---|---|---|---|---|
| compress.rs | 110 | 223: statement 80, the two contracts 16, proof in the bodies 127 | 154 | 44 |
| estate.rs | 50 (the struct, constants) | 4 | 0 | 12 |
| mem.rs | 3 (`rd_hi`) | 86 | 0 | 14 |
| lib.rs | 25 (checked entry) | 25 | 0 | 14 |
| Outside `verus!` | 10 (module lines, 2 const asserts, trusted entry 3) | | | |
| Total | 188 | 338 | 154 | 84 |

The translated functions alone are 109 exec lines (the last line of
compress.rs, `Tracked(Arr1 { lo, hi })`, counted exec, is ghost) against 143
ghost lines in their contracts and bodies. For reference, `wc -l` of the
Lean pilot: Bzip2/compress.lean 419, Spec/compress.lean 69,
Proofs/compress/Safety.lean 515.

Verification (`verus verus/compress/lib.rs --crate-type=lib --no-cheating`,
three runs): 1.92 to 1.93 s wall, 1.88 s Verus total time, 37 items
verified; SMT time 1.46 s, of which `generateMTFValues` 1.27 s (rlimit count
32,071,022), `makeMaps_e` 0.014 s, `retype` 0.034 s, the checked entry
0.023 s; maximum resident set 0.52 GB (`/usr/bin/time`).

## The three hardest points

1. arr1 as two types: the u32 `ptr` cells become u16 `mtfv` cells only once
   read, which needs the ghost split of the permission (`retype`) and the
   bound `wr + zPend <= i` with, inside each run flush, `wr + zPend + 1 <=
   W`; then `AssertD(wr <= i)` follows. The EOB write when `nblock == 0`
   needs a cell beyond the block (`nblock + 1 <= 2n`).
2. The MTF shift: that `ryy_j` stays inside `yy` and reads only written
   cells needs `yy[0 .. nInUse)` to hold every value below `nInUse`, kept
   across the shift with a ghost copy of `yy` and an explicit witness for
   each value.
3. Verus mechanics, not the C: `loop_isolation(false)` rejects
   `invariant_except_break`/`ensures`, the 400-line body needs a larger
   rlimit, and `align_of::<u16>()` is unknown without a `global layout`,
   which `--no-cheating` rejects.
