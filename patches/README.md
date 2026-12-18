# Patches

The checked source is `bzip2/` (f5dfc96) with these ten patches applied in
filename order. Each patch message has the rationale (and reproducer where applicable).

| Patch | What it fixes |
|---|---|
| `blocksort-0001-zero-bhtab-sentinel.patch` | `fallbackSort` zeroes `2 + (nblock / 32)` words of `bhtab`, but the sentinel loop performs read-modify-write up to bit `nblock + 63` (word `(nblock + 63) / 32`), touching the uninitialized word `bhtab[nBhtab]` whenever `nblock % 32 != 0`. |
| `bzip2recover-0001-pass2-wrblock-bound.patch` | Pass 2 of `bzip2recover` checks `wrBlock >= rbCtr` before incrementing `wrBlock`, advancing `wrBlock` to `rbCtr` after the last recovered block and reading past `rbStart[0..rbCtr-1]` / `rbEnd[0..rbCtr-1]`. |
| `cli-0001-close-reader-before-forced-copy.patch` | `bzip2 -df` leaks the `BZFILE` and the `DState` of an input that is not bzip2 (the forced copy skips `BZ2_bzReadClose`). |
| `cli-0002-check-stat-before-reading-mode.patch` | `bzip2` reads an uninitialized `st_mode` when `stat` fails on an input that went away. |
| `cli-0003-close-input-on-test-errors.patch` | `bzip2 -t` leaks the input file descriptor on a corrupt or truncated stream. |
| `cli-0004-avoid-cli-integer-overflows.patch` | Widens `myMalloc`, `addFlagsFromEnvVar`, `pad`, and the short-flag scan index to `size_t`, checks `5 + strlen(name)` wraparound in `snocString`, bounds total argument cells to `INT_MAX`, saturates `longestFileName` at `INT_MAX`, and guards `verbosity` and `numFilesProcessed` against signed overflow. |
| `counters-0001-compression-blocks.patch` | The compressor's block counter `blockNo` (`Int32`) overflows after 2^31 - 1 blocks of a stream; it becomes unsigned, with a flag for the first block. |
| `counters-0002-decompression-blocks.patch` | The decompressor's block counter `currBlockNo` (`Int32`) overflows after 2^31 - 1 blocks of a stream; it becomes a `UInt32`. |
| `counters-0003-first-stream-flag.patch` | `bzip2`'s stream counter (`Int32`) overflows after 2^31 concatenated streams; it becomes a flag for the first stream. |
| `decompress-0001-zero-ll4-on-alloc.patch` | Small-mode `BZ2_decompress` leaves `s->ll4` uninitialized after `BZALLOC`, so `SET_LL4` performs read-modify-write on uninitialized heap bytes. |

The [Rust runner](../tools/lab/native.rs) reads the submodule commit
recorded in the parent repository's `HEAD`, exports a clean archive, and
applies the patches in order with `--fuzz=0`. Commands that use C regenerate
`build/lab/src` and leave the submodule checkout untouched. Run
`git submodule update --init` once, then use any [differential command](../docs/testing.md).
