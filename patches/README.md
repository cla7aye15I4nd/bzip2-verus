# Patches

The checked source is `bzip2/` (f5dfc96) with these seven patches applied in
filename order. Each patch message has the rationale (and reproducer where applicable).

| Patch | What it fixes |
|---|---|
| `blocksort-0001-zero-bhtab-sentinel.patch` | `fallbackSort` zeroes `2 + (nblock / 32)` words of `bhtab`, but the sentinel loop performs read-modify-write up to bit `nblock + 63` (word `(nblock + 63) / 32`), touching the uninitialized word `bhtab[nBhtab]` whenever `nblock % 32 != 0`. |
| `cli-0001-close-reader-before-forced-copy.patch` | `bzip2 -df` leaks the `BZFILE` and the `DState` of an input that is not bzip2 (the forced copy skips `BZ2_bzReadClose`). |
| `cli-0002-check-stat-before-reading-mode.patch` | `bzip2` reads an uninitialized `st_mode` when `stat` fails on an input that went away. |
| `cli-0003-close-input-on-test-errors.patch` | `bzip2 -t` leaks the input file descriptor on a corrupt or truncated stream. |
| `counters-0001-compression-blocks.patch` | The compressor's block counter `blockNo` (`Int32`) overflows after 2^31 - 1 blocks of a stream; it becomes unsigned, with a flag for the first block. |
| `counters-0002-decompression-blocks.patch` | The decompressor's block counter `currBlockNo` (`Int32`) overflows after 2^31 - 1 blocks of a stream; it becomes a `UInt32`. |
| `counters-0003-first-stream-flag.patch` | `bzip2`'s stream counter (`Int32`) overflows after 2^31 concatenated streams; it becomes a flag for the first stream. |

Only counters-0002 changes code that is translated here (the type of
`currBlockNo` in `BZ2_decompress`). counters-0001 changes compress.c, but not
`makeMaps_e` or `generateMTFValues`.

To make the patched tree (as the tests do):

```
mkdir -p build/src
git -C bzip2 archive HEAD | tar -x -C build/src
for p in patches/*.patch; do patch -d build/src -p1 < "$p"; done
```
