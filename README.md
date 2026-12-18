# bzip2-verus

Complete translation and formal verification of **bzip2** (`bzip2` CLI + `libbz2` CLI-reachable paths + `bzip2recover`) in [Verus](https://github.com/verus-lang/verus), using raw pointers and per-cell permission tokens (`vstd::raw_ptr`). Every `bzip2` crate verifies with `--no-cheating` (zero `assume`, `admit`, `external_body`, `assume_specification`, or `global layout`) and compiles into standalone 100%-Verus binaries (`build/e2e/bzip2_verus` and `build/e2e/bzip2recover_verus`) linking zero C bzip2 source files.

## Layout

The repository separates shared verified primitives, C standard library / POSIX specifications (`verus/libc/`), and translated bzip2 components (`verus/bzip2/`, mirroring `bzip2/` 1-to-1):

```
bzip2/                         upstream bzip2 at f5dfc96 (submodule)
patches/                       patches applied before translation (patches/README.md)
verus/
  verify.sh                    verify all crates (--no-cheating) and build both binaries
  common/                      shared verified primitives (arr.rs, estate.rs, crctable.rs)
  libc/                        C standard library & POSIX specifications (same tier as bzip2)
    spec/                      malloc/free, bzalloc/bzfree callbacks, BzStream
    io/                        FILE*, FilePerm, FdPerm, stdio & POSIX syscalls
  bzip2/                       1-to-1 mirror of bzip2/ C sources (all --no-cheating)
    huffman/                   ← huffman.c      (sum.rs [proof], huffman.rs [exec], lib.rs)
    blocksort/                 ← blocksort.c    (spec.rs, fallback_spec.rs, fallback_mem.rs,
                                                 shell_proof.rs, main_sort_proof.rs [proof],
                                                 gtu.rs, qsort.rs, main_sort.rs, fallback.rs,
                                                 block_sort.rs [exec])
    compress/                  ← compress.c     (mem.rs [proof], bits.rs, compress.rs,
                                                 send.rs, block.rs [exec])
    decompress/                ← decompress.c   (types.rs [spec], lemmas.rs [proof],
                                                 huffman.rs, decompress.rs [exec], ffi.rs)
    bzlib/                     ← bzlib.c
      comp/                    compression stream layer (spec.rs, stream.rs)
      decomp/                  decompression stream layer (bzlib.rs, ffi.rs)
      file/                    CLI-reachable FILE* API (file_api.rs)
    cli/                       ← bzip2.c
      util/                    uInt64, filename/suffix, Cell list, CLI flag parser
      io/                      state.rs, errors.rs, files.rs, streams.rs, driver.rs
      bin/                     main.rs -> build/e2e/bzip2_verus
    bzip2recover/              ← bzip2recover.c (spec.rs, bitstream.rs, recover.rs,
                                                 main.rs -> build/e2e/bzip2recover_verus)
tests/                         per-module & end-to-end differential tests + corpus
```

## Verification Summary (`bash verus/verify.sh`)

| Crate | Source | Verus (`--no-cheating`) |
|---|---|---|
| `verus/common` | shared `Arr<T>`, `EState`, `crctable.c` | 27 verified, 0 errors |
| `verus/bzip2/huffman` | `huffman.c` | 74 verified, 0 errors |
| `verus/bzip2/blocksort` | `blocksort.c` | 330 verified, 0 errors |
| `verus/bzip2/compress` | `compress.c` | 53 verified, 0 errors |
| `verus/bzip2/decompress` | `decompress.c` | 236 verified, 0 errors |
| `verus/bzip2/bzlib/comp` | `bzlib.c` (compress) | 45 verified, 0 errors |
| `verus/bzip2/bzlib/decomp` | `bzlib.c` (decompress) | 35 verified, 0 errors |
| `verus/bzip2/bzlib/file` | `bzlib.c` (`FILE*` API) | 47 verified, 0 errors |
| `verus/bzip2/cli/util` | `bzip2.c` (pure/flags) | 110 verified, 0 errors |
| `verus/bzip2/cli/io` | `bzip2.c` (streams/files) | 94 verified, 0 errors |
| `verus/bzip2/cli/bin` | `bzip2.c` (`main`) | 9 verified, 0 errors |
| `verus/bzip2/bzip2recover` | `bzip2recover.c` | 63 verified, 0 errors |
| **Total** | | **1,123 verified, 0 errors** |

## Running Verification & Tests

```bash
# Verify every crate (--no-cheating) and build build/e2e/{bzip2_verus,bzip2recover_verus}
bash verus/verify.sh

# End-to-end differential tests against patched C bzip2 and bzip2recover
bash tests/e2e/run.sh
bash tests/bzip2recover/run.sh
```
