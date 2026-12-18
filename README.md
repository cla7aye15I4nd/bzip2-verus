# bzip2-verus

This project translates the **bzip2** CLI, the libbz2 paths it uses, and **bzip2recover** into [Verus](https://github.com/verus-lang/verus). Both binaries use raw pointers with per-element permissions and link no C bzip2 sources.

The shared primitives and translated crates verify with `--no-cheating`. Their proofs cover memory accesses and selected algorithm properties under trusted FFI contracts. See [Verification scope](docs/verification.md) for examples, assumptions and limits.

## Layout

```
bzip2/                         upstream bzip2 at f5dfc96 (submodule)
patches/                       patches applied before translation (patches/README.md)
tools/lab/                     Rust runner for verification, differential tests, fuzzing and replay
verus/
  common/                      shared verified primitives (arr.rs, estate.rs, crctable.rs)
  ffi/bzlib.rs                 trusted bzlib.h ABI, BzStream and allocator callbacks
  libc/                        trusted C standard library and POSIX specifications
    spec/                      malloc/free and allocation metadata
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
      bin/                     main.rs -> build/lab/release/bzip2_verus
    bzip2recover/              ← bzip2recover.c (spec.rs, bitstream.rs, recover.rs,
                                                 main.rs -> build/lab/release/bzip2recover_verus)
tests/                         per-module & end-to-end differential tests + corpus
```

## Verification Summary (`cargo lab verify`)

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

Run the [Rust test runner](docs/testing.md) from the repository root.
Put Verus on `PATH` or set `VERUS` to the verifier executable. The runner
prepares the patched C sources and builds each command's dependencies.

```text
git submodule update --init
cargo lab verify
cargo lab diff bzlib_file --sanitizers
cargo lab e2e
cargo lab permissions
cargo lab fuzz --seed 1234 --iterations 1000
```

Use `cargo lab all` to run verification, permission checks, end-to-end
tests, all nine module suites in both profiles and a fuzz campaign.
See [Testing and replay](docs/testing.md) for prerequisites, smaller runs,
failure artifacts and Huffman coverage.
