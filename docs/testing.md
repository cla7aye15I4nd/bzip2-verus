# Differential tests and fuzzing

Run `cargo lab` at the repository root. [The Cargo alias](../.cargo/config.toml)
runs the [Rust binary](../tools/lab/main.rs). It invokes tools directly
and handles dependencies, fixtures, comparison and failure reporting.
The C probes in `tests/` access C internals and call the Verus C ABI.
Neither production binary links those probes or the C reference.

## Setup

Use Linux x86-64, Rust 1.89 or newer with Cargo, and Verus on `PATH` or
set `VERUS` to the verifier executable. The tested Verus release was
`0.2026.12.13.c2ee748`. For C comparisons install Git, tar, patch and GCC,
then run `git submodule update --init`. Each command prepares the
[pinned and patched source](../patches/README.md) automatically.

- `permissions` uses GCC's `liblsan.so` and Linux `LD_PRELOAD`.
- `diff --sanitizers`, `e2e` and `all` use Clang with ASan and UBSan.
  Set `CLANG` to override `clang-21`.
- `coverage` needs Clang and matching LLVM tools. Set `LLVM_PROFDATA`
  and `LLVM_COV` to override `llvm-profdata-21` and `llvm-cov-21`.

## Choose a check

| Command | What it checks |
|---|---|
| `cargo lab verify` | Rebuild every Verus crate and both executables from scratch. See [verification scope](verification.md). |
| `cargo lab diff cli_io --sanitizers` | Run one module with GCC and optimized Rust, then Clang ASan/UBSan and Rust overflow checks and debug assertions. |
| `cargo lab diff` | Run the nine optimized module suites. Add `--sanitizers` for both profiles. |
| `cargo lab e2e` | Check official samples, corpus, CLI flags, file operations and single- and multi-block recovery against C. |
| `cargo lab permissions` | Check positive and negative verification clients, 1,000 concatenated streams in three modes and two injected `fdopen` failures. |
| `cargo lab fuzz` | Run 1,000 seeded mutations across six targets. |
| `cargo lab coverage` | Collect LLVM branch counts for the C Huffman functions in `build/lab/coverage.txt`. |
| `cargo lab all` | Run verification, permission checks, end-to-end tests, both module profiles and fuzzing. Coverage runs separately. |
| `cargo test --locked` | Test the Rust runner itself without building bzip2. |

The module names are `huffman`, `blocksort`, `compress`, `decompress`,
`bzlib_comp`, `bzlib_decomp`, `bzlib_file`, `cli_util` and `cli_io`.
The Huffman suite uses 200,000 generated tables, exhaustive small fixed
points and 2,000 random trials per larger alphabet. For a shorter run use
`cargo lab all --generated 2000 --fixed 50 --iterations 100`.
The exhaustive small tables still run.

The [build graph](../tools/lab/build.rs) tracks Verus versions, arguments,
Rust source files and dependency fingerprints. Test commands build missing
or changed dependencies. `verify` and the release verification in `all`
always run afresh. Binaries live in `build/lab/release/`. The checked
libraries live in `build/lab/checked/`. Module traces use
`build/lab/<module>-<profile>-<implementation>-<stage>.txt` and can be
large. Budget about 3 GiB for both profiles and full traces. Source
comments referring to earlier `build/src` or per-module patched trees
now refer to `build/lab/src`. One command at a time may use a checkout's `build/lab/` directory.

## Fuzz and replay

```text
cargo lab fuzz --seed 1234 --iterations 1000
cargo lab fuzz decoder --seed 7 --iterations 100 --max-len 8192 --timeout-ms 10000
cargo lab replay decompress bzip2/sample1.bz2
```

The [mutator](../tools/lab/fuzz.rs) picks sorted corpus entries, flips
bits, changes lengths and runs of bytes, and splices streams. A seed,
target selection, length limit, corpus and locked runner version determine
the sequence. The generator does not use coverage feedback. By default it
cycles through all targets and limits each input to 65,536 bytes.

| Target | Input and comparison |
|---|---|
| `compress` | Raw bytes, exact compressed output and a Verus round trip. |
| `decompress`, `small`, `test` | Stream bytes, exit code and stdout for `-dc`, `-dsc` or `-t`. |
| `recover` | Stream bytes, exit code and all recovered filenames and contents. |
| `decoder` | Five harness bytes followed by a stream. Compare internal call traces and array hashes for 12 chunking, memory and allocation variants. |

The [decoder probe](../tests/decompress/difftest.c) reads a mode byte and
a four-byte seed from `tests/corpus/d`. The CLI and file API suites check
both the original files and their payloads where a complete header exists.
For CLI fuzzing, the runner strips the prefix and adds upstream samples.
Replay always uses the supplied file verbatim.

The [comparator](../tools/lab/diff.rs) runs each side in its own working
directory. The default timeout for fuzzing and replay is 5 seconds per
process, including the round trip. The input limit does not cap disk usage
for decompressed output. Signals, timeouts and mismatches fail
the command. Malformed streams may legitimately produce matching nonzero
exit codes. Diagnostics on stderr can include different program names
and are kept for inspection on failure.

On a fuzz, replay or CLI corpus failure, copy the printed `cargo lab replay`
command. The directory under `build/lab/failures/` contains the exact
`input`, `failure.txt`, and the status, output and working files of the
processes that ran. Successful cases are removed. Save failing inputs
before deleting `build/lab/`.

## Extending the runner

For a new module, add its crate and direct imports to
[`build.rs`](../tools/lab/build.rs), then register the probe in
[`modules.rs`](../tools/lab/modules.rs). Keep compiler and symbol
selection in [`native.rs`](../tools/lab/native.rs). The build-plan
unit test checks the dependencies of every registered module.

For a new fuzz target, define its flags and comparison in
[`diff.rs`](../tools/lab/diff.rs), select its build dependencies in
`prepare_fuzz` and its seed format in [`fuzz.rs`](../tools/lab/fuzz.rs).
The same target enum drives argument parsing, target rotation and replay.
