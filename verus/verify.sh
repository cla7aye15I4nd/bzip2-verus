#!/bin/bash
# Verify and compile every crate in bzip2-verus in dependency order, producing
# the standalone 100%-Verus CLI binary `build/e2e/bzip2_verus`.
#
# Layout:
#   verus/common/       Shared verified primitives (Arr, EState, CRC-32 table)
#   verus/ffi/          Trusted bzlib.h types and allocator callback specifications
#   verus/libc/         C standard library & POSIX specifications (spec, io)
#   verus/bzip2/        Verified bzip2 crates mirroring bzip2/ C sources (--no-cheating)
set -euo pipefail
cd "$(dirname "$0")/.."

V=${VERUS:-/home/moe/OwnSpec/build/tmp/verus/dl/verus-x86-linux/verus}
B=build
mkdir -p $B/{common,tcb,huffman,blocksort,compress,dec,bzlib_comp,bzlib_decomp,bzlib_file,cli_util,cli_io,e2e}

run_step() {
  local label="$1"; shift
  printf "%-24s " "[$label]"
  local out
  if ! out=$("$@" 2>&1); then
    printf '%s\n' "$out" >&2
    return 1
  fi
  local summary
  summary=$(echo "$out" | grep 'verification results::' | tail -n 1 || true)
  echo "${summary:-ok}"
}

# 1. Shared verified infrastructure (--no-cheating)
run_step "common" \
  $V verus/common/lib.rs --crate-type=lib --crate-name=verus_common \
    --no-cheating --triggers-mode silent \
    --export=$B/common/verus_common.vir --compile -C opt-level=2 \
    -o $B/common/libverus_common.rlib

# 2. C standard library & POSIX specifications (same top-level tier as bzip2)
run_step "libc/spec" \
  $V verus/libc/spec/lib.rs --crate-type=lib --crate-name=libc_spec \
    --triggers-mode silent \
    --export=$B/tcb/libc_spec.vir --compile -C opt-level=2 \
    -o $B/tcb/liblibc_spec.rlib

run_step "libc/io" \
  $V verus/libc/io/lib.rs --crate-type=lib --crate-name=libc_io \
    --triggers-mode silent \
    -L dependency=$B/common \
    --import verus_common=$B/common/verus_common.vir \
    --extern verus_common=$B/common/libverus_common.rlib \
    --export=$B/tcb/libc_io.vir --compile -C opt-level=2 \
    -o $B/tcb/liblibc_io.rlib

run_step "ffi/bzlib" \
  $V verus/ffi/bzlib.rs --crate-type=lib --crate-name=bzlib_sys \
    --triggers-mode silent -L dependency=$B/tcb \
    --import libc_spec=$B/tcb/libc_spec.vir \
    --extern libc_spec=$B/tcb/liblibc_spec.rlib \
    --export=$B/tcb/bzlib_sys.vir --compile -C opt-level=2 \
    -o $B/tcb/libbzlib_sys.rlib

# 3. Core libbz2 crates (all --no-cheating)
run_step "bzip2/huffman" \
  $V verus/bzip2/huffman/lib.rs --crate-type=lib --crate-name=verus_huffman \
    --no-cheating --triggers-mode silent \
    -L dependency=$B/common \
    --import verus_common=$B/common/verus_common.vir \
    --extern verus_common=$B/common/libverus_common.rlib \
    --export=$B/huffman/verus_huffman.vir --compile -C opt-level=2 \
    -o $B/huffman/libverus_huffman.rlib

run_step "bzip2/blocksort" \
  $V verus/bzip2/blocksort/lib.rs --crate-type=lib --crate-name=verus_blocksort \
    --no-cheating --triggers-mode silent \
    -L dependency=$B/common \
    --import verus_common=$B/common/verus_common.vir \
    --extern verus_common=$B/common/libverus_common.rlib \
    --export=$B/blocksort/verus_blocksort.vir --compile -C opt-level=2 \
    -o $B/blocksort/libverus_blocksort.rlib

run_step "bzip2/compress" \
  $V verus/bzip2/compress/lib.rs --crate-type=lib --crate-name=verus_compress \
    --no-cheating --triggers-mode silent \
    -L dependency=$B/common -L dependency=$B/huffman -L dependency=$B/blocksort \
    --import verus_common=$B/common/verus_common.vir \
    --import verus_huffman=$B/huffman/verus_huffman.vir \
    --import verus_blocksort=$B/blocksort/verus_blocksort.vir \
    --extern verus_common=$B/common/libverus_common.rlib \
    --extern verus_huffman=$B/huffman/libverus_huffman.rlib \
    --extern verus_blocksort=$B/blocksort/libverus_blocksort.rlib \
    --export=$B/compress/verus_compress.vir --compile -C opt-level=2 \
    -o $B/compress/libverus_compress.rlib

run_step "bzip2/decompress" \
  $V verus/bzip2/decompress/lib.rs --crate-type=lib --crate-name=verus_decompress \
    --no-cheating --triggers-mode silent \
    -L dependency=$B/common -L dependency=$B/tcb \
    --import verus_common=$B/common/verus_common.vir \
    --import libc_spec=$B/tcb/libc_spec.vir \
    --import bzlib_sys=$B/tcb/bzlib_sys.vir \
    --extern verus_common=$B/common/libverus_common.rlib \
    --extern libc_spec=$B/tcb/liblibc_spec.rlib \
    --extern bzlib_sys=$B/tcb/libbzlib_sys.rlib \
    --export=$B/dec/verus_decompress.vir --compile -C opt-level=2 \
    -o $B/dec/libverus_decompress.rlib

run_step "bzip2/bzlib/comp" \
  $V verus/bzip2/bzlib/comp/lib.rs --crate-type=lib --crate-name=verus_bzlib_comp \
    --no-cheating --triggers-mode silent \
    -L dependency=$B/common -L dependency=$B/tcb -L dependency=$B/huffman \
    -L dependency=$B/blocksort -L dependency=$B/compress \
    --import verus_common=$B/common/verus_common.vir \
    --import libc_spec=$B/tcb/libc_spec.vir \
    --import bzlib_sys=$B/tcb/bzlib_sys.vir \
    --import verus_compress=$B/compress/verus_compress.vir \
    --extern verus_common=$B/common/libverus_common.rlib \
    --extern libc_spec=$B/tcb/liblibc_spec.rlib \
    --extern bzlib_sys=$B/tcb/libbzlib_sys.rlib \
    --extern verus_compress=$B/compress/libverus_compress.rlib \
    --export=$B/bzlib_comp/verus_bzlib_comp.vir --compile -C opt-level=2 \
    -o $B/bzlib_comp/libverus_bzlib_comp.rlib

run_step "bzip2/bzlib/decomp" \
  $V verus/bzip2/bzlib/decomp/lib.rs --crate-type=lib --crate-name=verus_bzlib_decomp \
    --no-cheating --triggers-mode silent \
    -L dependency=$B/common -L dependency=$B/tcb -L dependency=$B/dec \
    --import verus_common=$B/common/verus_common.vir \
    --import libc_spec=$B/tcb/libc_spec.vir \
    --import bzlib_sys=$B/tcb/bzlib_sys.vir \
    --import verus_decompress=$B/dec/verus_decompress.vir \
    --extern verus_common=$B/common/libverus_common.rlib \
    --extern libc_spec=$B/tcb/liblibc_spec.rlib \
    --extern bzlib_sys=$B/tcb/libbzlib_sys.rlib \
    --extern verus_decompress=$B/dec/libverus_decompress.rlib \
    --export=$B/bzlib_decomp/verus_bzlib_decomp.vir --compile -C opt-level=2 \
    -o $B/bzlib_decomp/libverus_bzlib_decomp.rlib

run_step "bzip2/bzlib/file" \
  $V verus/bzip2/bzlib/file/lib.rs --crate-type=lib --crate-name=verus_bzlib_file \
    --no-cheating --triggers-mode silent \
    -L dependency=$B/common -L dependency=$B/tcb -L dependency=$B/huffman \
    -L dependency=$B/blocksort -L dependency=$B/compress -L dependency=$B/dec \
    -L dependency=$B/bzlib_comp -L dependency=$B/bzlib_decomp \
    --import verus_common=$B/common/verus_common.vir \
    --import libc_spec=$B/tcb/libc_spec.vir \
    --import bzlib_sys=$B/tcb/bzlib_sys.vir \
    --import libc_io=$B/tcb/libc_io.vir \
    --import verus_compress=$B/compress/verus_compress.vir \
    --import verus_decompress=$B/dec/verus_decompress.vir \
    --import verus_bzlib_comp=$B/bzlib_comp/verus_bzlib_comp.vir \
    --import verus_bzlib_decomp=$B/bzlib_decomp/verus_bzlib_decomp.vir \
    --extern verus_common=$B/common/libverus_common.rlib \
    --extern libc_spec=$B/tcb/liblibc_spec.rlib \
    --extern bzlib_sys=$B/tcb/libbzlib_sys.rlib \
    --extern libc_io=$B/tcb/liblibc_io.rlib \
    --extern verus_decompress=$B/dec/libverus_decompress.rlib \
    --extern verus_bzlib_comp=$B/bzlib_comp/libverus_bzlib_comp.rlib \
    --extern verus_bzlib_decomp=$B/bzlib_decomp/libverus_bzlib_decomp.rlib \
    --export=$B/bzlib_file/verus_bzlib_file.vir --compile -C opt-level=2 \
    -o $B/bzlib_file/libverus_bzlib_file.rlib

# 4. CLI crates (all --no-cheating)
run_step "bzip2/cli/util" \
  $V verus/bzip2/cli/util/lib.rs --crate-type=lib --crate-name=verus_cli_util \
    --no-cheating --triggers-mode silent \
    -L dependency=$B/common -L dependency=$B/tcb \
    --import verus_common=$B/common/verus_common.vir \
    --import libc_spec=$B/tcb/libc_spec.vir \
    --import libc_io=$B/tcb/libc_io.vir \
    --extern verus_common=$B/common/libverus_common.rlib \
    --extern libc_spec=$B/tcb/liblibc_spec.rlib \
    --extern libc_io=$B/tcb/liblibc_io.rlib \
    --export=$B/cli_util/verus_cli_util.vir --compile -C opt-level=2 \
    -o $B/cli_util/libverus_cli_util.rlib

run_step "bzip2/cli/io" \
  $V verus/bzip2/cli/io/lib.rs --crate-type=lib --crate-name=verus_cli_io \
    --no-cheating --triggers-mode silent \
    -L dependency=$B/common -L dependency=$B/tcb -L dependency=$B/huffman \
    -L dependency=$B/blocksort -L dependency=$B/compress -L dependency=$B/dec \
    -L dependency=$B/bzlib_comp -L dependency=$B/bzlib_decomp -L dependency=$B/bzlib_file \
    --import verus_common=$B/common/verus_common.vir \
    --import libc_spec=$B/tcb/libc_spec.vir \
    --import bzlib_sys=$B/tcb/bzlib_sys.vir \
    --import libc_io=$B/tcb/libc_io.vir \
    --import verus_compress=$B/compress/verus_compress.vir \
    --import verus_decompress=$B/dec/verus_decompress.vir \
    --import verus_bzlib_comp=$B/bzlib_comp/verus_bzlib_comp.vir \
    --import verus_bzlib_decomp=$B/bzlib_decomp/verus_bzlib_decomp.vir \
    --import verus_bzlib_file=$B/bzlib_file/verus_bzlib_file.vir \
    --extern verus_common=$B/common/libverus_common.rlib \
    --extern libc_spec=$B/tcb/liblibc_spec.rlib \
    --extern bzlib_sys=$B/tcb/libbzlib_sys.rlib \
    --extern libc_io=$B/tcb/liblibc_io.rlib \
    --extern verus_bzlib_file=$B/bzlib_file/libverus_bzlib_file.rlib \
    --export=$B/cli_io/verus_cli_io.vir --compile -C opt-level=2 \
    -o $B/cli_io/libverus_cli_io.rlib

run_step "bzip2/cli/bin" \
  $V verus/bzip2/cli/bin/main.rs --crate-type=bin --crate-name=bzip2_verus \
    --no-cheating --triggers-mode silent \
    -L dependency=$B/common -L dependency=$B/tcb -L dependency=$B/huffman \
    -L dependency=$B/blocksort -L dependency=$B/compress -L dependency=$B/dec \
    -L dependency=$B/bzlib_comp -L dependency=$B/bzlib_decomp -L dependency=$B/bzlib_file \
    -L dependency=$B/cli_util -L dependency=$B/cli_io \
    --import verus_common=$B/common/verus_common.vir \
    --import libc_spec=$B/tcb/libc_spec.vir \
    --import libc_io=$B/tcb/libc_io.vir \
    --import verus_cli_util=$B/cli_util/verus_cli_util.vir \
    --import verus_cli_io=$B/cli_io/verus_cli_io.vir \
    --extern verus_common=$B/common/libverus_common.rlib \
    --extern libc_spec=$B/tcb/liblibc_spec.rlib \
    --extern libc_io=$B/tcb/liblibc_io.rlib \
    --extern verus_cli_util=$B/cli_util/libverus_cli_util.rlib \
    --extern verus_cli_io=$B/cli_io/libverus_cli_io.rlib \
    --compile -C opt-level=2 -o $B/e2e/bzip2_verus

run_step "bzip2/bzip2recover" \
  $V verus/bzip2/bzip2recover/main.rs --crate-type=bin --crate-name=bzip2recover_verus \
    --no-cheating --triggers-mode silent \
    -L dependency=$B/common -L dependency=$B/tcb \
    --import verus_common=$B/common/verus_common.vir \
    --import libc_spec=$B/tcb/libc_spec.vir \
    --import libc_io=$B/tcb/libc_io.vir \
    --extern verus_common=$B/common/libverus_common.rlib \
    --extern libc_spec=$B/tcb/liblibc_spec.rlib \
    --extern libc_io=$B/tcb/liblibc_io.rlib \
    --compile -C opt-level=2 -o $B/e2e/bzip2recover_verus

echo "Verified common and bzip2 crates (--no-cheating) and built -> $B/e2e/{bzip2_verus,bzip2recover_verus}"
