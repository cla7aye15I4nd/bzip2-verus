#!/bin/bash
# Differential test of bzip2.c pure utility, arithmetic, filename, suffix,
# linked-list, and CLI flag-parsing functions against verus/bzip2/cli/util/.
# Run from the repository root; all build artifacts go to build/cli_util/.
set -e
cd "$(dirname "$0")/../.."
S=build/src B=build/cli_util T=tests/cli_util
VERUS=${VERUS:-/home/moe/OwnSpec/build/tmp/verus/dl/verus-x86-linux/verus}
CF="-std=c99 -D_GNU_SOURCE -D_FILE_OFFSET_BITS=64 -I$S"
LIB="$S/blocksort.c $S/huffman.c $S/crctable.c $S/randtable.c $S/compress.c $S/decompress.c $S/bzlib.c"
SAN="-g -O1 -fsanitize=address,undefined -fno-sanitize-recover=all"
export TMPDIR=$PWD/build/tmp
mkdir -p $B $TMPDIR

case "$1" in
build)
  # 1. Verify & export verus_cli_util (rlib + vir) with --no-cheating
  $VERUS verus/bzip2/cli/util/lib.rs --crate-type=lib --crate-name=verus_cli_util \
    --import libc_spec=build/tcb/libc_spec.vir \
    --import libc_io=build/tcb/libc_io.vir \
    -L dependency=build/tcb \
    --extern libc_spec=build/tcb/liblibc_spec.rlib \
    --extern libc_io=build/tcb/liblibc_io.rlib \
    --no-cheating --export $B/verus_cli_util.vir --compile \
    -C opt-level=2 -o $B/libverus_cli_util.rlib

  # 2. Compile staticlibs (opt + dbg) for C linking
  $VERUS verus/bzip2/cli/util/lib.rs --crate-type=staticlib --crate-name=verus_cli_util \
    --import libc_spec=build/tcb/libc_spec.vir \
    --import libc_io=build/tcb/libc_io.vir \
    -L dependency=build/tcb \
    --extern libc_spec=build/tcb/liblibc_spec.rlib \
    --extern libc_io=build/tcb/liblibc_io.rlib \
    --no-cheating --compile -C opt-level=2 -o $B/libverus_cli_util.a

  $VERUS verus/bzip2/cli/util/lib.rs --crate-type=staticlib --crate-name=verus_cli_util \
    --import libc_spec=build/tcb/libc_spec.vir \
    --import libc_io=build/tcb/libc_io.vir \
    -L dependency=build/tcb \
    --extern libc_spec=build/tcb/liblibc_spec.rlib \
    --extern libc_io=build/tcb/liblibc_io.rlib \
    --no-cheating --compile -C opt-level=1 -C overflow-checks=on \
    -C debug-assertions=on -o $B/libverus_cli_util_dbg.a

  # 3. Build C differential test harnesses (gcc -O2 and clang-21 ASan+UBSan)
  gcc -O2 $CF -o $B/diff_O2 $T/diff.c $LIB $B/libverus_cli_util.a -lpthread -ldl -lm
  clang-21 $SAN $CF -o $B/diff_san $T/diff.c $LIB $B/libverus_cli_util_dbg.a \
    -lpthread -ldl -lm
  ;;
diff)
  echo "=== gcc -O2 ==="
  $B/diff_O2
  echo "=== clang-21 ASan+UBSan ==="
  $B/diff_san
  ;;
*)
  echo "Usage: $0 {build|diff}"
  exit 2
  ;;
esac
