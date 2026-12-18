#!/bin/bash
# Differential test of verus/bzip2/cli/io against C bzip2 (build/src/bzip2.c).
# Run from the repository root; all build artifacts go to build/cli_io/.
set -e
cd "$(dirname "$0")/../.."
S=build/src B=build/cli_io T=tests/cli_io
VERUS=${VERUS:-/home/moe/OwnSpec/build/tmp/verus/dl/verus-x86-linux/verus}
CF="-std=c89 -D_GNU_SOURCE -D_FILE_OFFSET_BITS=64 -I$S"
LIB="$S/blocksort.c $S/huffman.c $S/crctable.c $S/randtable.c $S/compress.c $S/decompress.c $S/bzlib.c"
SAN="-g -O1 -fsanitize=address,undefined -fno-sanitize-recover=all"
export TMPDIR=$PWD/build/tmp
mkdir -p $B $TMPDIR

case "$1" in
build)
  # 1. Temporary stub crate for BZ2_bz* + rewind (opt + dbg)
  $VERUS $B/bzfile_dep.rs --crate-type=lib --crate-name=bzfile_dep \
    --import libc_io=build/tcb/libc_io.vir \
    -L dependency=build/tcb \
    --extern libc_io=build/tcb/liblibc_io.rlib \
    --export $B/bzfile_dep.vir --compile -C opt-level=2 -o $B/libbzfile_dep.rlib

  $VERUS $B/bzfile_dep.rs --crate-type=lib --crate-name=bzfile_dep \
    --import libc_io=build/tcb/libc_io.vir \
    -L dependency=build/tcb \
    --extern libc_io=build/tcb/liblibc_io.rlib \
    --export $B/bzfile_dep_dbg.vir --compile -C opt-level=1 -C overflow-checks=on \
    -C debug-assertions=on -o $B/libbzfile_dep_dbg.rlib

  # 2. Verify & export verus_cli_io (rlib + vir) with --no-cheating
  $VERUS verus/bzip2/cli/io/lib.rs --crate-type=lib --crate-name=verus_cli_io \
    --import libc_spec=build/tcb/libc_spec.vir \
    --import bzlib_sys=build/tcb/bzlib_sys.vir \
    --import libc_io=build/tcb/libc_io.vir \
    --import bzfile_dep=$B/bzfile_dep.vir \
    -L dependency=build/tcb -L dependency=$B \
    --extern libc_spec=build/tcb/liblibc_spec.rlib \
    --extern bzlib_sys=build/tcb/libbzlib_sys.rlib \
    --extern libc_io=build/tcb/liblibc_io.rlib \
    --extern bzfile_dep=$B/libbzfile_dep.rlib \
    --no-cheating --export $B/verus_cli_io.vir --compile \
    -C opt-level=2 -o $B/libverus_cli_io.rlib

  # 3. Compile staticlibs (opt + dbg) for C linking
  $VERUS verus/bzip2/cli/io/lib.rs --crate-type=staticlib --crate-name=verus_cli_io \
    --import libc_spec=build/tcb/libc_spec.vir \
    --import bzlib_sys=build/tcb/bzlib_sys.vir \
    --import libc_io=build/tcb/libc_io.vir \
    --import bzfile_dep=$B/bzfile_dep.vir \
    -L dependency=build/tcb -L dependency=$B \
    --extern libc_spec=build/tcb/liblibc_spec.rlib \
    --extern bzlib_sys=build/tcb/libbzlib_sys.rlib \
    --extern libc_io=build/tcb/liblibc_io.rlib \
    --extern bzfile_dep=$B/libbzfile_dep.rlib \
    --no-cheating --compile -C opt-level=2 -o $B/libverus_cli_io.a

  $VERUS verus/bzip2/cli/io/lib.rs --crate-type=staticlib --crate-name=verus_cli_io \
    --import libc_spec=build/tcb/libc_spec.vir \
    --import bzlib_sys=build/tcb/bzlib_sys.vir \
    --import libc_io=build/tcb/libc_io.vir \
    --import bzfile_dep=$B/bzfile_dep_dbg.vir \
    -L dependency=build/tcb -L dependency=$B \
    --extern libc_spec=build/tcb/liblibc_spec.rlib \
    --extern bzlib_sys=build/tcb/libbzlib_sys.rlib \
    --extern libc_io=build/tcb/liblibc_io.rlib \
    --extern bzfile_dep=$B/libbzfile_dep_dbg.rlib \
    --no-cheating --compile -C opt-level=1 -C overflow-checks=on \
    -C debug-assertions=on -o $B/libverus_cli_io_dbg.a

  # 4. Build reference C bzip2 binary
  gcc -O2 $CF -o $B/c_bzip2 $S/bzip2.c $LIB

  # 5. Build C differential test harnesses (gcc -O2 and clang-21 ASan+UBSan -DBZ_DEBUG)
  gcc -O2 -D_GNU_SOURCE -D_FILE_OFFSET_BITS=64 -I$S -o $B/diff_O2 $T/diff.c \
    $LIB $B/libverus_cli_io.a -lpthread -ldl -lm
  clang-21 $SAN -DBZ_DEBUG -D_GNU_SOURCE -D_FILE_OFFSET_BITS=64 -I$S -o $B/diff_san $T/diff.c \
    $LIB $B/libverus_cli_io_dbg.a -lpthread -ldl -lm
  ;;
diff)
  echo "=== gcc -O2 ==="
  $B/diff_O2 $B/c_bzip2 tests/corpus/c tests/corpus/d 2>$B/diff_O2.stderr || { cat $B/diff_O2.stderr; exit 1; }
  echo "=== clang-21 ASan+UBSan -DBZ_DEBUG ==="
  ASAN_OPTIONS=detect_leaks=1 $B/diff_san $B/c_bzip2 tests/corpus/c tests/corpus/d 2>$B/diff_san.stderr || { cat $B/diff_san.stderr; exit 1; }
  if grep -E "ERROR:|Sanitizer|runtime error" $B/diff_san.stderr; then
    echo "SANITIZER ERROR DETECTED!"
    exit 1
  fi
  echo "Sanitizer check: 0 ASan/LSan/UBSan errors."
  ;;
*)
  echo "Usage: $0 {build|diff}"
  exit 2
  ;;
esac
