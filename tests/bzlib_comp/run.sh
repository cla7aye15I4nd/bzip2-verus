#!/bin/bash
# Differential test of BZ2_bzCompressInit / BZ2_bzCompress / BZ2_bzCompressEnd
# against their Verus translations in verus/bzip2/bzlib/comp/.
# Run from the repository root; all build artifacts go to build/bzlib_comp/.
set -e
cd "$(dirname "$0")/../.."
S=build/src B=build/bzlib_comp T=tests/bzlib_comp
VERUS=${VERUS:-/home/moe/OwnSpec/build/tmp/verus/dl/verus-x86-linux/verus}
CF="-std=c89 -D_GNU_SOURCE -D_FILE_OFFSET_BITS=64 -I$S"
LIB="$S/blocksort.c $S/huffman.c $S/crctable.c $S/randtable.c $S/compress.c $S/decompress.c $S/bzlib.c"
SAN="-g -O1 -fsanitize=address,undefined -fno-sanitize-recover=all"
export TMPDIR=$PWD/build/tmp
mkdir -p $B $TMPDIR

case "$1" in
build)
  # 1. Temporary stub crate for BZ2_compressBlock (opt + dbg)
  $VERUS $B/comp_cb_dep.rs --crate-type=lib --crate-name=comp_cb_dep \
    --export $B/comp_cb_dep.vir --compile -C opt-level=2 -o $B/libcomp_cb_dep.rlib
  $VERUS $B/comp_cb_dep.rs --crate-type=lib --crate-name=comp_cb_dep \
    --export $B/comp_cb_dep_dbg.vir --compile -C opt-level=1 -C overflow-checks=on \
    -C debug-assertions=on -o $B/libcomp_cb_dep_dbg.rlib

  # 2. Verify & export verus_bzlib_comp (rlib + vir) with --no-cheating
  $VERUS verus/bzip2/bzlib/comp/lib.rs --crate-type=lib --crate-name=verus_bzlib_comp \
    --import libc_spec=build/tcb/libc_spec.vir \
    --import bzlib_sys=build/tcb/bzlib_sys.vir \
    --import comp_cb_dep=$B/comp_cb_dep.vir \
    -L dependency=build/tcb -L dependency=$B \
    --extern libc_spec=build/tcb/liblibc_spec.rlib \
    --extern bzlib_sys=build/tcb/libbzlib_sys.rlib \
    --extern comp_cb_dep=$B/libcomp_cb_dep.rlib \
    --no-cheating --export $B/verus_bzlib_comp.vir --compile \
    -C opt-level=2 -o $B/libverus_bzlib_comp.rlib

  # 3. Compile staticlibs (opt + dbg) for C linking
  $VERUS verus/bzip2/bzlib/comp/lib.rs --crate-type=staticlib --crate-name=verus_bzlib_comp \
    --import libc_spec=build/tcb/libc_spec.vir \
    --import bzlib_sys=build/tcb/bzlib_sys.vir \
    --import comp_cb_dep=$B/comp_cb_dep.vir \
    -L dependency=build/tcb -L dependency=$B \
    --extern libc_spec=build/tcb/liblibc_spec.rlib \
    --extern bzlib_sys=build/tcb/libbzlib_sys.rlib \
    --extern comp_cb_dep=$B/libcomp_cb_dep.rlib \
    --no-cheating --compile -C opt-level=2 -o $B/libverus_bzlib_comp.a

  $VERUS verus/bzip2/bzlib/comp/lib.rs --crate-type=staticlib --crate-name=verus_bzlib_comp \
    --import libc_spec=build/tcb/libc_spec.vir \
    --import bzlib_sys=build/tcb/bzlib_sys.vir \
    --import comp_cb_dep=$B/comp_cb_dep_dbg.vir \
    -L dependency=build/tcb -L dependency=$B \
    --extern libc_spec=build/tcb/liblibc_spec.rlib \
    --extern bzlib_sys=build/tcb/libbzlib_sys.rlib \
    --extern comp_cb_dep=$B/libcomp_cb_dep_dbg.rlib \
    --no-cheating --compile -C opt-level=1 -C overflow-checks=on \
    -C debug-assertions=on -o $B/libverus_bzlib_comp_dbg.a

  # 4. Build C differential test harnesses (gcc -O2 and clang-21 ASan+UBSan -DBZ_DEBUG)
  gcc -O2 $CF -o $B/diff_O2 $T/diff.c $LIB $B/libverus_bzlib_comp.a -lpthread -ldl -lm
  clang-21 $SAN -DBZ_DEBUG $CF -o $B/diff_san $T/diff.c $LIB $B/libverus_bzlib_comp_dbg.a \
    -lpthread -ldl -lm
  ;;
diff)
  c=$(ls tests/corpus/c/*)
  echo "=== gcc -O2 ==="
  $B/diff_O2 $c
  echo "=== clang-21 ASan+UBSan -DBZ_DEBUG ==="
  $B/diff_san $c
  ;;
*)
  echo "Usage: $0 {build|diff}"
  exit 2
  ;;
esac
