#!/bin/bash
# Differential test of generateMTFValues, sendMTFValues, and BZ2_compressBlock
# against their Verus translations.
# Run from the repository root; everything goes to build/.
#   tests/compress/run.sh build   patched source, the Verus library (verified
#                                 with --no-cheating, then compiled), harnesses
#   tests/compress/run.sh diff    the harnesses on tests/corpus/c
# The C runs twice: gcc -O2, and clang-21 with ASan, UBSan and -DBZ_DEBUG
# (which turns the AssertD checks on), linked with a Verus build that has
# Rust's overflow checks and debug assertions on.
set -e
cd "$(dirname "$0")/../.."
S=build/src B=build/compress T=tests/compress
VERUS=${VERUS:-/home/moe/OwnSpec/build/tmp/verus/dl/verus-x86-linux/verus}
CF="-std=c89 -D_GNU_SOURCE -D_FILE_OFFSET_BITS=64 -I$S"
LIB="$S/blocksort.c $S/huffman.c $S/crctable.c $S/randtable.c $S/bzlib.c $S/decompress.c"
SAN="-g -O1 -fsanitize=address,undefined -fno-sanitize-recover=all"
VFLAGS="verus/bzip2/compress/lib.rs --crate-type=staticlib --crate-name=verus_compress --import compress_deps=$B/compress_deps.vir --no-cheating --compile"
export TMPDIR=$PWD/build/tmp
mkdir -p $B $TMPDIR

case "$1" in
build)
  rm -rf $S; mkdir -p $S
  git -C bzip2 archive HEAD | tar -x -C $S
  for p in patches/*.patch; do patch -s -d $S -p1 < "$p"; done
  $VERUS $B/compress_deps.rs --crate-type=lib --crate-name=compress_deps \
    --export $B/compress_deps.vir --compile -C opt-level=2 -o $B/libcompress_deps.rlib
  $VERUS $B/compress_deps.rs --crate-type=lib --crate-name=compress_deps \
    --export $B/compress_deps_dbg.vir --compile -C opt-level=1 -C overflow-checks=on \
    -C debug-assertions=on -o $B/libcompress_deps_dbg.rlib
  $VERUS $VFLAGS --extern compress_deps=$B/libcompress_deps.rlib \
    -C opt-level=2 -o $B/libverus_compress.a
  $VERUS verus/bzip2/compress/lib.rs --crate-type=staticlib --crate-name=verus_compress \
    --import compress_deps=$B/compress_deps_dbg.vir \
    --extern compress_deps=$B/libcompress_deps_dbg.rlib --no-cheating --compile \
    -C opt-level=1 -C overflow-checks=on -C debug-assertions=on \
    -o $B/libverus_compress_dbg.a
  gcc -O2 $CF -o $B/diff_O2 $T/diff.c $LIB $B/libverus_compress.a -lpthread -ldl -lm
  clang-21 $SAN -DBZ_DEBUG $CF -o $B/diff_san $T/diff.c $LIB $B/libverus_compress_dbg.a \
    -lpthread -ldl -lm ;;
diff)
  c=$(ls tests/corpus/c/*)
  $B/diff_O2 -v $c > $B/diff_O2.txt
  tail -1 $B/diff_O2.txt
  $B/diff_san -v $c > $B/diff_san.txt
  tail -1 $B/diff_san.txt
  cmp $B/diff_O2.txt $B/diff_san.txt && echo "sanitized C same as -O2" ;;
*) sed -n 2,9p "$0"; exit 2 ;;
esac
