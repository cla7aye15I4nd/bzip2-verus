#!/bin/bash
# Differential test of mainSort (blocksort.c) against its Verus translation
# (verus/bzip2/blocksort). Run from the repository root; everything goes to
# build/blocksort/.
#   tests/blocksort/run.sh build   patched source, the Verus staticlib (verified
#                                  with --no-cheating, then compiled), harnesses
#   tests/blocksort/run.sh diff    run gcc -O2 and clang-21 ASan+UBSan -DBZ_DEBUG
#                                  on tests/corpus/c and edge cases
set -e
cd "$(dirname "$0")/../.."
S=build/blocksort/src B=build/blocksort T=tests/blocksort
VERUS=${VERUS:-/home/moe/OwnSpec/build/tmp/verus/dl/verus-x86-linux/verus}
CF="-std=c89 -D_GNU_SOURCE -D_FILE_OFFSET_BITS=64 -I$S"
LIB="$S/compress.c $S/huffman.c $S/crctable.c $S/randtable.c $S/bzlib.c $S/decompress.c"
SAN="-g -O1 -fsanitize=address,undefined -fno-sanitize-recover=all"
VFLAGS="verus/bzip2/blocksort/lib.rs --crate-type=staticlib --crate-name=verus_blocksort --no-cheating --compile"
export TMPDIR=$PWD/build/blocksort/tmp
mkdir -p $B $TMPDIR

case "$1" in
build)
  rm -rf $S; mkdir -p $S
  git -C bzip2 archive HEAD | tar -x -C $S
  for p in patches/*.patch; do patch -s -d $S -p1 < "$p"; done
  $VERUS $VFLAGS -C opt-level=2 -o $B/libverus_blocksort.a
  $VERUS $VFLAGS -C opt-level=1 -C overflow-checks=on -C debug-assertions=on \
    -o $B/libverus_blocksort_dbg.a
  gcc -O2 $CF -o $B/diff_O2 $T/diff.c $LIB $B/libverus_blocksort.a -lpthread -ldl -lm
  clang-21 $SAN -DBZ_DEBUG $CF -o $B/diff_san $T/diff.c $LIB \
    $B/libverus_blocksort_dbg.a -lpthread -ldl -lm ;;
diff)
  c=$(ls tests/corpus/c/*)
  for h in diff_O2 diff_san; do
    echo "== $h"
    $B/$h corpus $c | tee $B/$h.corpus.txt
  done
  cmp $B/diff_O2.corpus.txt $B/diff_san.corpus.txt && echo "sanitized run same as -O2" ;;
*) sed -n 2,8p "$0"; exit 2 ;;
esac
