#!/bin/bash
# The differential test of the Verus BZ2_decompress against the C, on
# tests/corpus/d. Run from the repository root; everything goes to build/.
#   tests/decompress/run.sh build   the patched source, the Verus staticlib, the four binaries
#   tests/decompress/run.sh diff    run them on the corpus and compare
set -e
cd "$(dirname "$0")/../.."
S=build/src B=build/dec T=tests/decompress C=tests/corpus/d
V=${VERUS:-/home/moe/OwnSpec/build/tmp/verus/dl/verus-x86-linux/verus}
CF="-std=c99 -D_GNU_SOURCE -D_FILE_OFFSET_BITS=64 -I$S"
LIB="$S/blocksort.c $S/huffman.c $S/crctable.c $S/randtable.c $S/bzlib.c $S/compress.c"
SAN="-g -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -DBZ_DEBUG"
RL="-lpthread -ldl -lm"
mkdir -p $B/out
case "$1" in
build)
  rm -rf $S; mkdir -p $S
  git -C bzip2 archive HEAD | tar -x -C $S
  for p in patches/*.patch; do patch -s -d $S -p1 < "$p"; done
  $V verus/bzip2/decompress/lib.rs --crate-type=staticlib --crate-name=bzdec \
    --import libc_spec=build/tcb/libc_spec.vir -L dependency=build/tcb \
    --import bzlib_sys=build/tcb/bzlib_sys.vir \
    --extern libc_spec=build/tcb/liblibc_spec.rlib \
    --extern bzlib_sys=build/tcb/libbzlib_sys.rlib --no-cheating --compile \
    -C opt-level=2 -o $B/out/libbzdec.a
  gcc -O2 $CF -o $B/out/d_c_O2 $T/difftest.c $LIB $S/decompress.c
  gcc -O2 $CF -o $B/out/d_v_O2 $T/difftest.c $LIB $B/out/libbzdec.a $RL
  clang-21 $SAN $CF -o $B/out/d_c_san $T/difftest.c $LIB $S/decompress.c
  clang-21 $SAN $CF -o $B/out/d_v_san $T/difftest.c $LIB $B/out/libbzdec.a $RL ;;
diff)
  d=$(ls $C/*)
  for k in c_O2 v_O2 c_san v_san; do $B/out/d_$k $d > $B/out/d_$k.txt; done
  echo "inputs: $(echo $d | wc -w); variants: $(grep -c '^CASE' $B/out/d_c_O2.txt);" \
    "BZ2_decompress calls (direct): $(grep -c '^C ' $B/out/d_c_O2.txt)"
  for k in v_O2 c_san v_san; do
    if cmp -s $B/out/d_c_O2.txt $B/out/d_$k.txt; then echo "$k: same as c_O2"; else echo "$k: DIFFERS"; fi
  done ;;
*) sed -n 2,6p "$0"; exit 2 ;;
esac
