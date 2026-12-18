#!/bin/bash
# Differential test of BZ2_hbMakeCodeLengths and BZ2_hbAssignCodes against
# their Verus translation. Run from the repository root; everything goes to
# build/huffman/.
#   tests/huffman/run.sh build   patched source, the Verus library (verified
#                                with --no-cheating, then compiled), harnesses
#   tests/huffman/run.sh diff    the harnesses on tests/corpus/c, on
#                                generated tables, and on the fixed points
#                                of the rescaling
#   tests/huffman/run.sh cov     clang source-based coverage of the C
#                                functions over the same runs
# The C runs three ways: gcc -O2; clang-21 with ASan, UBSan and -DBZ_DEBUG,
# linked with a Verus build that has Rust's overflow checks and debug
# assertions on; clang-21 with coverage.
set -e
cd "$(dirname "$0")/../.."
S=build/huffman/src B=build/huffman T=tests/huffman
VERUS=${VERUS:-/home/moe/OwnSpec/build/tmp/verus/dl/verus-x86-linux/verus}
CF="-std=c89 -D_GNU_SOURCE -D_FILE_OFFSET_BITS=64 -I$S"
LIB="$S/blocksort.c $S/compress.c $S/crctable.c $S/randtable.c $S/bzlib.c $S/decompress.c"
SAN="-g -O1 -fsanitize=address,undefined -fno-sanitize-recover=all"
VFLAGS="verus/bzip2/huffman/lib.rs --crate-type=staticlib --crate-name=verus_huffman --no-cheating --compile"
GEN_N=${GEN_N:-200000} FIX_N=${FIX_N:-2000}
export TMPDIR=$PWD/build/huffman/tmp
mkdir -p $B $TMPDIR

case "$1" in
build)
  rm -rf $S; mkdir -p $S
  git -C bzip2 archive HEAD | tar -x -C $S
  for p in patches/*.patch; do patch -s -d $S -p1 < "$p"; done
  $VERUS $VFLAGS -C opt-level=2 -o $B/libverus_huffman.a
  $VERUS $VFLAGS -C opt-level=1 -C overflow-checks=on -C debug-assertions=on \
    -o $B/libverus_huffman_dbg.a
  gcc -O2 $CF -o $B/diff_O2 $T/diff.c $T/count.c $LIB $B/libverus_huffman.a -lpthread -ldl -lm
  clang-21 $SAN -DBZ_DEBUG $CF -o $B/diff_san $T/diff.c $T/count.c $LIB \
    $B/libverus_huffman_dbg.a -lpthread -ldl -lm
  clang-21 -O0 -fprofile-instr-generate -fcoverage-mapping $CF -o $B/diff_cov $T/diff.c \
    $T/count.c $LIB $B/libverus_huffman.a -lpthread -ldl -lm ;;
diff)
  c=$(ls tests/corpus/c/*)
  d=$(ls tests/corpus/d/*)
  for h in diff_O2 diff_san; do
    echo "== $h"
    $B/$h -v corpus $c > $B/$h.corpus.txt; tail -3 $B/$h.corpus.txt
    $B/$h -v decomp $d > $B/$h.decomp.txt; tail -3 $B/$h.decomp.txt
    $B/$h -v gen $GEN_N 1 > $B/$h.gen.txt; tail -3 $B/$h.gen.txt
    $B/$h fix $FIX_N 1 > $B/$h.fix.txt; tail -3 $B/$h.fix.txt
  done
  for m in corpus decomp gen fix; do cmp $B/diff_O2.$m.txt $B/diff_san.$m.txt; done \
    && echo "sanitized runs same as -O2" ;;
cov)
  rm -f $B/cov-*.profraw
  LLVM_PROFILE_FILE=$B/cov-corpus.profraw $B/diff_cov corpus tests/corpus/c/* | tail -3
  LLVM_PROFILE_FILE=$B/cov-decomp.profraw $B/diff_cov decomp tests/corpus/d/* | tail -3
  LLVM_PROFILE_FILE=$B/cov-gen.profraw $B/diff_cov gen $GEN_N 1 | tail -3
  LLVM_PROFILE_FILE=$B/cov-fix.profraw $B/diff_cov fix $FIX_N 1 | tail -3
  llvm-profdata-21 merge -o $B/cov.profdata $B/cov-*.profraw
  llvm-cov-21 report $B/diff_cov -instr-profile=$B/cov.profdata --show-branch-summary \
    --show-functions $S/huffman.c | grep -E "Name|C_hb|----" || true
  llvm-cov-21 show $B/diff_cov -instr-profile=$B/cov.profdata --show-branches=count \
    --show-expansions --name-regex='C_hb(MakeCodeLengths|AssignCodes|CreateDecodeTables)' > $B/cov.txt
  echo "branches never taken:"
  grep -B4 -E "(True|False): 0[],]" $B/cov.txt | grep -E "^ *[0-9]+\||Branch" || true
  echo "per-line counts and branches: $B/cov.txt" ;;
*) sed -n 2,13p "$0"; exit 2 ;;
esac
