#!/bin/bash
# Differential test of Verus bzlib_decomp against C bzlib.c on tests/corpus/d/*.
# Builds and runs under both gcc -O2 and clang-21 ASan+UBSan -DBZ_DEBUG.
set -e
cd "$(dirname "$0")/../.."
S=build/src
B=build/bzlib_decomp
T=tests/bzlib_decomp
C=tests/corpus/d
V=${VERUS:-/home/moe/OwnSpec/build/tmp/verus/dl/verus-x86-linux/verus}

mkdir -p "$B"

# 1. Verify + export .vir and .rlib with --no-cheating
$V verus/bzip2/bzlib/decomp/lib.rs --crate-type=lib --crate-name=verus_bzlib_decomp \
  --import libc_spec=build/tcb/libc_spec.vir \
  --import bzlib_sys=build/tcb/bzlib_sys.vir \
  --import verus_decompress=build/dec/verus_decompress.vir \
  -L dependency=build/tcb -L dependency=build/dec \
  --extern libc_spec=build/tcb/liblibc_spec.rlib \
  --extern bzlib_sys=build/tcb/libbzlib_sys.rlib \
  --extern verus_decompress=build/dec/libverus_decompress.rlib \
  --no-cheating \
  --export "$B/verus_bzlib_decomp.vir" \
  --compile -o "$B/libverus_bzlib_decomp.rlib"

# 2. Build staticlib for C linking
$V verus/bzip2/bzlib/decomp/lib.rs --crate-type=staticlib --crate-name=verus_bzlib_decomp \
  --import libc_spec=build/tcb/libc_spec.vir \
  --import bzlib_sys=build/tcb/bzlib_sys.vir \
  --import verus_decompress=build/dec/verus_decompress.vir \
  -L dependency=build/tcb -L dependency=build/dec \
  --extern libc_spec=build/tcb/liblibc_spec.rlib \
  --extern bzlib_sys=build/tcb/libbzlib_sys.rlib \
  --extern verus_decompress=build/dec/libverus_decompress.rlib \
  --no-cheating --no-verify \
  --compile -C opt-level=2 -o "$B/libverus_bzlib_decomp.a"

# 3. Compile differential test binaries (rename C BZ2_decompress -> c_BZ2_decompress
#    so both C and Verus implementations run side-by-side without symbol collision).
CF="-std=c99 -D_GNU_SOURCE -D_FILE_OFFSET_BITS=64 -I$S -DBZ2_decompress=c_BZ2_decompress"
LIB="$S/blocksort.c $S/huffman.c $S/crctable.c $S/randtable.c $S/bzlib.c $S/compress.c $S/decompress.c"
SAN="-g -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -DBZ_DEBUG"
RL="-lpthread -ldl -lm"

gcc -O2 $CF -o "$B/difftest_O2" "$T/difftest.c" $LIB "$B/libverus_bzlib_decomp.a" $RL
clang-21 $SAN $CF -o "$B/difftest_san" "$T/difftest.c" $LIB "$B/libverus_bzlib_decomp.a" $RL

echo "=== Running gcc -O2 ==="
"$B/difftest_O2" $C/*

echo "=== Running clang-21 ASan+UBSan -DBZ_DEBUG ==="
"$B/difftest_san" $C/*
