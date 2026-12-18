#!/bin/bash
# Verify verus/bzip2/bzlib/file with --no-cheating and run differential tests
# against C bzlib.c on tests/corpus/c/* and tests/corpus/d/* under both
# gcc -O2 and clang-21 ASan+UBSan -DBZ_DEBUG.
set -e
cd "$(dirname "$0")/../.."
S=build/src
B=build/bzlib_file
T=tests/bzlib_file
V=${VERUS:-/home/moe/OwnSpec/build/tmp/verus/dl/verus-x86-linux/verus}
export TMPDIR=$PWD/build/tmp
mkdir -p "$B" "$TMPDIR"

# 1. Build thin bridge crate connecting verus_bzlib_file to verified
#    verus_bzlib_comp and verus_bzlib_decomp.
$V "$B/stream_bridge.rs" \
  --crate-type=lib --crate-name=stream_bridge \
  --import libc_spec=build/tcb/libc_spec.vir \
  --import bzlib_sys=build/tcb/bzlib_sys.vir \
  --import libc_io=build/tcb/libc_io.vir \
  --import verus_bzlib_comp=build/bzlib_comp/verus_bzlib_comp.vir \
  --import verus_bzlib_decomp=build/bzlib_decomp/verus_bzlib_decomp.vir \
  -L dependency=build/tcb -L dependency=build/dec \
  -L dependency=build/bzlib_comp -L dependency=build/bzlib_decomp \
  --extern libc_spec=build/tcb/liblibc_spec.rlib \
  --extern bzlib_sys=build/tcb/libbzlib_sys.rlib \
  --extern libc_io=build/tcb/liblibc_io.rlib \
  --extern verus_bzlib_comp=build/bzlib_comp/libverus_bzlib_comp.rlib \
  --extern verus_bzlib_decomp=build/bzlib_decomp/libverus_bzlib_decomp.rlib \
  --export "$B/stream_bridge.vir" \
  --compile -C opt-level=2 -o "$B/libstream_bridge.rlib"

# 2. Verify & export verus_bzlib_file (rlib + vir) with --no-cheating
$V verus/bzip2/bzlib/file/lib.rs \
  --crate-type=lib --crate-name=verus_bzlib_file \
  --import libc_spec=build/tcb/libc_spec.vir \
  --import bzlib_sys=build/tcb/bzlib_sys.vir \
  --import libc_io=build/tcb/libc_io.vir \
  --import stream_bridge="$B/stream_bridge.vir" \
  -L dependency=build/tcb -L dependency=build/dec \
  -L dependency=build/bzlib_comp -L dependency=build/bzlib_decomp \
  -L dependency="$B" \
  --extern libc_spec=build/tcb/liblibc_spec.rlib \
  --extern bzlib_sys=build/tcb/libbzlib_sys.rlib \
  --extern libc_io=build/tcb/liblibc_io.rlib \
  --extern stream_bridge="$B/libstream_bridge.rlib" \
  --no-cheating \
  --export "$B/verus_bzlib_file.vir" \
  --compile -C opt-level=2 -o "$B/libverus_bzlib_file.rlib"

# 3. Compile staticlib for C linking
$V verus/bzip2/bzlib/file/lib.rs \
  --crate-type=staticlib --crate-name=verus_bzlib_file \
  --import libc_spec=build/tcb/libc_spec.vir \
  --import bzlib_sys=build/tcb/bzlib_sys.vir \
  --import libc_io=build/tcb/libc_io.vir \
  --import stream_bridge="$B/stream_bridge.vir" \
  -L dependency=build/tcb -L dependency=build/dec \
  -L dependency=build/bzlib_comp -L dependency=build/bzlib_decomp \
  -L dependency="$B" \
  --extern libc_spec=build/tcb/liblibc_spec.rlib \
  --extern bzlib_sys=build/tcb/libbzlib_sys.rlib \
  --extern libc_io=build/tcb/liblibc_io.rlib \
  --extern stream_bridge="$B/libstream_bridge.rlib" \
  --no-cheating --no-verify \
  --compile -C opt-level=2 -o "$B/libverus_bzlib_file.a"

# 4. Build C differential test harnesses (gcc -O2 and clang-21 ASan+UBSan -DBZ_DEBUG)
#    Rename C BZ2_decompress -> c_BZ2_decompress so Verus decompress and C decompress
#    run side-by-side without symbol collision.
CF="-std=c99 -D_GNU_SOURCE -D_FILE_OFFSET_BITS=64 -I$S -DBZ2_decompress=c_BZ2_decompress"
LIB="$S/blocksort.c $S/huffman.c $S/crctable.c $S/randtable.c $S/compress.c $S/decompress.c $S/bzlib.c"
SAN="-g -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -DBZ_DEBUG"
RL="-lpthread -ldl -lm"

gcc -O2 $CF -o "$B/diff_O2" "$T/diff.c" $LIB "$B/libverus_bzlib_file.a" $RL
clang-21 $SAN $CF -o "$B/diff_san" "$T/diff.c" $LIB "$B/libverus_bzlib_file.a" $RL

echo "=== Running gcc -O2 ==="
"$B/diff_O2" --c tests/corpus/c/* --d tests/corpus/d/*

echo "=== Running clang-21 ASan+UBSan -DBZ_DEBUG ==="
"$B/diff_san" --c tests/corpus/c/* --d tests/corpus/d/*
