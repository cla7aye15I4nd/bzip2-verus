#!/bin/bash
# End-to-end differential test suite for the standalone 100%-Verus bzip2 binary
# (build/e2e/bzip2_verus) against reference C bzip2 (build/e2e/bzip2_c).
set -euo pipefail
cd "$(dirname "$0")/../.."

S=build/src
B=build/e2e
TMP=$B/tmp
rm -rf "$TMP"
mkdir -p "$B" "$TMP"

CF="-std=c89 -D_GNU_SOURCE -D_FILE_OFFSET_BITS=64 -I$S"
LIB="$S/blocksort.c $S/huffman.c $S/crctable.c $S/randtable.c $S/compress.c $S/decompress.c $S/bzlib.c"

if [ ! -x "$B/bzip2_c" ] || [ "${1:-}" = "rebuild" ]; then
  echo "=== Building reference C bzip2 ($B/bzip2_c) ==="
  gcc -O2 $CF -o "$B/bzip2_c" "$S/bzip2.c" $LIB
fi

VERUS_BIN="$B/bzip2_verus"
C_BIN="$B/bzip2_c"

if [ ! -x "$VERUS_BIN" ]; then
  echo "ERROR: $VERUS_BIN not found or not executable"
  exit 1
fi

# ---------------------------------------------------------------------------
# 1. Official bzip2 Makefile 6 tests (sample1/2/3)
# ---------------------------------------------------------------------------
echo "=== [1/5] Official bzip2/Makefile 6 tests on sample1/2/3 ==="
"$VERUS_BIN" -1  < "$S/sample1.ref" > "$TMP/sample1.rb2"
"$VERUS_BIN" -2  < "$S/sample2.ref" > "$TMP/sample2.rb2"
"$VERUS_BIN" -3  < "$S/sample3.ref" > "$TMP/sample3.rb2"
"$VERUS_BIN" -d  < "$S/sample1.bz2" > "$TMP/sample1.tst"
"$VERUS_BIN" -d  < "$S/sample2.bz2" > "$TMP/sample2.tst"
"$VERUS_BIN" -ds < "$S/sample3.bz2" > "$TMP/sample3.tst"

cmp "$S/sample1.bz2" "$TMP/sample1.rb2"
cmp "$S/sample2.bz2" "$TMP/sample2.rb2"
cmp "$S/sample3.bz2" "$TMP/sample3.rb2"
cmp "$TMP/sample1.tst" "$S/sample1.ref"
cmp "$TMP/sample2.tst" "$S/sample2.ref"
cmp "$TMP/sample3.tst" "$S/sample3.ref"
echo "PASS: Official 6/6 sample tests byte-for-byte identical!"

# ---------------------------------------------------------------------------
# 2. All 76 files of tests/corpus/c/*
# ---------------------------------------------------------------------------
echo "=== [2/5] Compression & roundtrip tests on tests/corpus/c/* ==="
c_count=0
for f in tests/corpus/c/*; do
  "$VERUS_BIN" -c "$f" > "$TMP/v.bz2" 2>"$TMP/v.err"
  "$C_BIN"     -c "$f" > "$TMP/c.bz2" 2>"$TMP/c.err"
  if ! cmp -s "$TMP/v.bz2" "$TMP/c.bz2"; then
    echo "FAIL [compress cmp]: $f"
    exit 1
  fi
  "$VERUS_BIN" -dc "$TMP/v.bz2" > "$TMP/v.out" 2>"$TMP/v.err"
  if ! cmp -s "$f" "$TMP/v.out"; then
    echo "FAIL [roundtrip cmp]: $f"
    exit 1
  fi
  c_count=$((c_count + 1))
done
echo "PASS: $c_count/76 corpus/c files matched C bzip2 byte-for-byte on -c and roundtripped on -dc!"

# ---------------------------------------------------------------------------
# 3. All 258 files of tests/corpus/d/* (-dc, -dsc, -t)
# ---------------------------------------------------------------------------
echo "=== [3/5] Decompression (-dc, -dsc) & test (-t) on tests/corpus/d/* ==="
d_count=0
d_dc_ok=0
d_dsc_ok=0
d_t_ok=0
for f in tests/corpus/d/*; do
  # -dc
  set +e
  "$VERUS_BIN" -dc "$f" > "$TMP/v.out" 2>"$TMP/v.err"
  v_rc=$?
  "$C_BIN"     -dc "$f" > "$TMP/c.out" 2>"$TMP/c.err"
  c_rc=$?
  set -e
  if [ "$v_rc" -ne "$c_rc" ]; then
    echo "FAIL [-dc rc]: $f (verus=$v_rc, c=$c_rc)"
    cat "$TMP/v.err"
    cat "$TMP/c.err"
    exit 1
  fi
  if ! cmp -s "$TMP/v.out" "$TMP/c.out"; then
    echo "FAIL [-dc stdout]: $f"
    exit 1
  fi
  d_dc_ok=$((d_dc_ok + 1))

  # -dsc
  set +e
  "$VERUS_BIN" -dsc "$f" > "$TMP/v.out" 2>"$TMP/v.err"
  v_rc=$?
  "$C_BIN"     -dsc "$f" > "$TMP/c.out" 2>"$TMP/c.err"
  c_rc=$?
  set -e
  if [ "$v_rc" -ne "$c_rc" ]; then
    echo "FAIL [-dsc rc]: $f (verus=$v_rc, c=$c_rc)"
    cat "$TMP/v.err"
    cat "$TMP/c.err"
    exit 1
  fi
  if ! cmp -s "$TMP/v.out" "$TMP/c.out"; then
    echo "FAIL [-dsc stdout]: $f"
    exit 1
  fi
  d_dsc_ok=$((d_dsc_ok + 1))

  # -t
  set +e
  "$VERUS_BIN" -t "$f" > "$TMP/v.out" 2>"$TMP/v.err"
  v_rc=$?
  "$C_BIN"     -t "$f" > "$TMP/c.out" 2>"$TMP/c.err"
  c_rc=$?
  set -e
  if [ "$v_rc" -ne "$c_rc" ]; then
    echo "FAIL [-t rc]: $f (verus=$v_rc, c=$c_rc)"
    cat "$TMP/v.err"
    cat "$TMP/c.err"
    exit 1
  fi
  if ! cmp -s "$TMP/v.out" "$TMP/c.out"; then
    echo "FAIL [-t stdout]: $f"
    exit 1
  fi
  d_t_ok=$((d_t_ok + 1))

  d_count=$((d_count + 1))
done
echo "PASS: $d_count/258 corpus/d files matched C bzip2 on -dc ($d_dc_ok), -dsc ($d_dsc_ok), and -t ($d_t_ok)!"

# ---------------------------------------------------------------------------
# 4. Regression tests: cli-0001, cli-0002, cli-0003
# ---------------------------------------------------------------------------
echo "=== [4/5] Regression tests (cli-0001, cli-0002, cli-0003) ==="

# cli-0001: -df on non-bzip2 input (copies verbatim via rewind after BZ2_bzReadClose)
printf "not a bzip2 file at all!\n0123456789\n" > "$TMP/plain.txt"
"$VERUS_BIN" -dfc "$TMP/plain.txt" > "$TMP/v_plain.out" 2>"$TMP/v.err"
"$C_BIN"     -dfc "$TMP/plain.txt" > "$TMP/c_plain.out" 2>"$TMP/c.err"
cmp "$TMP/plain.txt" "$TMP/v_plain.out"
cmp "$TMP/c_plain.out" "$TMP/v_plain.out"
echo "  PASS: cli-0001 (-dfc on non-bzip2 input)"

# cli-0002: missing file
set +e
"$VERUS_BIN" -c "$TMP/does_not_exist_12345" > "$TMP/v.out" 2>"$TMP/v.err"
v_rc=$?
"$C_BIN"     -c "$TMP/does_not_exist_12345" > "$TMP/c.out" 2>"$TMP/c.err"
c_rc=$?
set -e
if [ "$v_rc" -ne "$c_rc" ] || [ "$v_rc" -eq 0 ]; then
  echo "FAIL [cli-0002]: verus=$v_rc c=$c_rc"
  exit 1
fi
echo "  PASS: cli-0002 (missing file, rc=$v_rc == c_rc=$c_rc)"

# cli-0003: -t on corrupt & truncated files (multiple files in one invocation)
head -c 20 "$S/sample1.bz2" > "$TMP/trunc.bz2"
cp "$S/sample1.bz2" "$TMP/corrupt.bz2"
printf '\xff' | dd of="$TMP/corrupt.bz2" bs=1 seek=100 count=1 conv=notrunc 2>/dev/null
set +e
"$VERUS_BIN" -t "$TMP/trunc.bz2" "$TMP/corrupt.bz2" "$TMP/plain.txt" > "$TMP/v.out" 2>"$TMP/v.err"
v_rc=$?
"$C_BIN"     -t "$TMP/trunc.bz2" "$TMP/corrupt.bz2" "$TMP/plain.txt" > "$TMP/c.out" 2>"$TMP/c.err"
c_rc=$?
set -e
if [ "$v_rc" -ne "$c_rc" ] || [ "$v_rc" -ne 2 ]; then
  echo "FAIL [cli-0003]: verus=$v_rc c=$c_rc"
  exit 1
fi
echo "  PASS: cli-0003 (-t on trunc/corrupt/plain files, rc=$v_rc == c_rc=$c_rc)"

# ---------------------------------------------------------------------------
# 5. CLI features: file-to-file (-k, default), bunzip2/bzcat progname, BZIP2 env, --help/--version
# ---------------------------------------------------------------------------
echo "=== [5/5] CLI features (F2F, bunzip2/bzcat, BZIP2 env, --help/--version) ==="

# F2F compress & decompress
cp "$S/sample1.ref" "$TMP/f2f.dat"
"$VERUS_BIN" -1 "$TMP/f2f.dat"
test -f "$TMP/f2f.dat.bz2" && test ! -f "$TMP/f2f.dat"
cmp "$S/sample1.bz2" "$TMP/f2f.dat.bz2"
"$VERUS_BIN" -d "$TMP/f2f.dat.bz2"
test -f "$TMP/f2f.dat" && test ! -f "$TMP/f2f.dat.bz2"
cmp "$S/sample1.ref" "$TMP/f2f.dat"

# bunzip2 & bzcat symlinks
ln -sf "$(realpath "$VERUS_BIN")" "$TMP/bunzip2"
ln -sf "$(realpath "$VERUS_BIN")" "$TMP/bzcat"
"$TMP/bzcat" "$S/sample1.bz2" > "$TMP/bzcat.out"
cmp "$S/sample1.ref" "$TMP/bzcat.out"
cp "$S/sample1.bz2" "$TMP/bunz.bz2"
"$TMP/bunzip2" -k "$TMP/bunz.bz2"
test -f "$TMP/bunz.bz2" && test -f "$TMP/bunz"
cmp "$S/sample1.ref" "$TMP/bunz"

# BZIP2 env var (-1 via env)
BZIP2="-1" "$VERUS_BIN" -c "$S/sample1.ref" > "$TMP/env1.bz2"
cmp "$S/sample1.bz2" "$TMP/env1.bz2"

# --help & --version
"$VERUS_BIN" --help >/dev/null 2>&1
"$VERUS_BIN" --version >/dev/null 2>&1

echo "PASS: All CLI feature tests passed!"
echo "============================================"
echo "ALL END-TO-END TESTS PASSED (100% VERUS)!"
echo "============================================"
