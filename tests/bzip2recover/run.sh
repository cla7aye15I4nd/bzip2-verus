#!/bin/bash
# Differential test suite: build/e2e/bzip2recover_verus vs C bzip2recover
set -euo pipefail
cd "$(dirname "$0")/../.."

VERUS_BIN="build/e2e/bzip2recover_verus"
C_DIR="build/bzip2recover"
C_BIN="$C_DIR/bzip2recover_c"
C_ASAN_BIN="$C_DIR/bzip2recover_c_asan"

mkdir -p "$C_DIR"

echo "=== Compiling reference C bzip2recover ==="
gcc -O2 -Wall -Wextra -o "$C_BIN" build/src/bzip2recover.c
clang-21 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer \
  -o "$C_ASAN_BIN" build/src/bzip2recover.c

if [ ! -x "$VERUS_BIN" ]; then
  echo "ERROR: $VERUS_BIN not found or not executable"
  exit 1
fi

TMPBASE=$(mktemp -d "${TMPDIR:-/tmp}/bzip2recover_diff.XXXXXX")
trap 'rm -rf "$TMPBASE"' EXIT

PASS=0
FAIL=0

# diff_case <name> <setup_fn> <arg_relpath>
# Runs C, C+ASan, and Verus in isolated copies of the test directory and compares
# exit codes, generated filenames, and byte-for-byte contents of all rec*.bz2 files.
diff_case() {
  local name="$1"
  local src_dir="$2"
  shift 2
  # Remaining args are passed to bzip2recover (relative to workdir)

  local dir_c="$TMPBASE/${name}_c"
  local dir_asan="$TMPBASE/${name}_asan"
  local dir_v="$TMPBASE/${name}_v"
  cp -a "$src_dir" "$dir_c"
  cp -a "$src_dir" "$dir_asan"
  cp -a "$src_dir" "$dir_v"

  local ec_c=0 ec_asan=0 ec_v=0
  (cd "$dir_c" && "$OLDPWD/$C_BIN" "$@" >/dev/null 2>"$TMPBASE/${name}_c.err") || ec_c=$?
  (cd "$dir_asan" && "$OLDPWD/$C_ASAN_BIN" "$@" >/dev/null 2>"$TMPBASE/${name}_asan.err") || ec_asan=$?
  (cd "$dir_v" && "$OLDPWD/$VERUS_BIN" "$@" >/dev/null 2>"$TMPBASE/${name}_v.err") || ec_v=$?

  if [ "$ec_c" -ne "$ec_v" ] || [ "$ec_c" -ne "$ec_asan" ]; then
    echo "FAIL [$name]: exit code mismatch: C=$ec_c ASan=$ec_asan Verus=$ec_v"
    FAIL=$((FAIL + 1))
    return
  fi

  # Compare list of all files in dir_c vs dir_v (relative paths, sorted)
  local list_c="$TMPBASE/${name}_list_c"
  local list_v="$TMPBASE/${name}_list_v"
  (cd "$dir_c" && find . -type f | sort) > "$list_c"
  (cd "$dir_v" && find . -type f | sort) > "$list_v"

  if ! diff -u "$list_c" "$list_v" >/dev/null; then
    echo "FAIL [$name]: generated file list mismatch"
    diff -u "$list_c" "$list_v"
    FAIL=$((FAIL + 1))
    return
  fi

  # Compare every file byte-for-byte
  local file_mismatch=0
  local rec_count=0
  while IFS= read -r rel; do
    if ! cmp -s "$dir_c/$rel" "$dir_v/$rel"; then
      echo "FAIL [$name]: byte mismatch in $rel"
      file_mismatch=1
    fi
    case "$(basename "$rel")" in
      rec*.bz2) rec_count=$((rec_count + 1)) ;;
    esac
  done < "$list_c"

  if [ "$file_mismatch" -ne 0 ]; then
    FAIL=$((FAIL + 1))
    return
  fi

  echo "PASS [$name]: exit=$ec_v, rec_files=$rec_count (byte-for-byte identical)"
  PASS=$((PASS + 1))
}

echo "=== Running differential tests ==="

# 1. Official bzip2 samples: sample1.bz2, sample2.bz2, sample3.bz2
for s in sample1 sample2 sample3; do
  d="$TMPBASE/src_$s"
  mkdir -p "$d"
  cp "bzip2/${s}.bz2" "$d/"
  diff_case "$s" "$d" "${s}.bz2"
  # Verify recovered blocks decompress cleanly
  for f in "$TMPBASE/${s}_v"/rec*.bz2; do
    bzip2 -t "$f"
  done
done

# 2. Synthetic multi-block .bz2 file (4 blocks with bzip2 -1 = 100KB/block)
d="$TMPBASE/src_multiblock"
mkdir -p "$d"
python3 -c '
import hashlib
out = bytearray()
# 400KB of deterministic semi-compressible data -> 4+ blocks at -1 (100KB)
for i in range(4000):
    h = hashlib.sha256(f"block-test-{i}".encode()).digest()
    out.extend(h * 3)
    out.extend(b"A" * 4)
open("'"$d"'/multi.bz2.raw", "wb").write(out)
'
bzip2 -1 -c "$d/multi.bz2.raw" > "$d/multi.bz2"
rm "$d/multi.bz2.raw"
diff_case "multiblock" "$d" "multi.bz2"

# Check we actually got >= 3 blocks and they concatenate back to original
MULTIBLOCK_COUNT=$(ls "$TMPBASE/multiblock_v"/rec*.bz2 | wc -l)
if [ "$MULTIBLOCK_COUNT" -lt 3 ]; then
  echo "FAIL [multiblock_check]: expected >=3 blocks, got $MULTIBLOCK_COUNT"
  FAIL=$((FAIL + 1))
else
  cat "$TMPBASE/multiblock_v"/rec*.bz2 | bzip2 -d > "$TMPBASE/multiblock_recovered.raw"
  bzip2 -d -c "$d/multi.bz2" > "$TMPBASE/multiblock_orig.raw"
  if cmp -s "$TMPBASE/multiblock_recovered.raw" "$TMPBASE/multiblock_orig.raw"; then
    echo "PASS [multiblock_roundtrip]: $MULTIBLOCK_COUNT blocks concatenated & decompressed identically"
    PASS=$((PASS + 1))
  else
    echo "FAIL [multiblock_roundtrip]: decompressed concatenation differs"
    FAIL=$((FAIL + 1))
  fi
fi

# 3. Corrupted multi-block .bz2 file: flip bytes in the middle of block 2
d="$TMPBASE/src_corrupt"
mkdir -p "$d"
cp "$TMPBASE/src_multiblock/multi.bz2" "$d/corrupt.bz2"
python3 -c '
data = bytearray(open("'"$d"'/corrupt.bz2", "rb").read())
# Corrupt bytes around 35% into the file (inside block 2, away from headers)
mid = int(len(data) * 0.35)
for i in range(mid, mid + 16):
    data[i] ^= 0xFF
open("'"$d"'/corrupt.bz2", "wb").write(data)
'
diff_case "corrupt_multiblock" "$d" "corrupt.bz2"

# Verify block 1 and block 3+ decompress cleanly on Verus output!
bzip2 -t "$TMPBASE/corrupt_multiblock_v/rec00001corrupt.bz2"
bzip2 -t "$TMPBASE/corrupt_multiblock_v/rec00003corrupt.bz2"
echo "PASS [corrupt_multiblock_verify]: undamaged blocks 1 and 3 decompress cleanly"
PASS=$((PASS + 1))

# 4. Edge case: empty file
d="$TMPBASE/src_empty"
mkdir -p "$d"
: > "$d/empty.bz2"
diff_case "empty_file" "$d" "empty.bz2"

# 5. Edge case: non-bzip2 file
d="$TMPBASE/src_nonbz2"
mkdir -p "$d"
printf 'Hello world, this is definitely not a bzip2 file!\n' > "$d/plain.txt"
diff_case "non_bz2_file" "$d" "plain.txt"

# 6. Edge case: filename NOT ending in .bz2 (appends .bz2)
d="$TMPBASE/src_noext"
mkdir -p "$d"
cp "bzip2/sample1.bz2" "$d/archive.dat"
diff_case "no_bz2_suffix" "$d" "archive.dat"
if [ ! -f "$TMPBASE/no_bz2_suffix_v/rec00001archive.dat.bz2" ]; then
  echo "FAIL [no_bz2_suffix_name]: expected rec00001archive.dat.bz2"
  FAIL=$((FAIL + 1))
else
  bzip2 -t "$TMPBASE/no_bz2_suffix_v/rec00001archive.dat.bz2"
  echo "PASS [no_bz2_suffix_name]: rec00001archive.dat.bz2 created & valid"
  PASS=$((PASS + 1))
fi

# 7. Edge case: filename in subdirectory (path splitting on '/')
d="$TMPBASE/src_subdir"
mkdir -p "$d/sub/dir"
cp "bzip2/sample3.bz2" "$d/sub/dir/sample3.bz2"
diff_case "subdir_path" "$d" "sub/dir/sample3.bz2"

# 8. Edge case: missing file
d="$TMPBASE/src_missing"
mkdir -p "$d"
diff_case "missing_file" "$d" "does_not_exist.bz2"

# 9. Edge case: bad args (0 args, 2 args)
d="$TMPBASE/src_badargs"
mkdir -p "$d"
diff_case "no_args" "$d"
diff_case "too_many_args" "$d" "a.bz2" "b.bz2"

# 10. Edge case: overly long filename (>= 1980 chars)
d="$TMPBASE/src_longname"
mkdir -p "$d"
LONGNAME=$(python3 -c 'print("a" * 1985)')
diff_case "long_filename" "$d" "$LONGNAME"

# 11. Edge case: existing output file (O_EXCL must fail without clobbering)
d="$TMPBASE/src_excl"
mkdir -p "$d"
cp "bzip2/sample3.bz2" "$d/sample3.bz2"
printf 'sentinel' > "$d/rec00001sample3.bz2"
diff_case "o_excl_no_clobber" "$d" "sample3.bz2"

echo "========================================"
echo "Differential test summary: $PASS passed, $FAIL failed"
if [ "$FAIL" -ne 0 ]; then
  exit 1
fi
