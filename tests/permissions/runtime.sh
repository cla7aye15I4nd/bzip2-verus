#!/usr/bin/env bash
# Linux integration checks. Run after verus/verify.sh.
set -euo pipefail
cd "$(dirname "$0")/../.."
bin="$PWD/build/e2e"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
gcc -Wall -Wextra -fPIC -shared tests/permissions/fail_fdopen.c -o "$tmp/fail.so"
lsan=$(gcc -print-file-name=liblsan.so)
[[ -f "$lsan" ]] || { echo "liblsan.so is required" >&2; exit 1; }
cp bzip2/sample1.bz2 "$tmp/input.bz2"
cd "$tmp"
python3 - <<'PY'
import bz2
from pathlib import Path

parts = [b'', b'abcdef' * 64, bytes(range(256)), b''] * 250
Path('concat.bz2').write_bytes(b''.join(bz2.compress(p, 1) for p in parts))
Path('expected').write_bytes(b''.join(parts))
PY
for flag in -dc -dsc -t; do
    LD_PRELOAD="$lsan" LSAN_OPTIONS=exitcode=23 "$bin/bzip2_verus" "$flag" < concat.bz2 > actual
    if [[ $flag != -t ]]; then cmp expected actual; fi
    echo "Passed 1000 concatenated streams ($flag)"
done

check_failure() {
    local status=0
    LD_PRELOAD="$tmp/fail.so" "$@" 2>err || status=$?
    if (( status != 1 )); then
        cat err >&2
        echo "Unexpected status $status for $*" >&2
        exit 1
    fi
    echo "Passed fdopen failure ($1)"
}
check_failure "$bin/bzip2_verus" expected
check_failure "$bin/bzip2recover_verus" input.bz2
