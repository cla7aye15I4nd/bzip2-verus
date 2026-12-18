#!/usr/bin/env bash
# Run after verus/verify.sh, with the same verifier and artifacts.
set -euo pipefail
cd "$(dirname "$0")/../.."
V=${VERUS:-verus}
args=(tests/permissions/cases.rs --crate-type=lib --no-cheating --triggers-mode silent
      -L dependency=build/common -L dependency=build/tcb)
for crate in verus_common libc_spec libc_io bzlib_sys; do
    dir=build/tcb
    if [[ $crate == verus_common ]]; then dir=build/common; fi
    args+=(--import "$crate=$dir/$crate.vir" --extern "$crate=$dir/lib$crate.rlib")
done
"$V" "${args[@]}"
for case in wrong_free wrong_bzfree partial_free wrong_allocator close_std forge_file forge_fd; do
    if out=$("$V" "${args[@]}" --cfg "$case" 2>&1); then
        echo "Unexpected verification success for $case" >&2
        exit 1
    fi
    expected='precondition not satisfied'
    if [[ $case == forge_* ]]; then expected='constructor for an opaque datatype'; fi
    if ! grep -q "$expected" <<< "$out"; then
        echo "$out" >&2
        exit 1
    fi
    echo "Rejected $case"
done
