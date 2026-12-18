# Verification scope

The unit of proof is a function contract. Verus checks that each caller
establishes the callee's `requires` clauses and that each returning path
establishes the function's `ensures` clauses. Callers can then use those
guarantees without expanding the callee. Loop invariants carry facts across
iterations. The verifier checks tracked ownership before erasing proof code.

## Following one buffer through the CLI

1. [`c_malloc`](../verus/libc/spec/lib.rs) returns a pointer and a tracked
   permission. On success the contract gives the byte range, provenance and
   allocation metadata. A failed allocation grants no usable block guarantee.
2. [`carve`](../verus/common/arr.rs) splits the raw bytes into one
   `PointsTo<T>` per array element. `Arr::wf` relates each permission to its
   address. `wr` establishes initialization and the stored value. `rd` requires
   an in-bounds initialized element.
3. [`BZ2_bzRead`](../verus/bzip2/bzlib/file/file_api.rs) guarantees that the
   returned byte count fits the requested buffer and that the returned prefix
   is initialized for a valid read. This supplies the initialization condition
   for [`c_fwrite`](../verus/libc/io/lib.rs).
4. `uncarve` rejoins the bytes. `c_free` requires a non-null original base,
   matching provenance, the entire original extent and the libc allocator
   family. A different allocation's permission, a subrange or a callback
   allocation fails this check. The metadata is indexed by provenance so
   recycling an address does not recycle the old permission.

The [bzlib ABI](../verus/ffi/bzlib.rs) defines `BzStream`, `bz_block`,
`call_bzalloc` and `call_bzfree`. Both codec directions import this shared
interface. The same range and provenance checks apply to callback allocations.
The FFI contract assumes compatible callbacks and a valid context for the
lifetime of the stream. It distinguishes libc from callback allocations
without proving the identity or behavior of individual custom callbacks.

## Files and concatenated streams

Only [libc_io](../verus/libc/io/lib.rs) can construct `FilePerm` and `FdPerm`
within verified code. A close consumes the permission for that handle.
Standard streams are borrowed, so repeated access cannot yield permission
to close them. `c_fdopen_owned` transfers the descriptor to a stream on
success. On failure the trusted wrapper closes the descriptor and restores
the original error number.

In [streams.rs](../verus/bzip2/cli/io/streams.rs), `BZ_READ_CLOSE!` and
`BZ_WRITE_CLOSE!` expand to verified API calls. Their trailing arguments
name the permissions. The write macro supplies the four optional null
counter arguments. Both CLI readers use `copy_unused` to copy the unread
suffix before closing a reader. Its contract relates the copied bytes to
the old reader buffer. The public C-style `BZ2_bzReadGetUnused` API remains
available.

## What the algorithm contracts say

| Entry point | Selected guarantees |
|---|---|
| [`BZ2_blockSort`](../verus/bzip2/blocksort/block_sort.rs) | The output indices form a permutation, the input block is preserved and `origPtr` is in range. |
| [`BZ2_hbMakeCodeLengths`](../verus/bzip2/huffman/huffman.rs) | Each requested code length is initialized and lies between 1 and `maxLen`. |
| [`BZ2_decompress_split`](../verus/bzip2/decompress/decompress.rs) | Each continuing transition establishes the next state's invariant and decreases the remaining bit count. |
| [`run_bzip2`](../verus/bzip2/cli/bin/main.rs) | The body is checked under preconditions on the program name, arguments and environment strings. Its contract does not specify the complete CLI output or exit code. |

The proofs leave open lexicographic ordering of all rotations, Huffman
optimality, full round-trip correctness, whole-program termination, leak
freedom and equivalence to the patched C programs. A tracked permission
can be discarded. Checking a release establishes its validity when called.

## Trust and reproduction

[verify.sh](../verus/verify.sh) checks `common` and `bzip2` with
`--no-cheating`. The trusted crates `libc_spec`, `libc_io` and `bzlib_sys`
supply FFI contracts. Their external bodies, OS startup code and C entry
wrappers outside `verus!` require separate review. The stat accessors assume
the Linux x86-64 ABI. The wrappers initialize the full 256-byte backing
buffer before calling `stat` or `lstat`.

After running `bash verus/verify.sh`, use the same `VERUS` executable for
`bash tests/permissions/run.sh`. It verifies a valid client and checks seven
deliberately invalid clients for the expected diagnostics without executing
them. On Linux, `bash tests/permissions/runtime.sh` uses Python 3, GCC and
LeakSanitizer to check 1,000 concatenated streams and injects a failed
`fdopen` into both CLIs. These tests exercise specific paths. The
[differential suites](../tests) compare selected results against C.
