# bzip2-verus

A trial: two bzip2 functions, `generateMTFValues` (compress.c) and
`BZ2_decompress` (decompress.c), translated almost line by line into
[Verus](https://github.com/verus-lang/verus) with raw pointers and permission
tokens (`vstd::raw_ptr`), and verified free of undefined behaviour, including
reads of uninitialized memory.

The same two functions translated into Lean are in the companion repository
`bzip2-lean`.

Status on 2026-12-18: a survey of how each C idiom maps to Verus is in
progress. Nothing is translated yet.

| Path | Contents |
|---|---|
| `bzip2/` | upstream bzip2 at f5dfc96, a shallow submodule |
| `patches/` | the six patches applied before translation ([patches/README.md](patches/README.md)) |
