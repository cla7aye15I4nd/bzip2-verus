// Shared verified primitives for bzip2-verus: C array permissions (`arr`) and
// the compression state layout (`estate`). Verified with `--no-cheating`.
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

pub mod arr;
pub mod crctable;
pub mod estate;
