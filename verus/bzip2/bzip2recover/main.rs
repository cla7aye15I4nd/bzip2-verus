// Standalone 100%-Verus bzip2recover executable entry point.
// All 14 functions of build/src/bzip2recover.c are translated and verified
// inside `verus!` with `--no-cheating` (0 errors).
// Links ONLY verified Verus crates (`verus_common`, `libc_spec`, `libc_io`) + libc.
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

mod bitstream;
mod recover;
mod spec;

// ===========================================================================
// TRUSTED OS boundary (outside verus!): reads argv and calls verified
// `recover::recover_main`.
// ===========================================================================

fn main() {
    use std::os::unix::ffi::OsStrExt;

    let args: Vec<Vec<u8>> = std::env::args_os()
        .map(|a| {
            let mut bytes = a.as_bytes().to_vec();
            if let Some(pos) = bytes.iter().position(|&b| b == 0) {
                bytes.truncate(pos);
            }
            bytes
        })
        .collect();

    let ec = recover::recover_main(&args);
    std::process::exit(ec);
}
