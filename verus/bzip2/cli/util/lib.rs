// Pure utility, arithmetic, string, filename, linked-list, and CLI flag-parsing
// functions of bzip2.c in Verus: crate root and thin extern "C" wrappers.
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

pub mod cell;
pub mod filename;
pub mod flags;
pub mod uint64;

pub use cell::*;
pub use filename::*;
pub use flags::*;
pub use uint64::*;

use vstd::prelude::*;

unsafe extern "C" {
    fn getenv(name: *const i8) -> *const i8;
    fn strlen(s: *const i8) -> usize;
}

/// Helper (trusted, outside verus!): construct a `&[u8]` slice including the NUL byte.
unsafe fn cstr_to_slice<'a>(p: *const u8) -> &'a [u8] {
    let len = unsafe { strlen(p as *const i8) };
    unsafe { core::slice::from_raw_parts(p, len + 1) }
}

/// Helper (trusted, outside verus!): construct a `&mut [u8]` slice of fixed capacity `cap`.
unsafe fn buf_to_mut_slice<'a>(p: *mut u8, cap: usize) -> &'a mut [u8] {
    unsafe { core::slice::from_raw_parts_mut(p, cap) }
}

// ============================================================================
// Thin extern "C" FFI wrappers for differential testing against bzip2.c
// ============================================================================

#[unsafe(no_mangle)]
pub extern "C" fn verus_uInt64_from_UInt32s(n: *mut UInt64, lo32: u32, hi32: u32) {
    uInt64_from_UInt32s(unsafe { &mut *n }, lo32, hi32);
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_uInt64_to_double(n: *const UInt64) -> f64 {
    uInt64_to_double(unsafe { &*n })
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_uInt64_to_u64(n: *const UInt64) -> u64 {
    uInt64_to_u64(unsafe { &*n })
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_uInt64_isZero(n: *const UInt64) -> u8 {
    if uInt64_isZero(unsafe { &*n }) { 1 } else { 0 }
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_uInt64_qrm10(n: *mut UInt64) -> i32 {
    uInt64_qrm10(unsafe { &mut *n })
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_uInt64_toAscii(outbuf: *mut u8, n: *const UInt64) {
    let slice = unsafe { buf_to_mut_slice(outbuf, 32) };
    let _ = uInt64_toAscii(slice, unsafe { &*n });
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_copyFileName_checked(to: *mut u8, from: *const u8) -> u8 {
    let to_slice = unsafe { buf_to_mut_slice(to, FILE_NAME_LEN) };
    let from_slice = unsafe { cstr_to_slice(from) };
    if copyFileName_checked(to_slice, from_slice) { 1 } else { 0 }
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_copyFileName(to: *mut u8, from: *const u8, exit_value: *mut i32) {
    let to_slice = unsafe { buf_to_mut_slice(to, FILE_NAME_LEN) };
    let from_slice = unsafe { cstr_to_slice(from) };
    copyFileName(to_slice, from_slice, unsafe { &mut *exit_value });
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_containsDubiousChars(name: *const u8) -> u8 {
    let s = unsafe { cstr_to_slice(name) };
    if containsDubiousChars(s) { 1 } else { 0 }
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_hasSuffix(s: *const u8, suffix: *const u8) -> u8 {
    let ss = unsafe { cstr_to_slice(s) };
    let sx = unsafe { cstr_to_slice(suffix) };
    if hasSuffix(ss, sx) { 1 } else { 0 }
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_mapSuffix(
    name: *mut u8,
    oldSuffix: *const u8,
    newSuffix: *const u8,
) -> u8 {
    let old_s = unsafe { cstr_to_slice(oldSuffix) };
    let new_s = unsafe { cstr_to_slice(newSuffix) };
    let cur_len = unsafe { strlen(name as *const i8) };
    let cap = if cur_len + new_s.len() + 1 > FILE_NAME_LEN {
        cur_len + new_s.len() + 1
    } else {
        FILE_NAME_LEN
    };
    let name_slice = unsafe { buf_to_mut_slice(name, cap) };
    if mapSuffix(name_slice, old_s, new_s) { 1 } else { 0 }
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_snocString(root: *mut Cell, name: *const u8) -> *mut Cell {
    let s = unsafe { cstr_to_slice(name) };
    snocString(root, s, Tracked::assume_new())
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_addFlagsFromEnvVar(argList: *mut *mut Cell, varName: *const u8) {
    let env_ptr = unsafe { getenv(varName as *const i8) } as *const u8;
    if !env_ptr.is_null() {
        let env_slice = unsafe { cstr_to_slice(env_ptr) };
        let root = unsafe { *argList };
        let new_root = addFlagsFromEnvStr(root, env_slice, Tracked::assume_new());
        unsafe {
            *argList = new_root;
        }
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_freeCellList(root: *mut Cell) {
    freeCellList(root, Tracked::assume_new());
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_setExit(exit_value: *mut i32, v: i32) {
    setExit(unsafe { &mut *exit_value }, v);
}

#[unsafe(no_mangle)]
pub extern "C" fn verus_parse_cli_flags(
    arg_list: *mut Cell,
    prog_name: *const u8,
    out_cfg: *mut CliConfig,
) -> i32 {
    let pn = unsafe { cstr_to_slice(prog_name) };
    let (cfg, outcome) = parse_cli_flags(arg_list, pn, Tracked::assume_new());
    unsafe {
        *out_cfg = cfg;
    }
    match outcome {
        FlagParseOutcome::Ok => 0,
        FlagParseOutcome::Help => 1,
        FlagParseOutcome::BadFlag => 2,
        FlagParseOutcome::ConflictCT => 3,
    }
}

const _: () = {
    use core::mem::{align_of, size_of};
    assert!(size_of::<UInt64>() == 8);
    assert!(size_of::<Cell>() == 16);
    assert!(align_of::<Cell>() == 8);
};
