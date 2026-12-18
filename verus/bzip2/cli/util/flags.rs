// CLI argument & flag parsing helpers from bzip2.c::main (lines 1844-1988).
// All functions are fully verified with `--no-cheating`.
use crate::cell::{
    arr_cstr_len, arr_starts_with, arr_strlen, is_flag, lemma_arr_cstr_props, Cell, CellListPerm,
};
use crate::filename::{
    cstr_contains, cstr_len, cstr_len_spec, cstr_slice_valid, lemma_cstr_len_props,
    lemma_cstr_len_unique,
};
use libc_io::arr::rd;
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;

verus! {

/// Source modes (bzip2.c:192-194).
pub const SM_I2O: i32 = 1;
pub const SM_F2O: i32 = 2;
pub const SM_F2F: i32 = 3;

/// Operation modes (bzip2.c:197-199).
pub const OM_Z: i32 = 1;
pub const OM_UNZ: i32 = 2;
pub const OM_TEST: i32 = 3;

/// Parsed CLI configuration matching bzip2.c globals.
#[repr(C)]
#[derive(Copy, Clone, PartialEq, Eq)]
pub struct CliConfig {
    pub op_mode: i32,
    pub src_mode: i32,
    pub verbosity: i32,
    pub block_size_100k: i32,
    pub work_factor: i32,
    pub keep_input_files: bool,
    pub small_mode: bool,
    pub force_overwrite: bool,
    pub noisy: bool,
    pub num_file_names: i32,
    pub longest_file_name: i32,
    pub show_license: bool,
    pub redundant_best: bool,
    pub redundant_fast: bool,
}

#[repr(C)]
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum FlagParseOutcome {
    Ok,
    Help,
    BadFlag,
    ConflictCT,
}

pub open spec fn cli_config_wf(c: CliConfig) -> bool {
    &&& (c.op_mode == OM_Z || c.op_mode == OM_UNZ || c.op_mode == OM_TEST)
    &&& (c.src_mode == SM_I2O || c.src_mode == SM_F2O || c.src_mode == SM_F2F)
    &&& (0 <= c.verbosity <= 4)
    &&& (c.op_mode == OM_Z ==> (1 <= c.block_size_100k <= 9))
    &&& (c.op_mode != OM_Z ==> c.block_size_100k == 0)
    &&& (c.op_mode == OM_Z && c.small_mode ==> c.block_size_100k <= 2)
    &&& !(c.op_mode == OM_TEST && c.src_mode == SM_F2O)
    &&& (c.work_factor == 30 || c.work_factor == 1)
    &&& (c.num_file_names >= 0)
    &&& (c.longest_file_name >= 7)
}

/// Computes the basename offset inside `prog_name_really` after the last `'/'` (bzip2.c:1849-1851).
pub fn extract_prog_name_offset(prog_name_really: &[u8]) -> (off: usize)
    requires
        cstr_slice_valid(prog_name_really@),
    ensures
        off as nat <= cstr_len_spec(prog_name_really@),
        off < prog_name_really.len(),
{
    let len = cstr_len(prog_name_really);
    let mut off: usize = 0;
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= off <= i <= len,
            len as nat == cstr_len_spec(prog_name_really@),
            len < prog_name_really.len(),
        decreases len - i,
    {
        if prog_name_really[i] == b'/' {
            off = i + 1;
        }
        i = i + 1;
    }
    off
}

/// Sets default `op_mode` and `src_mode` from `prog_name` (`bunzip2`/`bzcat`/`bz2cat`,
/// bzip2.c:1881-1895).
pub fn detect_prog_name_modes(
    prog_name: &[u8],
    num_file_names: i32,
    op_mode: &mut i32,
    src_mode: &mut i32,
)
    requires
        cstr_slice_valid(prog_name@),
        *old(src_mode) == SM_I2O || *old(src_mode) == SM_F2O || *old(src_mode) == SM_F2F,
    ensures
        *final(op_mode) == OM_Z || *final(op_mode) == OM_UNZ,
        *final(src_mode) == SM_I2O || *final(src_mode) == SM_F2O || *final(src_mode) == SM_F2F,
{
    *op_mode = OM_Z;
    let unzip_lo: &[u8] = &[b'u', b'n', b'z', b'i', b'p', 0u8];
    let unzip_hi: &[u8] = &[b'U', b'N', b'Z', b'I', b'P', 0u8];
    let z2cat_lo: &[u8] = &[b'z', b'2', b'c', b'a', b't', 0u8];
    let z2cat_hi: &[u8] = &[b'Z', b'2', b'C', b'A', b'T', 0u8];
    let zcat_lo: &[u8] = &[b'z', b'c', b'a', b't', 0u8];
    let zcat_hi: &[u8] = &[b'Z', b'C', b'A', b'T', 0u8];
    proof {
        lemma_cstr_len_unique(unzip_lo@, 5);
        lemma_cstr_len_unique(unzip_hi@, 5);
        lemma_cstr_len_unique(z2cat_lo@, 5);
        lemma_cstr_len_unique(z2cat_hi@, 5);
        lemma_cstr_len_unique(zcat_lo@, 4);
        lemma_cstr_len_unique(zcat_hi@, 4);
    }
    if cstr_contains(prog_name, unzip_lo) || cstr_contains(prog_name, unzip_hi) {
        *op_mode = OM_UNZ;
    }
    if cstr_contains(prog_name, z2cat_lo)
        || cstr_contains(prog_name, z2cat_hi)
        || cstr_contains(prog_name, zcat_lo)
        || cstr_contains(prog_name, zcat_hi)
    {
        *op_mode = OM_UNZ;
        *src_mode = if num_file_names == 0 { SM_I2O } else { SM_F2O };
    }
}

/// Parses the `arg_list` linked list of CLI/env flags according to `bzip2.c::main` (lines 1862-1988).
pub fn parse_cli_flags(
    arg_list: *mut Cell,
    prog_name: &[u8],
    Tracked(perm): Tracked<&CellListPerm>,
) -> (r: (CliConfig, FlagParseOutcome))
    requires
        perm.valid_list(arg_list),
        perm.len() <= i32::MAX as nat,
        cstr_slice_valid(prog_name@),
    ensures
        r.1 == FlagParseOutcome::Ok ==> cli_config_wf(r.0),
{
    let dashdash: &[u8] = &[b'-', b'-', 0u8];
    let f_stdout: &[u8] = &[b'-', b'-', b's', b't', b'd', b'o', b'u', b't', 0u8];
    let f_decompress: &[u8] = &[b'-', b'-', b'd', b'e', b'c', b'o', b'm', b'p', b'r', b'e', b's', b's', 0u8];
    let f_compress: &[u8] = &[b'-', b'-', b'c', b'o', b'm', b'p', b'r', b'e', b's', b's', 0u8];
    let f_force: &[u8] = &[b'-', b'-', b'f', b'o', b'r', b'c', b'e', 0u8];
    let f_test: &[u8] = &[b'-', b'-', b't', b'e', b's', b't', 0u8];
    let f_keep: &[u8] = &[b'-', b'-', b'k', b'e', b'e', b'p', 0u8];
    let f_small: &[u8] = &[b'-', b'-', b's', b'm', b'a', b'l', b'l', 0u8];
    let f_quiet: &[u8] = &[b'-', b'-', b'q', b'u', b'i', b'e', b't', 0u8];
    let f_version: &[u8] = &[b'-', b'-', b'v', b'e', b'r', b's', b'i', b'o', b'n', 0u8];
    let f_license: &[u8] = &[b'-', b'-', b'l', b'i', b'c', b'e', b'n', b's', b'e', 0u8];
    let f_exponential: &[u8] = &[b'-', b'-', b'e', b'x', b'p', b'o', b'n', b'e', b'n', b't', b'i', b'a', b'l', 0u8];
    let f_rep_best: &[u8] = &[b'-', b'-', b'r', b'e', b'p', b'e', b't', b'i', b't', b'i', b'v', b'e', b'-', b'b', b'e', b's', b't', 0u8];
    let f_rep_fast: &[u8] = &[b'-', b'-', b'r', b'e', b'p', b'e', b't', b'i', b't', b'i', b'v', b'e', b'-', b'f', b'a', b's', b't', 0u8];
    let f_fast: &[u8] = &[b'-', b'-', b'f', b'a', b's', b't', 0u8];
    let f_best: &[u8] = &[b'-', b'-', b'b', b'e', b's', b't', 0u8];
    let f_verbose: &[u8] = &[b'-', b'-', b'v', b'e', b'r', b'b', b'o', b's', b'e', 0u8];
    let f_help: &[u8] = &[b'-', b'-', b'h', b'e', b'l', b'p', 0u8];

    proof {
        lemma_cstr_len_unique(dashdash@, 2);
        lemma_cstr_len_unique(f_stdout@, 8);
        lemma_cstr_len_unique(f_decompress@, 12);
        lemma_cstr_len_unique(f_compress@, 10);
        lemma_cstr_len_unique(f_force@, 7);
        lemma_cstr_len_unique(f_test@, 6);
        lemma_cstr_len_unique(f_keep@, 6);
        lemma_cstr_len_unique(f_small@, 7);
        lemma_cstr_len_unique(f_quiet@, 7);
        lemma_cstr_len_unique(f_version@, 9);
        lemma_cstr_len_unique(f_license@, 9);
        lemma_cstr_len_unique(f_exponential@, 13);
        lemma_cstr_len_unique(f_rep_best@, 17);
        lemma_cstr_len_unique(f_rep_fast@, 17);
        lemma_cstr_len_unique(f_fast@, 6);
        lemma_cstr_len_unique(f_best@, 6);
        lemma_cstr_len_unique(f_verbose@, 9);
        lemma_cstr_len_unique(f_help@, 6);
    }

    let mut cfg = CliConfig {
        op_mode: OM_Z,
        src_mode: SM_I2O,
        verbosity: 0,
        block_size_100k: 9,
        work_factor: 30,
        keep_input_files: false,
        small_mode: false,
        force_overwrite: false,
        noisy: true,
        num_file_names: 0,
        longest_file_name: 7,
        show_license: false,
        redundant_best: false,
        redundant_fast: false,
    };

    // Phase 1: Find number of filenames and longest filename (bzip2.c:1863-1873).
    let mut decode: bool = true;
    let mut aa: *mut Cell = arg_list;
    let ghost mut idx: int = 0;
    while aa.addr() != 0
        invariant
            perm.valid_list(arg_list),
            perm.len() <= i32::MAX as nat,
            cstr_slice_valid(dashdash@),
            0 <= idx <= perm.ptrs.len(),
            idx == perm.ptrs.len() ==> aa@.addr == 0,
            idx < perm.ptrs.len() ==> aa == perm.ptrs[idx],
            0 <= cfg.num_file_names <= idx,
            cfg.longest_file_name >= 7,
        decreases perm.ptrs.len() - idx,
    {
        let c: Cell = *ptr_ref(aa, Tracked(perm.cells.tracked_borrow(idx)));
        let tracked name_arr = perm.names.tracked_borrow(idx);
        proof {
            lemma_arr_cstr_props(*name_arr);
        }
        if is_flag(c.name, dashdash, Tracked(name_arr)) {
            decode = false;
        } else {
            let b0 = rd(c.name, 0, Tracked(name_arr));
            if !(b0 == b'-' && decode) {
                cfg.num_file_names = cfg.num_file_names + 1;
                let slen = arr_strlen(c.name, Tracked(name_arr));
                let slen_i32: i32 = if slen > i32::MAX as usize {
                    i32::MAX
                } else {
                    slen as i32
                };
                if cfg.longest_file_name < slen_i32 {
                    cfg.longest_file_name = slen_i32;
                }
            }
        }
        aa = c.link;
        proof {
            idx = idx + 1;
        }
    }

    // Default srcMode & opMode from numFileNames and progName (bzip2.c:1877-1895).
    cfg.src_mode = if cfg.num_file_names == 0 {
        SM_I2O
    } else {
        SM_F2F
    };
    detect_prog_name_modes(
        prog_name,
        cfg.num_file_names,
        &mut cfg.op_mode,
        &mut cfg.src_mode,
    );

    // Phase 2: Short flags (bzip2.c:1899-1934).
    aa = arg_list;
    proof {
        idx = 0;
    }
    while aa.addr() != 0
        invariant
            perm.valid_list(arg_list),
            cstr_slice_valid(dashdash@),
            0 <= idx <= perm.ptrs.len(),
            idx == perm.ptrs.len() ==> aa@.addr == 0,
            idx < perm.ptrs.len() ==> aa == perm.ptrs[idx],
            cfg.op_mode == OM_Z || cfg.op_mode == OM_UNZ || cfg.op_mode == OM_TEST,
            cfg.src_mode == SM_I2O || cfg.src_mode == SM_F2O || cfg.src_mode == SM_F2F,
            0 <= cfg.verbosity <= 5,
            1 <= cfg.block_size_100k <= 9,
            cfg.work_factor == 30 || cfg.work_factor == 1,
            cfg.num_file_names >= 0,
            cfg.longest_file_name >= 7,
        decreases perm.ptrs.len() - idx,
    {
        let c: Cell = *ptr_ref(aa, Tracked(perm.cells.tracked_borrow(idx)));
        let tracked name_arr = perm.names.tracked_borrow(idx);
        proof {
            lemma_arr_cstr_props(*name_arr);
        }
        if is_flag(c.name, dashdash, Tracked(name_arr)) {
            break;
        }
        let b0 = rd(c.name, 0, Tracked(name_arr));
        if b0 == b'-' {
            let slen = arr_strlen(c.name, Tracked(name_arr));
            // slen >= 1 because b0 == b'-' != 0; b1 = name[1] is initialized because 1 <= slen.
            let b1 = rd(c.name, 1, Tracked(name_arr));
            if b1 != b'-' {
                let mut j: usize = 1;
                while j < slen
                    invariant
                        1 <= j <= slen,
                        slen as nat == arr_cstr_len(*name_arr),
                        slen < name_arr.n,
                        name_arr.wf(),
                        name_arr.base == c.name,
                        forall|k: int| 0 <= k <= slen ==> #[trigger] name_arr.init(k),
                        cfg.op_mode == OM_Z || cfg.op_mode == OM_UNZ || cfg.op_mode == OM_TEST,
                        cfg.src_mode == SM_I2O || cfg.src_mode == SM_F2O || cfg.src_mode == SM_F2F,
                        0 <= cfg.verbosity <= 5,
                        1 <= cfg.block_size_100k <= 9,
                        cfg.work_factor == 30 || cfg.work_factor == 1,
                        cfg.num_file_names >= 0,
                        cfg.longest_file_name >= 7,
                    decreases slen - j,
                {
                    let ch = rd(c.name, j, Tracked(name_arr));
                    if ch == b'c' {
                        cfg.src_mode = SM_F2O;
                    } else if ch == b'd' {
                        cfg.op_mode = OM_UNZ;
                    } else if ch == b'z' {
                        cfg.op_mode = OM_Z;
                    } else if ch == b'f' {
                        cfg.force_overwrite = true;
                    } else if ch == b't' {
                        cfg.op_mode = OM_TEST;
                    } else if ch == b'k' {
                        cfg.keep_input_files = true;
                    } else if ch == b's' {
                        cfg.small_mode = true;
                    } else if ch == b'q' {
                        cfg.noisy = false;
                    } else if ch == b'1' {
                        cfg.block_size_100k = 1;
                    } else if ch == b'2' {
                        cfg.block_size_100k = 2;
                    } else if ch == b'3' {
                        cfg.block_size_100k = 3;
                    } else if ch == b'4' {
                        cfg.block_size_100k = 4;
                    } else if ch == b'5' {
                        cfg.block_size_100k = 5;
                    } else if ch == b'6' {
                        cfg.block_size_100k = 6;
                    } else if ch == b'7' {
                        cfg.block_size_100k = 7;
                    } else if ch == b'8' {
                        cfg.block_size_100k = 8;
                    } else if ch == b'9' {
                        cfg.block_size_100k = 9;
                    } else if ch == b'V' || ch == b'L' {
                        cfg.show_license = true;
                    } else if ch == b'v' {
                        if cfg.verbosity < 5 {
                            cfg.verbosity = cfg.verbosity + 1;
                        }
                    } else if ch == b'h' {
                        return (cfg, FlagParseOutcome::Help);
                    } else {
                        return (cfg, FlagParseOutcome::BadFlag);
                    }
                    j = j + 1;
                }
            }
        }
        aa = c.link;
        proof {
            idx = idx + 1;
        }
    }

    // Phase 3: Long flags (bzip2.c:1937-1966).
    aa = arg_list;
    proof {
        idx = 0;
    }
    while aa.addr() != 0
        invariant
            perm.valid_list(arg_list),
            cstr_slice_valid(dashdash@),
            cstr_slice_valid(f_stdout@),
            cstr_slice_valid(f_decompress@),
            cstr_slice_valid(f_compress@),
            cstr_slice_valid(f_force@),
            cstr_slice_valid(f_test@),
            cstr_slice_valid(f_keep@),
            cstr_slice_valid(f_small@),
            cstr_slice_valid(f_quiet@),
            cstr_slice_valid(f_version@),
            cstr_slice_valid(f_license@),
            cstr_slice_valid(f_exponential@),
            cstr_slice_valid(f_rep_best@),
            cstr_slice_valid(f_rep_fast@),
            cstr_slice_valid(f_fast@),
            cstr_slice_valid(f_best@),
            cstr_slice_valid(f_verbose@),
            cstr_slice_valid(f_help@),
            0 <= idx <= perm.ptrs.len(),
            idx == perm.ptrs.len() ==> aa@.addr == 0,
            idx < perm.ptrs.len() ==> aa == perm.ptrs[idx],
            cfg.op_mode == OM_Z || cfg.op_mode == OM_UNZ || cfg.op_mode == OM_TEST,
            cfg.src_mode == SM_I2O || cfg.src_mode == SM_F2O || cfg.src_mode == SM_F2F,
            0 <= cfg.verbosity <= 5,
            1 <= cfg.block_size_100k <= 9,
            cfg.work_factor == 30 || cfg.work_factor == 1,
            cfg.num_file_names >= 0,
            cfg.longest_file_name >= 7,
        decreases perm.ptrs.len() - idx,
    {
        let c: Cell = *ptr_ref(aa, Tracked(perm.cells.tracked_borrow(idx)));
        let tracked name_arr = perm.names.tracked_borrow(idx);
        if is_flag(c.name, dashdash, Tracked(name_arr)) {
            break;
        }
        if is_flag(c.name, f_stdout, Tracked(name_arr)) {
            cfg.src_mode = SM_F2O;
        } else if is_flag(c.name, f_decompress, Tracked(name_arr)) {
            cfg.op_mode = OM_UNZ;
        } else if is_flag(c.name, f_compress, Tracked(name_arr)) {
            cfg.op_mode = OM_Z;
        } else if is_flag(c.name, f_force, Tracked(name_arr)) {
            cfg.force_overwrite = true;
        } else if is_flag(c.name, f_test, Tracked(name_arr)) {
            cfg.op_mode = OM_TEST;
        } else if is_flag(c.name, f_keep, Tracked(name_arr)) {
            cfg.keep_input_files = true;
        } else if is_flag(c.name, f_small, Tracked(name_arr)) {
            cfg.small_mode = true;
        } else if is_flag(c.name, f_quiet, Tracked(name_arr)) {
            cfg.noisy = false;
        } else if is_flag(c.name, f_version, Tracked(name_arr))
            || is_flag(c.name, f_license, Tracked(name_arr))
        {
            cfg.show_license = true;
        } else if is_flag(c.name, f_exponential, Tracked(name_arr)) {
            cfg.work_factor = 1;
        } else if is_flag(c.name, f_rep_best, Tracked(name_arr)) {
            cfg.redundant_best = true;
        } else if is_flag(c.name, f_rep_fast, Tracked(name_arr)) {
            cfg.redundant_fast = true;
        } else if is_flag(c.name, f_fast, Tracked(name_arr)) {
            cfg.block_size_100k = 1;
        } else if is_flag(c.name, f_best, Tracked(name_arr)) {
            cfg.block_size_100k = 9;
        } else if is_flag(c.name, f_verbose, Tracked(name_arr)) {
            if cfg.verbosity < 5 {
                cfg.verbosity = cfg.verbosity + 1;
            }
        } else if is_flag(c.name, f_help, Tracked(name_arr)) {
            return (cfg, FlagParseOutcome::Help);
        } else if arr_starts_with(c.name, dashdash, Tracked(name_arr)) {
            return (cfg, FlagParseOutcome::BadFlag);
        }
        aa = c.link;
        proof {
            idx = idx + 1;
        }
    }

    // Phase 4: Post-processing & conflict checks (bzip2.c:1968-1981).
    if cfg.verbosity > 4 {
        cfg.verbosity = 4;
    }
    if cfg.op_mode == OM_Z && cfg.small_mode && cfg.block_size_100k > 2 {
        cfg.block_size_100k = 2;
    }
    if cfg.op_mode == OM_TEST && cfg.src_mode == SM_F2O {
        return (cfg, FlagParseOutcome::ConflictCT);
    }
    if cfg.src_mode == SM_F2O && cfg.num_file_names == 0 {
        cfg.src_mode = SM_I2O;
    }
    if cfg.op_mode != OM_Z {
        cfg.block_size_100k = 0;
    }

    (cfg, FlagParseOutcome::Ok)
}

} // verus!
