// Standalone 100%-Verus bzip2 CLI executable entry point.
// All CLI orchestration inside `verus!` is verified with `--no-cheating` (0 errors).
// Links ONLY verified Verus crates (`verus_cli_util`, `verus_cli_io`, `verus_bzlib_file`,
// `verus_bzlib_comp`, `verus_bzlib_decomp`, `verus_compress`, `verus_decompress`,
// `verus_blocksort`, `verus_huffman`, `verus_common`, `libc_io`, `libc_spec`) + libc.
#![allow(non_snake_case, non_camel_case_types, non_upper_case_globals, unused)]

use libc_io::arr::rd;
use libc_io::c_write_stderr_bytes;
use verus_cli_io::driver::{compress, testf, uncompress};
use verus_cli_io::errors::{license, redundant, setExit, usage};
use verus_cli_io::state::{
    write_stderr_slice, CliState, FILE_NAME_LEN, MAX_FILE_NAME_COPY, OM_TEST, OM_UNZ, OM_Z, SM_I2O,
};
use verus_cli_util::cell::{
    addFlagsFromEnvStr, arr_strlen, freeCellList, is_flag, lemma_arr_cstr_props, snocString, Cell,
    CellListPerm,
};
use verus_cli_util::filename::{
    cstr_len, cstr_len_spec, cstr_slice_valid, lemma_cstr_len_props, lemma_cstr_len_unique,
};
use verus_cli_util::flags::{extract_prog_name_offset, parse_cli_flags, FlagParseOutcome};
use vstd::prelude::*;
use vstd::raw_ptr::ptr_ref;
use vstd::slice::slice_subrange;

verus! {

/// Count the number of nodes in a `Cell` linked list (returns `perm.len()`).
fn count_cells(root: *mut Cell, Tracked(perm): Tracked<&CellListPerm>) -> (n: usize)
    requires
        perm.wf(root),
    ensures
        n < usize::MAX ==> n as nat == perm.len(),
{
    let mut aa: *mut Cell = root;
    let mut count: usize = 0;
    let ghost mut idx: int = 0;
    while aa.addr() != 0
        invariant
            perm.wf(root),
            0 <= idx <= perm.ptrs.len(),
            idx == perm.ptrs.len() ==> aa@.addr == 0,
            idx < perm.ptrs.len() ==> aa == perm.ptrs[idx],
            count as int == idx,
        decreases perm.ptrs.len() - idx,
    {
        if count == usize::MAX {
            return usize::MAX;
        }
        let c: Cell = *ptr_ref(aa, Tracked(perm.cells.tracked_borrow(idx)));
        aa = c.link;
        count = count + 1;
        proof {
            idx = idx + 1;
        }
    }
    count
}

/// Set `st.progName` and `st.progName_len` from a slice (truncating if > MAX_FILE_NAME_COPY).
fn set_prog_name(st: &mut CliState, name: &[u8])
    requires
        old(st).wf(),
    ensures
        final(st).wf(),
{
    let len = if name.len() <= MAX_FILE_NAME_COPY {
        name.len()
    } else {
        MAX_FILE_NAME_COPY
    };
    let mut buf: [u8; 1034] = [0u8; 1034];
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len <= MAX_FILE_NAME_COPY,
            len <= name.len(),
        decreases len - i,
    {
        buf[i] = name[i];
        i = i + 1;
    }
    buf[len] = 0u8;
    st.progName = buf;
    st.progName_len = len;
}

/// Copy a NUL-terminated `Arr<u8>` string (without the NUL byte) into a `Vec<u8>`.
fn copy_arr_to_vec(p: *mut u8, slen: usize, Tracked(a): Tracked<&libc_io::arr::Arr<u8>>) -> (v: Vec<u8>)
    requires
        a.wf(),
        a.base == p,
        slen < a.n,
        forall|k: int| 0 <= k < slen ==> #[trigger] a.init(k),
    ensures
        v.len() == slen,
{
    let mut v: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < slen
        invariant
            0 <= i <= slen,
            slen < a.n,
            a.wf(),
            a.base == p,
            forall|k: int| 0 <= k < slen ==> #[trigger] a.init(k),
            v.len() == i,
        decreases slen - i,
    {
        let b = rd(p, i, Tracked(a));
        v.push(b);
        i = i + 1;
    }
    v
}

/// Verified entry point for the bzip2 CLI.
/// `prog_name_really`, `bzip2_env`, `bzip_env`, and each entry of `args` must be
/// NUL-terminated byte slices (`cstr_slice_valid`).
pub fn run_bzip2(
    prog_name_really: &[u8],
    bzip2_env: Option<&[u8]>,
    bzip_env: Option<&[u8]>,
    args: &Vec<Vec<u8>>,
) -> (exit_code: i32)
    requires
        cstr_slice_valid(prog_name_really@),
        bzip2_env.is_some() ==> cstr_slice_valid(bzip2_env.unwrap()@),
        bzip_env.is_some() ==> cstr_slice_valid(bzip_env.unwrap()@),
        forall|i: int| 0 <= i < args.len() ==> {
            &&& cstr_slice_valid((#[trigger] args[i])@)
            &&& cstr_len_spec(args[i]@) + 5 <= isize::MAX as usize
        },
{
    proof {
        lemma_cstr_len_props(prog_name_really@);
    }
    let full_len = cstr_len(prog_name_really);
    let off = extract_prog_name_offset(prog_name_really);
    let prog_name_cstr = slice_subrange(prog_name_really, off, prog_name_really.len());
    proof {
        let z = cstr_len_spec(prog_name_really@);
        assert(prog_name_cstr@[(z - off) as int] == 0u8);
        assert(cstr_slice_valid(prog_name_cstr@));
        lemma_cstr_len_props(prog_name_cstr@);
    }
    let pn_len = cstr_len(prog_name_cstr);
    let prog_name_bytes = slice_subrange(prog_name_cstr, 0, pn_len);
    let full_prog_bytes = slice_subrange(prog_name_really, 0, full_len);

    let mut st = CliState::new();
    set_prog_name(&mut st, prog_name_bytes);

    // Build linked list of arguments: BZIP2 env, BZIP env, then argv[1..].
    let mut arg_list: *mut Cell = core::ptr::null_mut();
    let tracked mut perm: CellListPerm = CellListPerm::empty();

    match bzip2_env {
        Some(ev) => {
            arg_list = addFlagsFromEnvStr(arg_list, ev, Tracked(&mut perm));
        }
        None => {}
    }
    match bzip_env {
        Some(ev) => {
            arg_list = addFlagsFromEnvStr(arg_list, ev, Tracked(&mut perm));
        }
        None => {}
    }

    let mut ai: usize = 0;
    while ai < args.len()
        invariant
            perm.wf(arg_list),
            0 <= ai <= args.len(),
            forall|i: int| 0 <= i < args.len() ==> {
                &&& cstr_slice_valid((#[trigger] args[i])@)
                &&& cstr_len_spec(args[i]@) + 5 <= isize::MAX as usize
            },
        decreases args.len() - ai,
    {
        arg_list = snocString(arg_list, args[ai].as_slice(), Tracked(&mut perm));
        ai = ai + 1;
    }

    let n_cells = count_cells(arg_list, Tracked(&perm));
    if n_cells > i32::MAX as usize {
        freeCellList(arg_list, Tracked(perm));
        write_stderr_slice(&st.progName, st.progName_len);
        c_write_stderr_bytes(b": too many arguments.\n");
        return 1;
    }

    let (cfg, outcome) = parse_cli_flags(arg_list, prog_name_cstr, Tracked(&perm));

    match outcome {
        FlagParseOutcome::Help => {
            usage(full_prog_bytes);
            freeCellList(arg_list, Tracked(perm));
            return 0;
        }
        FlagParseOutcome::BadFlag => {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": Bad flag\n");
            usage(full_prog_bytes);
            freeCellList(arg_list, Tracked(perm));
            return 1;
        }
        FlagParseOutcome::ConflictCT => {
            write_stderr_slice(&st.progName, st.progName_len);
            c_write_stderr_bytes(b": -c and -t cannot be used together.\n");
            freeCellList(arg_list, Tracked(perm));
            return 1;
        }
        FlagParseOutcome::Ok => {}
    }

    if cfg.redundant_best {
        redundant(&st, b"--repetitive-best");
    }
    if cfg.redundant_fast {
        redundant(&st, b"--repetitive-fast");
    }
    if cfg.show_license {
        license();
        freeCellList(arg_list, Tracked(perm));
        return 0;
    }

    st.opMode = cfg.op_mode;
    st.srcMode = cfg.src_mode;
    st.verbosity = cfg.verbosity;
    st.blockSize100k = cfg.block_size_100k;
    st.workFactor = cfg.work_factor;
    st.keepInputFiles = cfg.keep_input_files;
    st.smallMode = cfg.small_mode;
    st.forceOverwrite = cfg.force_overwrite;
    st.noisy = cfg.noisy;
    st.numFileNames = cfg.num_file_names;
    st.longestFileName = cfg.longest_file_name;

    if st.srcMode == SM_I2O {
        if st.opMode == OM_Z {
            compress(&mut st, None);
        } else if st.opMode == OM_UNZ {
            uncompress(&mut st, None);
        } else {
            testf(&mut st, None);
        }
    } else {
        let dashdash: &[u8] = &[b'-', b'-', 0u8];
        proof {
            lemma_cstr_len_unique(dashdash@, 2);
        }
        let mut decode: bool = true;
        let mut aa: *mut Cell = arg_list;
        let ghost mut idx: int = 0;
        while aa.addr() != 0
            invariant
                st.wf(),
                perm.wf(arg_list),
                cstr_slice_valid(dashdash@),
                0 <= idx <= perm.ptrs.len(),
                idx == perm.ptrs.len() ==> aa@.addr == 0,
                idx < perm.ptrs.len() ==> aa == perm.ptrs[idx],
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
                    let slen = arr_strlen(c.name, Tracked(name_arr));
                    let name_vec = copy_arr_to_vec(c.name, slen, Tracked(name_arr));
                    if st.numFilesProcessed < i32::MAX {
                        st.numFilesProcessed = st.numFilesProcessed + 1;
                    }
                    if st.opMode == OM_Z {
                        compress(&mut st, Some(name_vec.as_slice()));
                    } else if st.opMode == OM_UNZ {
                        uncompress(&mut st, Some(name_vec.as_slice()));
                    } else {
                        testf(&mut st, Some(name_vec.as_slice()));
                    }
                }
            }
            aa = c.link;
            proof {
                idx = idx + 1;
            }
        }
    }

    freeCellList(arg_list, Tracked(perm));

    if st.opMode == OM_TEST && st.testFailsExist {
        if st.noisy {
            c_write_stderr_bytes(
                b"\nYou can use the `bzip2recover' program to attempt to recover\n\
                  data from undamaged sections of corrupted files.\n\n",
            );
        }
        setExit(&mut st, 2);
    }
    if st.opMode == OM_UNZ && st.unzFailsExist {
        setExit(&mut st, 2);
    }

    st.exitValue
}

} // verus!

// ===========================================================================
// TRUSTED OS boundary (outside verus!): reads argv / BZIP2 / BZIP and calls
// verified `run_bzip2`.
// ===========================================================================

fn os_bytes_to_cstr(mut bytes: Vec<u8>) -> Vec<u8> {
    if let Some(pos) = bytes.iter().position(|&b| b == 0) {
        bytes.truncate(pos);
    }
    bytes.push(0u8);
    bytes
}

fn main() {
    use std::os::unix::ffi::OsStrExt;

    let mut raw_args = std::env::args_os();
    let prog_name_really: Vec<u8> = match raw_args.next() {
        Some(a) => os_bytes_to_cstr(a.as_bytes().to_vec()),
        None => b"bzip2\0".to_vec(),
    };

    let bzip2_env: Option<Vec<u8>> = std::env::var_os("BZIP2")
        .map(|v| os_bytes_to_cstr(v.as_bytes().to_vec()));
    let bzip_env: Option<Vec<u8>> = std::env::var_os("BZIP")
        .map(|v| os_bytes_to_cstr(v.as_bytes().to_vec()));

    let args: Vec<Vec<u8>> = raw_args
        .map(|a| os_bytes_to_cstr(a.as_bytes().to_vec()))
        .collect();

    let ec = run_bzip2(
        prog_name_really.as_slice(),
        bzip2_env.as_deref(),
        bzip_env.as_deref(),
        &args,
    );
    std::process::exit(ec);
}
