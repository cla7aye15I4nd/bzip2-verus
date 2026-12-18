//! Compile the pinned, patched C reference and the ABI probes.
use crate::modules::Module;
use anyhow::{Context, Result, ensure};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

pub const ROOT: &str = "build/lab";
pub const SRC: &str = "build/lab/src";
pub const REFERENCE: &str = "build/lab/bzip2_c";
pub const RECOVER: &str = "build/lab/bzip2recover_c";
pub const RECOVER_SAN: &str = "build/lab/bzip2recover_san";
const LIB: &[&str] = &[
    "huffman",
    "blocksort",
    "compress",
    "decompress",
    "bzlib",
    "crctable",
    "randtable",
];

pub fn run(cmd: &mut Command) -> Result<()> {
    let out = cmd.output().with_context(|| format!("starting {cmd:?}"))?;
    ensure!(
        out.status.success(),
        "{cmd:?} exited {}\n{}{}",
        out.status,
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(())
}

pub fn files(dir: &str) -> Result<Vec<PathBuf>> {
    let mut entries = vec![];
    for item in fs::read_dir(dir).with_context(|| format!("reading {dir}"))? {
        let file = item?.path();
        if file.is_file() {
            entries.push(file);
        }
    }
    entries.sort();
    ensure!(!entries.is_empty(), "empty input directory {dir}");
    Ok(entries)
}

pub fn prepare() -> Result<()> {
    fs::create_dir_all(ROOT)?;
    // Read the gitlink, never copy local edits or previously patched sources.
    ensure!(
        Path::new("bzip2/.git").exists(),
        "initialize the bzip2 submodule with git submodule update --init"
    );
    let gitlink = Command::new("git")
        .args(["rev-parse", "HEAD:bzip2"])
        .output()?;
    ensure!(gitlink.status.success(), "cannot read bzip2 gitlink");
    let revision = std::str::from_utf8(&gitlink.stdout)?.trim();
    let temp = tempfile::tempdir_in(ROOT)?;
    let tar = temp.path().join("source.tar");
    run(Command::new("git")
        .args(["-C", "bzip2", "archive", revision, "-o"])
        .arg(env::current_dir()?.join(&tar)))?;
    run(Command::new("tar")
        .arg("-xf")
        .arg(&tar)
        .arg("-C")
        .arg(temp.path()))?;
    fs::remove_file(tar)?;
    for path in files("patches")? {
        if path.extension().is_some_and(|s| s == "patch") {
            run(Command::new("patch")
                .args(["--batch", "--fuzz=0", "-p1", "-d"])
                .arg(temp.path())
                .stdin(fs::File::open(&path)?))
            .with_context(|| format!("applying {}", path.display()))?;
        }
    }
    if Path::new(SRC).exists() {
        fs::remove_dir_all(SRC)?;
    }
    fs::rename(temp.path(), SRC)?;
    Ok(())
}

#[derive(Copy, Clone, PartialEq)]
pub enum Mode {
    Release,
    Sanitized,
    Coverage,
}
impl Mode {
    pub fn profile(self) -> &'static str {
        match self {
            Self::Sanitized => "checked",
            _ => "release",
        }
    }
    pub fn label(self) -> &'static str {
        match self {
            Self::Sanitized => "asan",
            Self::Coverage => "cov",
            Self::Release => "opt",
        }
    }
    fn compiler(self) -> Command {
        let mut cc = match self {
            Self::Release => Command::new("gcc"),
            _ => Command::new(env::var_os("CLANG").unwrap_or_else(|| "clang-21".into())),
        };
        cc.args([
            "-std=gnu99",
            "-D_GNU_SOURCE",
            "-D_FILE_OFFSET_BITS=64",
            "-I",
            SRC,
        ]);
        match self {
            Self::Release => cc.arg("-O2"),
            Self::Sanitized => cc.args([
                "-g",
                "-O1",
                "-fsanitize=address,undefined",
                "-fno-sanitize-recover=all",
                "-fno-omit-frame-pointer",
            ]),
            Self::Coverage => cc.args(["-O0", "-fprofile-instr-generate", "-fcoverage-mapping"]),
        };
        cc
    }
}

fn library(cc: &mut Command, exclude: &str) {
    for part in LIB {
        if *part != exclude {
            cc.arg(format!("{SRC}/{part}.c"));
        }
    }
}

pub fn reference() -> Result<()> {
    let mut cc = Mode::Release.compiler();
    library(&mut cc, "");
    run(cc.arg(format!("{SRC}/bzip2.c")).args(["-o", REFERENCE]))
}

pub fn recover(sanitize: bool) -> Result<()> {
    for (mode, bin) in [(Mode::Release, RECOVER), (Mode::Sanitized, RECOVER_SAN)] {
        if mode == Mode::Sanitized && !sanitize {
            continue;
        }
        run(mode
            .compiler()
            .arg(format!("{SRC}/bzip2recover.c"))
            .args(["-o", bin]))?;
    }
    Ok(())
}

pub fn probe_path(module: Module, mode: Mode, c_only: bool) -> PathBuf {
    let name = module.name();
    PathBuf::from(format!(
        "{ROOT}/{name}-{}-{}",
        mode.label(),
        if c_only { "c" } else { "diff" }
    ))
}

pub fn probe(module: Module, mode: Mode, c_only: bool) -> Result<PathBuf> {
    use Module::*;
    let name = module.name();
    let bin = probe_path(module, mode, c_only);
    let mut cc = mode.compiler();
    if mode == Mode::Sanitized && module != CliUtil {
        cc.arg("-DBZ_DEBUG");
    }
    let harness = match module {
        Decompress | BzlibDecomp => "difftest",
        _ => "diff",
    };
    cc.arg(format!("tests/{name}/{harness}.c"));
    if module == Huffman {
        cc.arg("tests/huffman/count.c");
    }
    // The first three probes include one C file to access its static functions.
    // For the decoder trace, swap the C symbol for the verified export.
    let exclude = match module {
        Huffman | Blocksort | Compress => name,
        Decompress if !c_only => "decompress",
        BzlibDecomp | BzlibFile | CliIo => {
            cc.arg("-DBZ2_decompress=c_BZ2_decompress");
            ""
        }
        _ => "",
    };
    library(&mut cc, exclude);
    if !c_only {
        cc.arg(format!("{ROOT}/{}/libverus_{name}.a", mode.profile()));
    }
    run(cc.args(["-lpthread", "-ldl", "-lm", "-o"]).arg(&bin))?;
    Ok(bin)
}
