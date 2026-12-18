use crate::corpus;
use crate::native::{self, Mode, REFERENCE, ROOT};
use anyhow::{Result, ensure};
use clap::ValueEnum;
use std::{fs, path::PathBuf, process::Command};

#[derive(Clone, Copy, PartialEq, Debug, ValueEnum)]
#[value(rename_all = "snake_case")]
pub enum Module {
    Huffman,
    Blocksort,
    Compress,
    Decompress,
    BzlibComp,
    BzlibDecomp,
    BzlibFile,
    CliUtil,
    CliIo,
}

impl Module {
    pub fn name(self) -> &'static str {
        match self {
            Self::Huffman => "huffman",
            Self::Blocksort => "blocksort",
            Self::Compress => "compress",
            Self::Decompress => "decompress",
            Self::BzlibComp => "bzlib_comp",
            Self::BzlibDecomp => "bzlib_decomp",
            Self::BzlibFile => "bzlib_file",
            Self::CliUtil => "cli_util",
            Self::CliIo => "cli_io",
        }
    }
}

#[derive(clap::Args)]
pub struct Cases {
    /// Number of generated Huffman tables.
    #[arg(long, default_value_t = 200000)]
    pub generated: u32,
    /// Random fixed-point trials per Huffman alphabet size above 20.
    #[arg(long, default_value_t = 2000)]
    pub fixed: u32,
}

pub fn run(module: Module, cases: &Cases, modes: &[Mode]) -> Result<()> {
    use Module::*;
    let name = module.name();
    let c = native::files(corpus::RAW)?;
    let mut d = native::files(corpus::DECODER)?;
    let payloads = tempfile::tempdir_in(ROOT)?;
    if matches!(module, BzlibFile | CliIo) {
        let mut extra = vec![];
        for path in &d {
            if let Some(payload) = corpus::payload(&fs::read(path)?) {
                let out = payloads.path().join(path.file_name().unwrap());
                fs::write(&out, payload)?;
                extra.push(out);
            }
        }
        d.extend(extra);
    }
    let stages: &[&str] = if module == Huffman {
        &["corpus", "decomp", "gen", "fix"]
    } else {
        &["corpus"]
    };
    for &mode in modes {
        for &c_only in if module == Decompress {
            &[true, false][..]
        } else {
            &[false][..]
        } {
            let bin = native::probe(module, mode, c_only)?;
            for &stage in stages {
                let log = PathBuf::from(format!("{}-{stage}.txt", bin.display()));
                let mut cmd = Command::new(&bin);
                cmd.env_remove("BZIP")
                    .env_remove("BZIP2")
                    .env("LC_ALL", "C");
                if mode == Mode::Sanitized {
                    cmd.env("ASAN_OPTIONS", "detect_leaks=1");
                }
                let scratch;
                match module {
                    Huffman => match stage {
                        "corpus" => cmd.args(["-v", stage]).args(&c),
                        "decomp" => cmd.args(["-v", stage]).args(&d),
                        "gen" => cmd.args(["-v", stage, &cases.generated.to_string(), "1"]),
                        _ => cmd.args([stage, &cases.fixed.to_string(), "1"]),
                    },
                    Blocksort => cmd.arg(stage).args(&c),
                    Compress => cmd.arg("-v").args(&c),
                    Decompress | BzlibDecomp => cmd.args(&d),
                    BzlibComp => cmd.args(&c),
                    BzlibFile | CliIo => {
                        if module == CliIo {
                            scratch = tempfile::tempdir_in(ROOT)?;
                            cmd.arg(REFERENCE).arg(scratch.path()).arg(native::SRC);
                        }
                        cmd.arg("--c").args(&c).arg("--d").args(&d)
                    }
                    CliUtil => &mut cmd,
                };
                if mode == Mode::Coverage {
                    cmd.env("LLVM_PROFILE_FILE", format!("{ROOT}/{stage}.profraw"));
                }
                eprintln!("[{}] {stage}", bin.display());
                cmd.stdout(fs::File::create(&log)?);
                let out = cmd.output()?;
                let err = String::from_utf8_lossy(&out.stderr);
                ensure!(
                    out.status.success()
                        && !err.contains("Sanitizer:")
                        && !err.contains("runtime error:"),
                    "{} failed ({}), see {}\n{}",
                    bin.display(),
                    out.status,
                    log.display(),
                    err
                );
                if module == Decompress
                    || (mode == Mode::Sanitized && matches!(module, Huffman | Blocksort | Compress))
                {
                    let baseline = if module == Decompress { "c" } else { "diff" };
                    let expected =
                        PathBuf::from(format!("{ROOT}/{name}-opt-{baseline}-{stage}.txt"));
                    if log != expected {
                        crate::diff::compare_bytes(&expected, &log)?;
                    }
                }
            }
        }
    }
    Ok(())
}

pub fn coverage(cases: &Cases) -> Result<()> {
    run(Module::Huffman, cases, &[Mode::Coverage])?;
    let data = format!("{ROOT}/coverage.profdata");
    let mut merge = Command::new(
        std::env::var_os("LLVM_PROFDATA").unwrap_or_else(|| "llvm-profdata-21".into()),
    );
    merge.args(["merge", "-o", &data]);
    for stage in ["corpus", "decomp", "gen", "fix"] {
        merge.arg(format!("{ROOT}/{stage}.profraw"));
    }
    native::run(&mut merge)?;
    let tool = std::env::var_os("LLVM_COV").unwrap_or_else(|| "llvm-cov-21".into());
    let bin = format!("{ROOT}/huffman-cov-diff");
    let profile = format!("-instr-profile={data}");
    let status = Command::new(&tool)
        .args([
            "report",
            &bin,
            &profile,
            "--show-branch-summary",
            "--show-functions",
            &format!("{}/huffman.c", native::SRC),
        ])
        .status()?;
    ensure!(status.success(), "llvm-cov report failed");
    let out = format!("{ROOT}/coverage.txt");
    native::run(
        Command::new(tool)
            .args([
                "show",
                &bin,
                &profile,
                "--show-branches=count",
                "--show-expansions",
                "--name-regex=C_hb(MakeCodeLengths|AssignCodes|CreateDecodeTables)",
            ])
            .stdout(fs::File::create(&out)?),
    )?;
    eprintln!("Huffman coverage: {out}");
    Ok(())
}
