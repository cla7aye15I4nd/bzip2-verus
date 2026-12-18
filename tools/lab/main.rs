//! Repository-level verifier, differential runner and deterministic mutator.
mod build;
mod corpus;
mod diff;
mod fuzz;
mod modules;
mod native;
mod permissions;
mod regressions;

use anyhow::{Context, Result};
use clap::{Parser, Subcommand, ValueEnum};
use diff::Target;
use modules::{Cases, Module};
use native::Mode;
use std::{fs, path::PathBuf, time::Duration};

#[derive(Parser)]
#[command(
    bin_name = "cargo lab",
    about = "Build and compare the bzip2 C and Verus implementations"
)]
struct Lab {
    #[command(subcommand)]
    command: Action,
}

#[derive(Subcommand)]
enum Action {
    /// Verify every crate from scratch and build the two release CLIs.
    Verify,
    /// Run all or one of the nine module differential suites.
    Diff {
        #[arg(value_enum)]
        module: Option<Module>,
        /// Also compare Clang ASan/UBSan and checked Rust builds.
        #[arg(long)]
        sanitizers: bool,
        #[command(flatten)]
        cases: Cases,
    },
    /// Exercise both CLIs, the checked-in corpus and recovery regressions.
    E2e,
    /// Verify permission clients and run leak and fdopen fault-injection tests.
    Permissions,
    /// Mutate the corpus and compare C with Verus in isolated processes.
    Fuzz(fuzz::Fuzz),
    /// Repeat a single differential case from its exact input bytes.
    Replay {
        #[arg(value_enum)]
        target: Target,
        input: PathBuf,
        #[arg(long, default_value_t = 5000, value_parser = clap::value_parser!(u64).range(1..))]
        timeout_ms: u64,
    },
    /// Collect branch coverage for the reference Huffman functions.
    Coverage(Cases),
    /// Verify, compare all modules in both profiles, run CLI tests and fuzz.
    All {
        #[command(flatten)]
        cases: Cases,
        #[command(flatten)]
        fuzz: fuzz::Fuzz,
    },
}

fn modules(selected: &[Module], cases: &Cases, sanitize: bool) -> Result<()> {
    let modes = if sanitize {
        &[Mode::Release, Mode::Sanitized][..]
    } else {
        &[Mode::Release][..]
    };
    let names: Vec<_> = selected
        .iter()
        .map(|m| format!("verus_{}", m.name()))
        .collect();
    let targets: Vec<_> = names.iter().map(String::as_str).collect();
    for mode in modes {
        build::verify(mode.profile(), &targets, false)?;
    }
    if selected.contains(&Module::CliIo) {
        native::reference()?;
    }
    for &m in selected {
        modules::run(m, cases, modes)
            .with_context(|| format!("{} differential suite", m.name()))?;
    }
    Ok(())
}

fn prepare_cli(force: bool) -> Result<()> {
    build::verify("release", build::BINS, force)?;
    native::reference()?;
    native::recover(true)
}

fn prepare_fuzz(target: Option<Target>) -> Result<()> {
    match target {
        Some(Target::Decoder) => build::verify("release", &["verus_decompress"], false)?,
        Some(Target::Recover) => {
            build::verify("release", &["bzip2recover_verus"], false)?;
            native::recover(false)?;
        }
        Some(_) => {
            build::verify("release", &["bzip2_verus"], false)?;
            native::reference()?;
        }
        None => {
            build::verify("release", build::BINS, false)?;
            native::reference()?;
            native::recover(false)?;
        }
    }
    if target.is_none() || target == Some(Target::Decoder) {
        prepare_decoder()?;
    }
    Ok(())
}

fn prepare_decoder() -> Result<()> {
    for c_only in [true, false] {
        native::probe(Module::Decompress, Mode::Release, c_only)?;
    }
    Ok(())
}

fn e2e() -> Result<()> {
    regressions::cli()?;
    regressions::corpus()?;
    regressions::recovery()
}

fn main() -> Result<()> {
    let mut opt = Lab::parse();
    if let Action::Replay { input, .. } = &mut opt.command {
        *input =
            fs::canonicalize(&*input).with_context(|| format!("reading {}", input.display()))?;
    }
    std::env::set_current_dir(env!("CARGO_MANIFEST_DIR"))?;
    fs::create_dir_all(native::ROOT)?;
    let lock = fs::File::create("build/lab/lock")?;
    lock.try_lock()
        .context("another cargo lab command is using build/lab")?;
    if !matches!(opt.command, Action::Verify) {
        native::prepare()?;
    }
    match opt.command {
        Action::Verify => build::verify("release", build::BINS, true)?,
        Action::Diff {
            module,
            sanitizers,
            cases,
        } => {
            modules(
                module
                    .as_ref()
                    .map(std::slice::from_ref)
                    .unwrap_or(Module::value_variants()),
                &cases,
                sanitizers,
            )?;
        }
        Action::Coverage(cases) => {
            build::verify("release", &["verus_huffman"], false)?;
            modules::coverage(&cases)?;
        }
        Action::All { cases, fuzz } => {
            prepare_cli(true)?;
            permissions::contracts()?;
            permissions::runtime()?;
            e2e()?;
            modules(Module::value_variants(), &cases, true)?;
            // The module suite has already built both decoder probes.
            fuzz::run(fuzz)?;
        }
        Action::E2e => {
            prepare_cli(false)?;
            e2e()?;
        }
        Action::Permissions => {
            build::verify("release", build::BINS, false)?;
            native::reference()?;
            permissions::contracts()?;
            permissions::runtime()?;
        }
        Action::Fuzz(opts) => {
            prepare_fuzz(opts.target)?;
            fuzz::run(opts)?;
        }
        Action::Replay {
            target,
            input,
            timeout_ms,
        } => {
            let bytes = fs::read(&input).with_context(|| format!("reading {}", input.display()))?;
            prepare_fuzz(Some(target))?;
            diff::check(
                target,
                &bytes,
                &input.display().to_string(),
                Duration::from_millis(timeout_ms),
            )?;
        }
    }
    eprintln!("passed");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use clap::CommandFactory;

    #[test]
    fn command_line_contract() {
        Lab::command().debug_assert();
        for target in Target::value_variants() {
            let name = target.name();
            Lab::try_parse_from(["lab", "replay", &name, "input"]).unwrap();
            Lab::try_parse_from(["lab", "fuzz", &name]).unwrap();
        }
        for option in ["--timeout-ms", "--iterations", "--max-len"] {
            assert!(Lab::try_parse_from(["lab", "fuzz", option, "0"]).is_err());
        }
    }
}
