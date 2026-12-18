//! File-backed process isolation keeps untrusted decoder output out of pipes.
//! Both the corpus and the mutator use the same comparison and replay path.
use crate::{
    modules::Module,
    native::{self, Mode, RECOVER, REFERENCE, ROOT},
};
use anyhow::{Context, Result, bail, ensure};
use clap::ValueEnum;
use std::{
    collections::BTreeMap,
    fs,
    io::{BufRead, BufReader},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    time::Duration,
};
use wait_timeout::ChildExt;

pub const CLI: &str = "build/lab/release/bzip2_verus";
pub const RECOVERY: &str = "build/lab/release/bzip2recover_verus";
#[derive(Clone, Copy, Debug, ValueEnum, PartialEq)]
pub enum Target {
    Compress,
    Decompress,
    Small,
    Test,
    Recover,
    /// Internal decoder state traces with the five-byte harness prefix.
    Decoder,
}
impl Target {
    pub fn name(self) -> String {
        self.to_possible_value().unwrap().get_name().to_owned()
    }
    fn flag(self) -> Option<&'static str> {
        match self {
            Self::Compress => Some("-c"),
            Self::Decompress => Some("-dc"),
            Self::Small => Some("-dsc"),
            Self::Test => Some("-t"),
            Self::Recover | Self::Decoder => None,
        }
    }
}

pub fn command(bin: impl AsRef<Path>, dir: &Path) -> Result<Command> {
    let bin = bin.as_ref();
    let mut cmd =
        Command::new(fs::canonicalize(bin).with_context(|| format!("finding {}", bin.display()))?);
    cmd.current_dir(dir)
        .env_remove("BZIP")
        .env_remove("BZIP2")
        .env("LC_ALL", "C")
        .stdin(Stdio::null());
    Ok(cmd)
}

pub fn files(dir: &Path) -> Result<BTreeMap<PathBuf, Vec<u8>>> {
    fn collect(root: &Path, dir: &Path, map: &mut BTreeMap<PathBuf, Vec<u8>>) -> Result<()> {
        for item in fs::read_dir(dir)? {
            let item = item?;
            let path = item.path();
            if item.file_type()?.is_dir() {
                collect(root, &path, map)?;
            } else {
                ensure!(
                    item.file_type()?.is_file(),
                    "unexpected file type: {}",
                    path.display()
                );
                map.insert(path.strip_prefix(root)?.to_owned(), fs::read(path)?);
            }
        }
        Ok(())
    }
    let mut map = BTreeMap::new();
    collect(dir, dir, &mut map)?;
    Ok(map)
}

fn execute(dir: &Path, side: &str, bin: &Path, target: Target, timeout: Duration) -> Result<i32> {
    let work = dir.join(side);
    fs::create_dir(&work)?;
    let mut cmd = command(bin, &work)?;
    let filename = if target == Target::Compress {
        "input.raw"
    } else {
        "input.bz2"
    };
    if let Some(flag) = target.flag() {
        cmd.arg(flag);
    }
    fs::copy(dir.join("input"), work.join(filename))?;
    capture(cmd.arg(filename), dir, side, timeout)
}

fn capture(cmd: &mut Command, dir: &Path, side: &str, timeout: Duration) -> Result<i32> {
    let mut child = cmd
        .stdout(fs::File::create(dir.join(format!("{side}.stdout")))?)
        .stderr(fs::File::create(dir.join(format!("{side}.stderr")))?)
        .spawn()?;
    let status = match child.wait_timeout(timeout) {
        Ok(Some(status)) => status,
        result => {
            let _ = child.kill();
            child.wait()?;
            result?;
            fs::write(dir.join(format!("{side}.status")), "timeout")?;
            bail!("{side} timed out after {timeout:?}");
        }
    };
    fs::write(dir.join(format!("{side}.status")), status.to_string())?;
    let code = status
        .code()
        .with_context(|| format!("{side} crashed: {status}"))?;
    ensure!(code <= 2, "{side} unexpected exit {code}");
    Ok(code)
}

fn compare(dir: &Path, target: Target, timeout: Duration) -> Result<()> {
    let (reference, translated) = match target {
        Target::Recover => (RECOVER.into(), RECOVERY.into()),
        Target::Decoder => (
            native::probe_path(Module::Decompress, Mode::Release, true),
            native::probe_path(Module::Decompress, Mode::Release, false),
        ),
        _ => (REFERENCE.into(), CLI.into()),
    };
    let c = execute(dir, "c", &reference, target, timeout)?;
    let v = execute(dir, "verus", &translated, target, timeout)?;
    ensure!(c == v, "exit mismatch (C {c}, Verus {v})");
    ensure!(
        !matches!(target, Target::Compress | Target::Decoder) || c == 0,
        "both processes failed with code {c}"
    );
    compare_bytes(&dir.join("c.stdout"), &dir.join("verus.stdout"))?;
    ensure!(
        files(&dir.join("c"))? == files(&dir.join("verus"))?,
        "file names or contents differ"
    );
    if target == Target::Compress {
        let mut cmd = command(CLI, &dir.join("verus"))?;
        cmd.args(["-dc", "../verus.stdout"]);
        ensure!(
            capture(&mut cmd, dir, "roundtrip", timeout)? == 0,
            "round trip failed"
        );
        compare_bytes(&dir.join("input"), &dir.join("roundtrip.stdout"))
            .context("round trip failed")?;
    }
    Ok(())
}

pub fn compare_bytes(a: &Path, b: &Path) -> Result<()> {
    let mut left = BufReader::new(fs::File::open(a)?);
    let mut right = BufReader::new(fs::File::open(b)?);
    let mut offset = 0;
    loop {
        let (x, y) = (left.fill_buf()?, right.fill_buf()?);
        let n = x.len().min(y.len());
        if x[..n] != y[..n] || (n == 0 && x.len() != y.len()) {
            let index = x.iter().zip(y).position(|(a, b)| a != b).unwrap_or(0);
            bail!(
                "mismatch at byte {}: {} vs {}",
                offset + index,
                a.display(),
                b.display()
            );
        }
        if n == 0 {
            return Ok(());
        }
        left.consume(n);
        right.consume(n);
        offset += n;
    }
}

/// Retain both work directories and diagnostics on any failure.
pub fn check(target: Target, input: &[u8], label: &str, timeout: Duration) -> Result<()> {
    let failures = Path::new(ROOT).join("failures");
    fs::create_dir_all(&failures)?;
    let dir = tempfile::Builder::new()
        .prefix(&format!("{}-", target.name()))
        .tempdir_in(failures)?;
    fs::write(dir.path().join("input"), input)?;
    if let Err(err) = compare(dir.path(), target, timeout) {
        let path = dir.keep();
        let replay = format!(
            "cargo lab replay {} {}/input --timeout-ms {}",
            target.name(),
            path.display(),
            timeout.as_millis()
        );
        let msg = format!("{label}: {err:#}\n{replay}");
        fs::write(path.join("failure.txt"), &msg)?;
        bail!("{msg}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn comparison_handles_buffer_boundaries_and_trailing_bytes() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let a = dir.path().join("a");
        let b = dir.path().join("b");
        let mut bytes = vec![0; 20001];
        fs::write(&a, &bytes)?;
        fs::write(&b, &bytes)?;
        compare_bytes(&a, &b)?;
        bytes[20000] = 1;
        for len in [20000, 20001] {
            fs::write(&b, &bytes[..len])?;
            for (x, y) in [(&a, &b), (&b, &a)] {
                let err = compare_bytes(x, y).unwrap_err();
                assert!(err.to_string().contains("byte 20000"));
            }
        }
        Ok(())
    }

    #[test]
    fn timeout_records_the_failing_side() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let result = capture(
            Command::new("sleep").arg("2"),
            dir.path(),
            "probe",
            Duration::from_millis(10),
        );
        assert!(result.unwrap_err().to_string().contains("timed out"));
        assert_eq!(
            fs::read_to_string(dir.path().join("probe.status"))?,
            "timeout"
        );
        Ok(())
    }
}
