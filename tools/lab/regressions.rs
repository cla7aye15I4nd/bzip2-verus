//! Integration cases that need specific argv, file layouts or multiple invocations.
use crate::{
    corpus,
    diff::{self, CLI, RECOVERY, Target, command},
    native::{self, RECOVER, RECOVER_SAN, REFERENCE},
};
use anyhow::{Context, Result, ensure};
use sha2::{Digest, Sha256};
use std::{fs, os::unix::process::CommandExt, path::Path, process::Command, time::Duration};

pub fn success(cmd: &mut Command) -> Result<Vec<u8>> {
    let out = cmd.output()?;
    ensure!(
        out.status.success() && !String::from_utf8_lossy(&out.stderr).contains("Sanitizer:"),
        "{cmd:?} exited {}\n{}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(out.stdout)
}

pub fn corpus() -> Result<()> {
    let timeout = Duration::from_secs(10);
    for (dir, targets) in [
        (corpus::RAW, &[Target::Compress][..]),
        (
            corpus::DECODER,
            &[Target::Decompress, Target::Small, Target::Test][..],
        ),
    ] {
        let paths = native::files(dir)?;
        let mut cases = 0;
        for path in &paths {
            let bytes = fs::read(path)?;
            for &target in targets {
                diff::check(target, &bytes, &path.display().to_string(), timeout)?;
                cases += 1;
                if target != Target::Compress
                    && let Some(payload) = corpus::payload(&bytes)
                {
                    diff::check(
                        target,
                        payload,
                        &format!("{} payload", path.display()),
                        timeout,
                    )?;
                    cases += 1;
                }
            }
        }
        eprintln!("{dir}: {} files, {cases} comparisons passed", paths.len());
    }
    Ok(())
}

pub fn cli() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    for n in 1..=3 {
        let sample = format!("sample{n}");
        for suffix in ["ref", "bz2"] {
            let file = format!("{sample}.{suffix}");
            fs::copy(format!("{}/{file}", native::SRC), dir.join(file))?;
        }
        let raw = format!("{sample}.ref");
        let bz = format!("{sample}.bz2");
        let compressed = success(
            command(CLI, dir)?
                .arg(format!("-{n}"))
                .stdin(fs::File::open(dir.join(&raw))?),
        )?;
        ensure!(
            compressed == fs::read(dir.join(&bz))?,
            "sample {n} compressed bytes differ"
        );
        let decoded = success(
            command(CLI, dir)?
                .arg(if n == 3 { "-ds" } else { "-d" })
                .stdin(fs::File::open(dir.join(&bz))?),
        )?;
        ensure!(
            decoded == fs::read(dir.join(&raw))?,
            "sample {n} did not decode"
        );
    }

    let plain = b"not a bzip2 file at all!\n0123456789\n";
    fs::write(dir.join("plain.txt"), plain)?;
    let raw = fs::read(dir.join("sample1.ref"))?;
    let bz = fs::read(dir.join("sample1.bz2"))?;
    fs::write(dir.join("trunc.bz2"), &bz[..20])?;
    let mut corrupt = bz.clone();
    corrupt[100] ^= 255;
    fs::write(dir.join("corrupt.bz2"), corrupt)?;
    for bin in [REFERENCE, CLI] {
        ensure!(
            success(command(bin, dir)?.args(["-dfc", "plain.txt"]))? == plain,
            "forced copy failed"
        );
        for (args, code) in [
            (&["-c", "missing"][..], 1),
            (&["-t", "trunc.bz2", "corrupt.bz2", "plain.txt"][..], 2),
        ] {
            let status = command(bin, dir)?.args(args).output()?.status;
            ensure!(
                status.code() == Some(code),
                "{bin} {args:?} returned {status}"
            );
        }
    }

    let input = dir.join("f2f.dat");
    let archive = dir.join("f2f.dat.bz2");
    fs::write(&input, &raw)?;
    success(command(CLI, dir)?.args(["-1", "f2f.dat"]))?;
    ensure!(
        !input.exists() && fs::read(&archive)? == bz,
        "file compression failed"
    );
    success(command(CLI, dir)?.args(["-d", "f2f.dat.bz2"]))?;
    ensure!(
        !archive.exists() && fs::read(input)? == raw,
        "file decompression failed"
    );
    ensure!(
        success(command(CLI, dir)?.arg0("bzcat").arg("sample1.bz2"))? == raw,
        "bzcat"
    );
    success(
        command(CLI, dir)?
            .arg0("bunzip2")
            .args(["-k", "sample1.bz2"]),
    )?;
    ensure!(
        fs::read(dir.join("sample1"))? == raw && dir.join("sample1.bz2").is_file(),
        "bunzip2 -k"
    );
    ensure!(
        success(
            command(CLI, dir)?
                .env("BZIP2", "-1")
                .args(["-c", "sample1.ref"])
        )? == bz,
        "BZIP2"
    );
    for flag in ["--help", "--version"] {
        success(command(CLI, dir)?.arg(flag))?;
    }
    eprintln!("official samples, CLI regressions and file operations passed");
    Ok(())
}

fn recovery_case(label: &str, args: &[&str], inputs: &[(&str, &[u8])]) -> Result<Vec<u8>> {
    let temp = tempfile::tempdir()?;
    let mut reference = None;
    let mut recovered = vec![];
    for bin in [RECOVER, RECOVER_SAN, RECOVERY] {
        let dir = temp.path().join(Path::new(bin).file_name().unwrap());
        fs::create_dir(&dir)?;
        for (path, bytes) in inputs {
            let file = dir.join(path);
            fs::create_dir_all(file.parent().unwrap())?;
            fs::write(file, bytes)?;
        }
        let out = command(bin, &dir)?.args(args).output()?;
        let code = out.status.code().context("recovery process crashed")?;
        let err = String::from_utf8_lossy(&out.stderr);
        ensure!(
            code <= 1 && !err.contains("Sanitizer:") && !err.contains("runtime error:"),
            "{bin} {label}: {err}"
        );
        let files = diff::files(&dir)?;
        if let Some((expected, expected_files)) = &reference {
            ensure!(
                code == *expected && files == *expected_files,
                "recovery mismatch on {label} in {bin}"
            );
        } else {
            reference = Some((code, files));
            continue;
        }
        if bin == RECOVERY {
            for (path, bytes) in files {
                if path
                    .file_name()
                    .unwrap()
                    .as_encoded_bytes()
                    .starts_with(b"rec")
                {
                    if label == "suffix" {
                        ensure!(
                            path == Path::new("rec00001archive.dat.bz2"),
                            "unexpected name"
                        );
                    }
                    if label == "existing" {
                        ensure!(bytes == b"sentinel", "recovery clobbered output");
                    }
                    if matches!(label, "sample" | "suffix")
                        || (label == "corrupt" && matches!(recovered.len(), 0 | 2))
                    {
                        success(command(REFERENCE, &dir)?.arg("-t").arg(path))?;
                    }
                    recovered.push(bytes);
                }
            }
        }
    }
    if matches!(label, "sample" | "suffix" | "existing") {
        ensure!(!recovered.is_empty(), "no recovered files in {label}");
    }
    if matches!(label, "multi" | "corrupt") {
        ensure!(recovered.len() >= 3, "fewer than three blocks in {label}");
    }
    Ok(recovered.concat())
}

pub fn recovery() -> Result<()> {
    for n in 1..=3 {
        let file = format!("sample{n}.bz2");
        recovery_case(
            "sample",
            &[&file],
            &[(&file, &fs::read(format!("{}/{file}", native::SRC))?)],
        )?;
    }
    let temp = tempfile::tempdir()?;
    let mut raw = Vec::new();
    for i in 0..4000 {
        let hash = Sha256::digest(format!("block-test-{i}"));
        for _ in 0..3 {
            raw.extend_from_slice(&hash);
        }
        raw.extend_from_slice(b"AAAA");
    }
    fs::write(temp.path().join("raw"), &raw)?;
    let mut multi = success(command(REFERENCE, temp.path())?.args(["-1c", "raw"]))?;
    let blocks = recovery_case("multi", &["multi.bz2"], &[("multi.bz2", &multi)])?;
    fs::write(temp.path().join("blocks"), blocks)?;
    ensure!(
        success(command(REFERENCE, temp.path())?.args(["-dc", "blocks"]))? == raw,
        "recovered bytes differ"
    );
    let mid = multi.len() * 35 / 100;
    for b in &mut multi[mid..mid + 16] {
        *b ^= 255;
    }
    recovery_case("corrupt", &["corrupt.bz2"], &[("corrupt.bz2", &multi)])?;
    let sample = fs::read(format!("{}/sample3.bz2", native::SRC))?;
    recovery_case("empty", &["empty.bz2"], &[("empty.bz2", b"")])?;
    recovery_case(
        "plain",
        &["plain.txt"],
        &[("plain.txt", b"not a bzip2 file")],
    )?;
    recovery_case(
        "suffix",
        &["archive.dat"],
        &[(
            "archive.dat",
            &fs::read(format!("{}/sample1.bz2", native::SRC))?,
        )],
    )?;
    let nested = "sub/dir/sample3.bz2";
    recovery_case("subdir", &[nested], &[(nested, &sample)])?;
    recovery_case("missing", &["missing.bz2"], &[])?;
    recovery_case("no args", &[], &[])?;
    recovery_case("too many args", &["a", "b"], &[])?;
    recovery_case("long", &[&"a".repeat(1985)], &[])?;
    recovery_case(
        "existing",
        &["sample3.bz2"],
        &[
            ("sample3.bz2", &sample),
            ("rec00001sample3.bz2", b"sentinel"),
        ],
    )?;
    eprintln!("recovery comparisons, name checks and multi-block round trip passed");
    Ok(())
}
