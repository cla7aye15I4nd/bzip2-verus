use crate::{
    build,
    diff::{CLI, RECOVERY, command},
    native::{self, REFERENCE, run},
    regressions::success,
};
use anyhow::{Result, ensure};
use std::{fs, process::Command};

fn client() -> Command {
    let mut cmd = build::verus();
    cmd.args([
        "tests/permissions/cases.rs",
        "--crate-type=lib",
        "--no-cheating",
        "--triggers-mode",
        "silent",
    ]);
    build::imports(
        &mut cmd,
        "build/lab/release",
        &["verus_common", "libc_spec", "libc_io", "bzlib_sys"],
    );
    cmd
}

pub fn contracts() -> Result<()> {
    run(&mut client())?;
    for case in [
        "wrong_free",
        "wrong_bzfree",
        "partial_free",
        "wrong_allocator",
        "close_std",
        "forge_file",
        "forge_fd",
    ] {
        let out = client().args(["--cfg", case]).output()?;
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let expected = if case.starts_with("forge_") {
            "constructor for an opaque datatype"
        } else {
            "precondition not satisfied"
        };
        ensure!(
            !out.status.success() && text.contains(expected),
            "expected rejection of {case} for {expected}\n{text}"
        );
    }
    eprintln!("permissions: valid client accepted and 7 invalid clients rejected");
    Ok(())
}

pub fn runtime() -> Result<()> {
    let temp = tempfile::tempdir()?;
    let dir = temp.path();
    let inject = dir.join("fail.so");
    run(Command::new("gcc")
        .args([
            "-Wall",
            "-Wextra",
            "-fPIC",
            "-shared",
            "tests/permissions/fail_fdopen.c",
            "-o",
        ])
        .arg(&inject))?;
    let lib = success(Command::new("gcc").arg("-print-file-name=liblsan.so"))?;
    let lsan = std::str::from_utf8(&lib)?.trim();
    ensure!(
        std::path::Path::new(lsan).is_file(),
        "GCC liblsan.so required"
    );
    let mut streams = Vec::new();
    let mut plain = Vec::new();
    for part in [vec![], b"abcdef".repeat(64), (0..=255).collect(), vec![]] {
        fs::write(dir.join("part"), &part)?;
        streams.extend(success(command(REFERENCE, dir)?.args(["-1c", "part"]))?);
        plain.extend(part);
    }
    fs::write(dir.join("concat.bz2"), streams.repeat(250))?;
    let expected = plain.repeat(250);
    for flag in ["-dc", "-dsc", "-t"] {
        let bytes = success(
            command(CLI, dir)?
                .arg(flag)
                .env("LD_PRELOAD", lsan)
                .env("LSAN_OPTIONS", "exitcode=23")
                .stdin(fs::File::open(dir.join("concat.bz2"))?),
        )?;
        if flag != "-t" {
            ensure!(bytes == expected, "concatenated stream mismatch: {flag}");
        }
    }
    fs::copy(
        format!("{}/sample1.bz2", native::SRC),
        dir.join("input.bz2"),
    )?;
    for (bin, arg) in [(CLI, "part"), (RECOVERY, "input.bz2")] {
        let out = command(bin, dir)?
            .arg(arg)
            .env("LD_PRELOAD", &inject)
            .output()?;
        ensure!(
            out.status.code() == Some(1),
            "{bin} fdopen failure test: {} {}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        );
    }
    eprintln!(
        "permissions: 1000 concatenated streams in 3 modes and both fdopen injections passed"
    );
    Ok(())
}
