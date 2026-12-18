//! The same dependency graph drives verification, CLI builds and C ABI tests.
use anyhow::{Context, Result, ensure};
use sha2::{Digest, Sha256};
use std::{
    collections::{HashMap, HashSet},
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};

#[derive(PartialEq)]
enum Kind {
    Trusted,
    Library,
    Binary,
}
use Kind::*;
struct Unit {
    name: &'static str,
    src: &'static str,
    kind: Kind,
    deps: &'static [&'static str],
}

const UNITS: &[Unit] = &[
    Unit {
        name: "verus_common",
        src: "verus/common/lib.rs",
        kind: Library,
        deps: &[],
    },
    Unit {
        name: "libc_spec",
        src: "verus/libc/spec/lib.rs",
        kind: Trusted,
        deps: &[],
    },
    Unit {
        name: "libc_io",
        src: "verus/libc/io/lib.rs",
        kind: Trusted,
        deps: &["verus_common"],
    },
    Unit {
        name: "bzlib_sys",
        src: "verus/ffi/bzlib.rs",
        kind: Trusted,
        deps: &["libc_spec"],
    },
    Unit {
        name: "verus_huffman",
        src: "verus/bzip2/huffman/lib.rs",
        kind: Library,
        deps: &["verus_common"],
    },
    Unit {
        name: "verus_blocksort",
        src: "verus/bzip2/blocksort/lib.rs",
        kind: Library,
        deps: &["verus_common"],
    },
    Unit {
        name: "verus_compress",
        src: "verus/bzip2/compress/lib.rs",
        kind: Library,
        deps: &["verus_blocksort", "verus_common", "verus_huffman"],
    },
    Unit {
        name: "verus_decompress",
        src: "verus/bzip2/decompress/lib.rs",
        kind: Library,
        deps: &["bzlib_sys", "libc_spec", "verus_common"],
    },
    Unit {
        name: "verus_bzlib_comp",
        src: "verus/bzip2/bzlib/comp/lib.rs",
        kind: Library,
        deps: &["bzlib_sys", "libc_spec", "verus_common", "verus_compress"],
    },
    Unit {
        name: "verus_bzlib_decomp",
        src: "verus/bzip2/bzlib/decomp/lib.rs",
        kind: Library,
        deps: &["bzlib_sys", "libc_spec", "verus_common", "verus_decompress"],
    },
    Unit {
        name: "verus_bzlib_file",
        src: "verus/bzip2/bzlib/file/lib.rs",
        kind: Library,
        deps: &[
            "bzlib_sys",
            "libc_io",
            "libc_spec",
            "verus_bzlib_comp",
            "verus_bzlib_decomp",
            "verus_common",
            "verus_compress",
            "verus_decompress",
        ],
    },
    Unit {
        name: "verus_cli_util",
        src: "verus/bzip2/cli/util/lib.rs",
        kind: Library,
        deps: &["libc_io", "libc_spec", "verus_common"],
    },
    Unit {
        name: "verus_cli_io",
        src: "verus/bzip2/cli/io/lib.rs",
        kind: Library,
        deps: &[
            "bzlib_sys",
            "libc_io",
            "libc_spec",
            "verus_bzlib_comp",
            "verus_bzlib_decomp",
            "verus_bzlib_file",
            "verus_common",
            "verus_compress",
            "verus_decompress",
        ],
    },
    Unit {
        name: "bzip2_verus",
        src: "verus/bzip2/cli/bin/main.rs",
        kind: Binary,
        deps: &[
            "libc_io",
            "libc_spec",
            "verus_cli_io",
            "verus_cli_util",
            "verus_common",
        ],
    },
    Unit {
        name: "bzip2recover_verus",
        src: "verus/bzip2/bzip2recover/main.rs",
        kind: Binary,
        deps: &["libc_io", "libc_spec", "verus_common"],
    },
];

pub const BINS: &[&str] = &["bzip2_verus", "bzip2recover_verus"];

pub fn verus() -> Command {
    Command::new(env::var_os("VERUS").unwrap_or_else(|| "verus".into()))
}

pub fn imports(cmd: &mut Command, dir: &str, deps: &[&str]) {
    cmd.arg("-L").arg(format!("dependency={dir}"));
    for dep in deps {
        cmd.arg("--import")
            .arg(format!("{dep}={dir}/{dep}.vir"))
            .arg("--extern")
            .arg(format!("{dep}={dir}/lib{dep}.rlib"));
    }
}

fn sources(dir: &Path) -> Result<Vec<PathBuf>> {
    let mut paths = Vec::new();
    for item in fs::read_dir(dir)? {
        let p = item?.path();
        if p.is_dir() {
            paths.extend(sources(&p)?);
        } else if p.extension().is_some_and(|ext| ext == "rs") {
            paths.push(p);
        }
    }
    paths.sort();
    Ok(paths)
}

fn plan(targets: &[&str]) -> Result<Vec<&'static Unit>> {
    let mut needed: HashSet<_> = targets.iter().copied().collect();
    let mut steps = Vec::new();
    for unit in UNITS.iter().rev() {
        if needed.remove(unit.name) {
            steps.push(unit);
            needed.extend(unit.deps);
        }
    }
    ensure!(
        needed.is_empty(),
        "unknown or out-of-order dependencies: {needed:?}"
    );
    steps.reverse();
    Ok(steps)
}

pub fn verify(profile: &str, targets: &[&str], force: bool) -> Result<()> {
    let dir = format!("build/lab/{profile}");
    fs::create_dir_all(&dir)?;
    let version = verus()
        .arg("--version")
        .output()
        .context("Set VERUS to the Verus executable or add it to PATH")?;
    ensure!(
        version.status.success(),
        "verus --version failed: {}",
        String::from_utf8_lossy(&version.stderr)
    );
    let mut stamps = HashMap::<&str, String>::new();
    for u in plan(targets)? {
        let name = u.name;
        let mut cmd = verus();
        cmd.arg(u.src).arg("--crate-name").arg(name).args([
            "--compile",
            "--triggers-mode",
            "silent",
            "--out-dir",
            &dir,
        ]);
        if u.kind != Trusted {
            cmd.arg("--no-cheating");
        }
        let mut outputs = vec![];
        if u.kind == Binary {
            cmd.arg("--crate-type=bin");
            outputs.push(format!("{dir}/{name}"));
        } else {
            let archive = u.kind == Library && name != "verus_common";
            if archive {
                cmd.arg("--crate-type=lib,staticlib");
                outputs.push(format!("{dir}/lib{name}.a"));
            } else {
                cmd.arg("--crate-type=lib");
            }
            cmd.arg(format!("--export={dir}/{name}.vir"));
            outputs.extend([format!("{dir}/lib{name}.rlib"), format!("{dir}/{name}.vir")]);
        }
        imports(&mut cmd, &dir, u.deps);
        if profile == "checked" {
            cmd.args([
                "-C",
                "opt-level=1",
                "-C",
                "overflow-checks=on",
                "-C",
                "debug-assertions=on",
            ]);
        } else {
            cmd.args(["-C", "opt-level=2"]);
        }
        let mut key = Sha256::new();
        key.update(&version.stdout);
        key.update(format!("{cmd:?}"));
        for dep in u.deps {
            key.update(&stamps[dep]);
        }
        for p in sources(Path::new(u.src).parent().unwrap())? {
            key.update(p.as_os_str().as_encoded_bytes());
            key.update(Sha256::digest(fs::read(p)?));
        }
        let hash = format!("{:x}", key.finalize());
        let stamp = format!("{dir}/{name}.sha256");
        if force
            || !outputs.iter().all(|f| Path::new(f).is_file())
            || fs::read_to_string(&stamp).ok().as_ref() != Some(&hash)
        {
            // Invalidate first so an interrupted build cannot be reused.
            fs::write(&stamp, "")?;
            eprint!("[{profile}/{name}] ");
            let out = cmd.output()?;
            let text = format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            ensure!(out.status.success(), "{cmd:?}\n{text}");
            ensure!(
                outputs.iter().all(|f| Path::new(f).is_file()),
                "missing output for {name}"
            );
            eprintln!(
                "{}",
                text.lines()
                    .find(|l| l.contains("verification results::"))
                    .unwrap_or("built")
            );
            fs::write(&stamp, &hash)?;
        }
        stamps.insert(name, hash);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::modules::Module;
    use clap::ValueEnum;

    #[test]
    fn every_module_has_a_complete_build_plan() {
        assert_eq!(plan(BINS).unwrap().len(), UNITS.len());
        for module in Module::value_variants() {
            let name = format!("verus_{}", module.name());
            let steps = plan(&[&name]).unwrap();
            let mut built = HashSet::new();
            for step in steps {
                assert!(step.deps.iter().all(|dep| built.contains(dep)));
                assert!(built.insert(step.name));
            }
            assert!(built.contains(name.as_str()));
        }
        assert!(plan(&["missing"]).is_err());
    }
}
