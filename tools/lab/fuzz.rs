use crate::{
    corpus,
    diff::{self, Target},
    native,
};
use anyhow::Result;
use clap::ValueEnum;
use rand::{Rng, SeedableRng, rngs::StdRng, seq::SliceRandom};
use std::{fs, time::Duration};

#[derive(clap::Args)]
pub struct Fuzz {
    /// Cycle through all targets when omitted.
    #[arg(value_enum)]
    pub target: Option<Target>,
    #[arg(long, default_value_t = 1000, value_parser = clap::value_parser!(u64).range(1..))]
    pub iterations: u64,
    #[arg(long, default_value_t = 1)]
    pub seed: u64,
    #[arg(long, default_value_t = 65536, value_parser = clap::value_parser!(u32).range(1..))]
    pub max_len: u32,
    #[arg(long, default_value_t = 5000, value_parser = clap::value_parser!(u64).range(1..))]
    pub timeout_ms: u64,
}

fn mutate(rng: &mut StdRng, seeds: &[Vec<u8>], limit: usize) -> Vec<u8> {
    let mut bytes = seeds.choose(rng).unwrap().clone();
    bytes.truncate(limit);
    let count = rng.gen_range(1..=6);
    for _ in 0..count {
        let at = rng.gen_range(0..=bytes.len());
        let end = rng.gen_range(at..=bytes.len());
        match rng.gen_range(0..9) {
            0 if at < bytes.len() => bytes[at] ^= 1 << rng.gen_range(0..8),
            1 => bytes.truncate(at),
            2 => {
                bytes.drain(at..end);
            }
            3 => {
                bytes[at..end].fill(rng.r#gen());
            }
            4 | 5 => {
                let other = seeds.choose(rng).unwrap();
                let n = other.len().min(limit - bytes.len());
                let pos = if rng.gen_bool(0.5) { bytes.len() } else { at };
                bytes.splice(pos..pos, other[..n].iter().copied());
            }
            6 => {
                rng.fill(&mut bytes[at..end]);
            }
            7 if bytes.len() >= 4 => bytes[3] = rng.gen_range(b'0'..=b'9'),
            _ => {
                let n = rng.gen_range(1..=256).min(limit - bytes.len());
                bytes.splice(at..at, std::iter::repeat_n(rng.r#gen::<u8>(), n));
            }
        }
    }
    bytes
}

fn load(dir: &str) -> Result<Vec<Vec<u8>>> {
    Ok(native::files(dir)?
        .iter()
        .map(fs::read)
        .collect::<std::io::Result<_>>()?)
}

pub fn run(opt: Fuzz) -> Result<()> {
    eprintln!(
        "fuzz: {} cases, seed {}, max {} bytes",
        opt.iterations, opt.seed, opt.max_len
    );
    let raw = load(corpus::RAW)?;
    let decoder = load(corpus::DECODER)?;
    let mut compressed: Vec<_> = decoder
        .iter()
        .map(|bytes| corpus::payload(bytes).unwrap_or(bytes).to_vec())
        .collect();
    for n in 1..=3 {
        compressed.push(fs::read(format!("{}/sample{n}.bz2", native::SRC))?);
    }
    let mut rng = StdRng::seed_from_u64(opt.seed);
    let all = Target::value_variants();
    for i in 0..opt.iterations {
        let target = opt.target.unwrap_or(all[i as usize % all.len()]);
        let seeds = match target {
            Target::Compress => &raw,
            Target::Decoder => &decoder,
            _ => &compressed,
        };
        let bytes = mutate(&mut rng, seeds, opt.max_len as usize);
        let label = format!("{} seed={} iteration={i}", target.name(), opt.seed);
        diff::check(
            target,
            &bytes,
            &label,
            Duration::from_millis(opt.timeout_ms),
        )?;
    }
    eprintln!("fuzz passed: {} cases, seed {}", opt.iterations, opt.seed);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn deterministic_and_bounded() {
        let seeds = vec![vec![], vec![1, 2, 3], vec![255; 8192]];
        let mut a = StdRng::seed_from_u64(87);
        let mut b = a.clone();
        for i in 0..500 {
            let x = mutate(&mut a, &seeds, i);
            assert_eq!(x, mutate(&mut b, &seeds, i));
            assert!(x.len() <= i);
        }
    }
}
