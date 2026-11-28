//! MaxSAT parity: generated WCNF instances through the shipped MaxSAT path
//! (`nixie_opt::maxsat`, what `nixie --maxsat` runs), against Z3 on the
//! equivalent SMT-LIB OMT encoding (issue #66's acceptance: the parity
//! suite includes a MaxSAT family that runs through the shipped path).
//!
//! An instance is `n` Boolean variables, a few hard clauses and `m` weighted
//! soft clauses, all short, from a seeded LCG. The SMT-LIB twin declares the
//! variables, asserts the hard clauses, defines one Boolean `s_i` per soft
//! clause equal to that clause, and `(minimize (+ (ite s_1 0 w_1) …))` – the
//! optimum Z3 reports is the MaxSAT cost. Z3 prints `(objectives (cost N))`
//! after `sat`; `unsat` is the hard clauses' verdict; `unknown` is skipped.

use crate::z3_runner::find_z3;
use anyhow::{Context, Result, anyhow};
use nixie_opt::{MaxSatResult, MaxSatSolver};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

/// One generated instance in both encodings.
struct Instance {
    wcnf: String,
    smt2: String,
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// Generate a WCNF instance and its SMT-LIB OMT twin from `seed`.
fn generate(seed: u64) -> Instance {
    let mut rng = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) ^ 0x5DEECE66D);
    let n = 4 + rng.below(6) as usize; // 4..=9 variables
    let hard_count = 1 + rng.below(3) as usize; // 1..=3 hard clauses
    let soft_count = 3 + rng.below(5) as usize; // 3..=7 soft clauses
    let top = 16i64;
    let mut wcnf = String::new();
    let _ = writeln!(wcnf, "c seed {seed}");
    let _ = writeln!(wcnf, "p wcnf {n} {} {top}", hard_count + soft_count);
    let mut smt = String::new();
    smt.push_str("(set-logic QF_LIA)\n");
    for v in 1..=n {
        let _ = writeln!(smt, "(declare-const b{v} Bool)");
    }
    let clause = |rng: &mut Rng, out: &mut String| -> Vec<i64> {
        let len = 1 + rng.below(3) as usize; // 1..=3 literals
        let mut lits = Vec::with_capacity(len);
        for _ in 0..len {
            let v = 1 + rng.below(n as u64) as i64;
            let lit = if rng.below(2) == 0 { v } else { -v };
            lits.push(lit);
            let _ = write!(out, "{lit} ");
        }
        lits
    };
    for _ in 0..hard_count {
        let mut line = String::new();
        let _ = write!(line, "{top} ");
        let lits = clause(&mut rng, &mut line);
        let _ = writeln!(wcnf, "{line}0");
        smt.push_str("(assert (or");
        for l in &lits {
            let _ = write!(smt, " {}", lit_text(*l));
        }
        smt.push_str("))\n");
    }
    let mut terms = Vec::new();
    for (i, _) in (0..soft_count).enumerate() {
        let w = 1 + rng.below(9) as i64; // 1..=9
        let mut line = String::new();
        let _ = write!(line, "{w} ");
        let lits = clause(&mut rng, &mut line);
        let _ = writeln!(wcnf, "{line}0");
        let _ = write!(smt, "(declare-const s{i} Bool)");
        let _ = write!(smt, "(assert (= s{i} (or");
        for l in &lits {
            let _ = write!(smt, " {}", lit_text(*l));
        }
        let _ = writeln!(smt, ")))");
        terms.push(format!("(ite s{i} 0 {w})"));
    }
    let _ = writeln!(smt, "(minimize (+ {}))", terms.join(" "));
    // Z3 4.16 prints the objectives only on request, as
    // `(objectives ((+ (ite s0 0 3)) 0))`; earlier releases printed them
    // after `sat` unasked.
    smt.push_str("(check-sat)\n(get-objectives)\n");
    Instance { wcnf, smt2: smt }
}

fn lit_text(l: i64) -> String {
    if l > 0 {
        format!("b{l}")
    } else {
        format!("(not b{})", -l)
    }
}

/// What one solver answered: the optimum cost, `unsat`, or `unknown`.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Opt {
    Cost(i64),
    Unsat,
    Unknown,
}

fn nixie_optimum(wcnf: &str) -> Result<Opt> {
    let instance = nixie_opt::WcnfInstance::parse(wcnf.as_bytes())
        .map_err(|e| anyhow!("WCNF parse error: {e}"))?;
    let mut solver = MaxSatSolver::new();
    instance.load_into_solver(&mut solver);
    Ok(match solver.solve() {
        Ok(MaxSatResult::Optimal) | Ok(MaxSatResult::Satisfiable) => {
            Opt::Cost(solver.cost().to_i64().context("cost is an integer")?)
        }
        Ok(MaxSatResult::Unsatisfiable) | Err(nixie_opt::MaxSatError::Unsatisfiable) => Opt::Unsat,
        Ok(MaxSatResult::Unknown) | Err(nixie_opt::MaxSatError::ResourceLimit) => Opt::Unknown,
        Err(e) => return Err(anyhow!("MaxSAT solver error: {e}")),
    })
}

fn z3_optimum(smt2: &str, z3: &str, scratch: &Path) -> Result<Opt> {
    let file: PathBuf = scratch.join("z3_maxsat_probe.smt2");
    std::fs::write(&file, smt2)?;
    let output = Command::new(z3)
        .arg("-smt2")
        .arg(&file)
        .arg("-T:60")
        .output()
        .context("Failed to execute Z3")?;
    let stdout = String::from_utf8_lossy(&output.stdout);
    if stdout.contains("unsat") {
        return Ok(Opt::Unsat);
    }
    if stdout.contains("unknown") || stdout.contains("timeout") || stdout.contains("(error ") {
        return Ok(Opt::Unknown);
    }
    // In answer to `(get-objectives)`: `(objectives ((+ (ite …)) N))`. The
    // value is the last token of the block; it may be negative.
    let Some(start) = stdout.find("(objectives") else {
        return Ok(Opt::Unknown);
    };
    let block = &stdout[start..];
    // The last such token: the inner `(ite s_i 0 w)` terms also end in
    // `w)` and must not be mistaken for the value.
    let Some(value) = block
        .split_whitespace()
        .filter_map(|tok| tok.strip_suffix(')').and_then(|t| t.parse::<i64>().ok()))
        .next_back()
    else {
        return Ok(Opt::Unknown);
    };
    Ok(Opt::Cost(value))
}

/// Run `count` generated instances and compare the optima.
///
/// Returns `(compared, mismatches, undecided)`; a mismatch is a pair where
/// both solvers answered and the answers differ. With no Z3 on `PATH` every
/// instance is undecided.
pub fn run_maxsat_parity(count: usize, scratch: &Path) -> Result<(usize, usize, usize)> {
    let z3 = find_z3();
    let mut compared = 0;
    let mut mismatches = 0;
    let mut undecided = 0;
    for i in 0..count {
        let seed = 0xB4A1_2026u64.wrapping_add(i as u64 * 7919);
        let instance = generate(seed);
        let nixie = nixie_optimum(&instance.wcnf)?;
        let z3 = match z3 {
            Some(z3) => z3_optimum(&instance.smt2, z3, scratch)?,
            None => Opt::Unknown,
        };
        if matches!(z3, Opt::Unknown) || matches!(nixie, Opt::Unknown) {
            undecided += 1;
            if matches!(nixie, Opt::Unknown) {
                eprintln!("seed {seed}: nixie undecided (z3 said {z3:?})");
            }
            continue;
        }
        compared += 1;
        if nixie != z3 {
            mismatches += 1;
            eprintln!("seed {seed}: MISMATCH nixie={nixie:?} z3={z3:?}");
            let _ = std::fs::write(
                scratch.join(format!("maxsat_mismatch_{seed}.wcnf")),
                &instance.wcnf,
            );
            let _ = std::fs::write(
                scratch.join(format!("maxsat_mismatch_{seed}.smt2")),
                &instance.smt2,
            );
        }
    }
    Ok((compared, mismatches, undecided))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generated_instances_agree_with_their_optimum_by_brute_force() {
        // Without Z3 the oracle is exhaustive enumeration of the 2^n
        // assignments: the MaxSAT cost is the minimum over assignments that
        // satisfy every hard clause.
        for i in 0..24u64 {
            let seed = 0xB4A1_2026u64.wrapping_add(i * 7919);
            let instance = generate(seed);
            let parsed = nixie_opt::WcnfInstance::parse(instance.wcnf.as_bytes()).expect("parses");
            let n = parsed.num_vars as usize;
            let mut best: Option<i64> = None;
            for bits in 0u32..(1 << n) {
                let value = |l: &nixie_sat::Lit| {
                    let v = l.var().index();
                    let bit = (bits >> v) & 1 == 1;
                    bit == l.is_pos()
                };
                if parsed.hard_clauses.iter().any(|c| !c.iter().any(value)) {
                    continue;
                }
                let cost: i64 = parsed
                    .soft_clauses
                    .iter()
                    .filter(|(_, c)| !c.iter().any(value))
                    .map(|(w, _)| w.to_i64().expect("integer weight"))
                    .sum();
                best = Some(best.map_or(cost, |b| b.min(cost)));
            }
            let expected = match best {
                Some(c) => Opt::Cost(c),
                None => Opt::Unsat,
            };
            assert_eq!(
                nixie_optimum(&instance.wcnf).expect("solves"),
                expected,
                "seed {seed}"
            );
        }
    }
}
