//! Dirty-schedule subsumption (`NIXIE_SUBSUME2`, cadical's
//! `flags(lit).subsume` scheme) – differential soundness.  The schedule
//! can only *miss* subsumption opportunities (fewer candidates), never
//! fabricate them; verdicts must agree and SAT models must satisfy the
//! original clauses under both the treatment and the null arm.

use super::knob_differential;
use nixie_sat::{SatKnobs, SolverConfig, SolverResult};

fn rand(seed: &mut u64) -> u64 {
    let mut x = *seed;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *seed = x;
    x
}

fn gen_formula(seed: &mut u64, nvars: usize, nclauses: usize) -> Vec<Vec<i32>> {
    let mut f = Vec::new();
    while f.len() < nclauses {
        let len = 2 + (rand(seed) as usize) % 3;
        let len = len.min(nvars);
        let mut c: Vec<i32> = Vec::new();
        let mut guard = 0;
        while c.len() < len && guard < 4 * len {
            guard += 1;
            let v = 1 + (rand(seed) as usize) % nvars;
            let l = if rand(seed) & 1 == 0 {
                v as i32
            } else {
                -(v as i32)
            };
            if !c.contains(&l) && !c.contains(&-l) {
                c.push(l);
            }
        }
        if c.len() >= 2 {
            f.push(c);
        }
    }
    f
}

fn config(knobs: SatKnobs) -> SolverConfig {
    SolverConfig {
        knobs,
        enable_inprocessing: true,
        inprocessing_interval: 5,
        ..SolverConfig::default()
    }
}

fn differential(label: &str, iters: usize, seed0: u64, subsume2_null: bool) {
    let full = SatKnobs {
        subsume2: Some(0),
        ..Default::default()
    };
    let dirty = SatKnobs {
        subsume2: Some(1),
        subsume2_null,
        ..Default::default()
    };
    let mut seed = seed0;
    let mut sat = 0usize;
    for _ in 0..iters {
        let nvars = 6 + (rand(&mut seed) as usize) % 30;
        let nclauses = 20 + (rand(&mut seed) as usize) % 160;
        let f = gen_formula(&mut seed, nvars, nclauses);
        if knob_differential::compare(nvars, &f, config(full), config(dirty)) == SolverResult::Sat {
            sat += 1;
        }
    }
    println!("{label}: iters={iters} sat={sat} mismatches=0 invalid=0");
}

#[test]
fn subsume2_differential_soundness() {
    differential("dirty", 20_000, 0xB4A1_202C, false);
}

#[test]
fn subsume2_null_differential_soundness() {
    differential("dirty-null", 10_000, 0xB4A1_202D, true);
}
