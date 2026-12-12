//! Probe-schedule widening (`NIXIE_PROBE_WIDE`, default on since
//! 2026-09-07): the candidate queue includes variables with binaries in
//! both polarities (the legacy schedule skipped them).  Only the ORDER
//! and COVERAGE of probe candidates changes – the probe itself (assign →
//! propagate → check) is identical, so soundness is structural.  This
//! fuzz is the belt-and-suspenders check.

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
        let mut c: Vec<i32> = Vec::new();
        let mut g = 0;
        while c.len() < len.min(nvars) && g < 4 * len {
            g += 1;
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

fn config(probe_wide: bool) -> SolverConfig {
    SolverConfig {
        knobs: SatKnobs {
            probe_wide,
            ..Default::default()
        },
        enable_inprocessing: true,
        inprocessing_interval: 5,
        ..SolverConfig::default()
    }
}

#[test]
fn probe_wide_differential_soundness() {
    let mut seed = 0xB4A1_202E_u64;
    let mut sat = 0;
    for _ in 0..20_000 {
        let nv = 6 + (rand(&mut seed) as usize) % 30;
        let nc = 20 + (rand(&mut seed) as usize) % 160;
        let f = gen_formula(&mut seed, nv, nc);
        if knob_differential::compare(nv, &f, config(false), config(true)) == SolverResult::Sat {
            sat += 1;
        }
    }
    println!("probe-wide: 20000 iters, sat={sat}, all models valid");
}
