//! Seed replication on the SMT path (#294).  `NIXIE_SAT_SEED` is a row of
//! the SAT core's knob table, and the orchestrator carries that table into
//! the core it builds, so a configuration's seed is the search's – two
//! solvers in one process differ in it with no environment read (ADR 0028)
//! – where before the SMT path ignored the variable, and a ten-seed record
//! of an SMT cell was ten copies of one trajectory.  The counters are the
//! evidence; the verdict is every seed's.

use nixie_sat::{DEFAULT_RNG_SEED, SatKnobs};
use nixie_solver::{Context, SolverConfig};

/// A deterministic QF_LIA cell: 160 `Int` variables and 640 ternary clauses
/// over `(> x c)` and `(<= x c)` atoms, the shape of the CLI's
/// seed-replication CNF (ratio 4.0: real conflict work, satisfiable, away
/// from any phase transition), with a theory under it.
fn lia_cell(prelude: &str) -> String {
    let mut x: u64 = 0xC0FFEE;
    let mut next = |r: u64| {
        x = x
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (x >> 33) % r
    };
    let mut text = String::from(prelude);
    for i in 0..160 {
        text.push_str(&format!("(declare-const x{i} Int)\n"));
    }
    for _ in 0..640 {
        let mut lits = Vec::new();
        for _ in 0..3 {
            let (v, c) = (next(160), next(20) as i64 - 10);
            lits.push(if next(2) == 0 {
                format!("(> x{v} {c})")
            } else {
                format!("(<= x{v} {c})")
            });
        }
        text.push_str(&format!("(assert (or {}))\n", lits.join(" ")));
    }
    text.push_str("(check-sat)\n");
    text
}

/// The script's verdict lines and the embedded core's conflicts and
/// decisions under one seed of the configuration, in a solver built for it
/// and no other.
#[allow(clippy::field_reassign_with_default)] // `SatKnobs` has a field of a type private to its crate, so outside it no literal can be written
fn solve(script: &str, seed: Option<u64>) -> (Vec<String>, (u64, u64)) {
    let mut sat_knobs = SatKnobs::default();
    sat_knobs.rng_seed = seed;
    let mut context = Context::with_config(SolverConfig {
        sat_knobs,
        ..SolverConfig::default()
    });
    let out = context
        .execute_script(script)
        .expect("the cell should parse and run");
    let verdicts: Vec<String> = out
        .iter()
        .filter(|line| matches!(line.as_str(), "sat" | "unsat" | "unknown"))
        .cloned()
        .collect();
    let stats = context.stats();
    (verdicts, (stats.conflicts, stats.decisions))
}

#[test]
fn two_seeds_are_two_trajectories_and_one_seed_is_one() {
    let cell = lia_cell("");
    let counters = |seed| solve(&cell, seed);
    let (unseeded, k0) = counters(None);
    let (_, k0b) = counters(None);
    let (one, k1) = counters(Some(1));
    let (one_again, k1b) = counters(Some(1));
    let (two, k2) = counters(Some(2));
    let (named, kd) = counters(Some(DEFAULT_RNG_SEED));
    assert_eq!(unseeded, ["sat"], "the cell is satisfiable: {unseeded:?}");
    assert!(
        [&one, &one_again, &two, &named]
            .iter()
            .all(|v| *v == &unseeded),
        "every seed answers what the unseeded run answers: {one:?} {one_again:?} {two:?} {named:?}"
    );
    assert_ne!(k0, (0, 0), "the cell is searched, not propagated away");
    assert_eq!(k0, k0b, "one seed, one trajectory");
    assert_eq!(k1, k1b, "one seed, one trajectory");
    assert_ne!(k1, k2, "two seeds, two trajectories: {k1:?} vs {k2:?}");
    assert_ne!(k0, k1, "the default seed is a seed of its own");
    assert_eq!(
        k0, kd,
        "the default seed, named, is the unseeded trajectory"
    );
}

/// The instance's `:random-seed` option is applied over the configuration's
/// seed – it is set after the solver is built – and `0` is the default
/// stream there, so a configuration's seed never survives an instance that
/// names its own.
#[test]
fn the_instances_random_seed_option_is_applied_over_the_configurations() {
    let (plain, k_plain) = solve(&lia_cell(""), None);
    let (eleven, k11) = solve(&lia_cell("(set-option :random-seed 11)\n"), Some(1));
    let (twelve, k12) = solve(&lia_cell("(set-option :random-seed 12)\n"), Some(1));
    let (zero, k0) = solve(&lia_cell("(set-option :random-seed 0)\n"), Some(1));
    assert_eq!(eleven, plain);
    assert_eq!(twelve, plain);
    assert_eq!(zero, plain);
    assert_ne!(
        k11, k12,
        "two options, two trajectories: {k11:?} vs {k12:?}"
    );
    assert_ne!(k11, k0, "an option over a seed is the option's trajectory");
    assert_eq!(k0, k_plain, ":random-seed 0 is the default stream");
}
