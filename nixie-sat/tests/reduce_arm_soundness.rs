//! Soundness regression: the cadical-reduce study arms once produced a
//! wrong UNSAT on this satisfiable instance through two independent leaks,
//! both in the reduce port's deletion of clauses the trail/BIG still
//! reference:
//!
//! 1. The reason-protection check read `lits[0]` only (valid for
//!    watch-propagated clauses, where propagate assigns `clause[0]`), but
//!    BIG-propagated binaries can have their implied literal at either
//!    position – the guard missed them and the clause was deleted while a
//!    trail literal still recorded it as reason.
//! 2. Deleting a binary without purging its implication-graph edges left a
//!    stale BIG edge that kept propagating implications of the deleted
//!    clause (the binary loop never consults the deleted flag) and
//!    re-recorded dead reasons.
//!
//! Reproducer: `constraints_17_0.4_1.sanitized.cnf` (SAT per z3 and kissat)
//! returned Unsat under `NIXIE_CADICAL_REDUCE_NULL=1` / `NIXIE_REDUCE_BY_USED=1`
//! / `NIXIE_REDUCE_ADAPT=1` before the fix (2026-09-02).

use nixie_sat::{ConfigPreset, DimacsParser, SatKnobs, Solver, SolverResult};

fn solve(knobs: SatKnobs) -> SolverResult {
    let mut config = ConfigPreset::CaDiCaL.config();
    config.knobs = knobs;
    let mut solver = Solver::with_config(config);
    let mut parser = DimacsParser::new();
    // The fixture is tracked xz-compressed (28.8 MB plain; no file over
    // 1 MB is in git – issue #70); the corpus loader decompresses it.
    let cnf =
        nixie_testcorpus::read("nixie-sat/tests/fixtures/constraints_17_0.4_1.sanitized.cnf.xz");
    parser
        .parse_reader(std::io::BufReader::new(cnf.as_bytes()), &mut solver)
        .expect("parse constraints_17");
    solver.solve()
}

#[test]
fn adaptive_reduce_never_yields_wrong_unsat() {
    let knobs = SatKnobs {
        reduce_adapt: true,
        ..Default::default()
    };
    assert_eq!(solve(knobs), SolverResult::Sat);
}

#[test]
fn usage_ranked_reduce_never_yields_wrong_unsat() {
    let knobs = SatKnobs {
        reduce_by_used: true,
        ..Default::default()
    };
    assert_eq!(solve(knobs), SolverResult::Sat);
}

#[test]
fn glue_ranked_reduce_never_yields_wrong_unsat() {
    let knobs = SatKnobs {
        cadical_reduce: true,
        ..Default::default()
    };
    assert_eq!(solve(knobs), SolverResult::Sat);
}

#[test]
fn random_null_reduce_never_yields_wrong_unsat_on_constraints_17() {
    let knobs = SatKnobs {
        cadical_reduce_null: true,
        ..Default::default()
    };
    assert_eq!(solve(knobs), SolverResult::Sat);
}
