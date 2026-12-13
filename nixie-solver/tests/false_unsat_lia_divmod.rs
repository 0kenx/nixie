//! A false `unsat` on a satisfiable `QF_LIA` instance with two `div`/`mod`
//! definitions, and the conflict-core defect it exposed.
//!
//! Found through Spacer: on `aeval-benchmarks/multi-phase/split_18` and
//! `vmt-chc-benchmarks/conc/fib_bench_safe_v1` the frame check calls a cube
//! "blocked" that a fresh conjunction places in the frame, the child POB
//! learns nothing, and the search ends with `unknown` as "no progress".  The
//! frame's gated form solved under assumptions gave the same wrong `Unsat`
//! with the `mod` literal alone in its core; reduced, the plain conjunction
//! is wrong too.  The study is
//! `agent/memory/studies/2026-12-13-false-unsat-lia-divmod.md`.
//!
//! The cause is in the LIA search's conflict core: a free-variable sign
//! split cleared the collected conflict atoms on entering each branch, so a
//! split refuted by different atoms on its two sides exported only the last
//! side's, and the clause learned from it refuted satisfiable assignments
//! later.  Of the 221 theory conflicts this instance's run dumps, exactly one
//! had satisfiable antecedents (`NIXIE_THEORY_CONFLICT_DUMP`, each checked by
//! z3): six `div`/`mod` definitions and `mod` equalities, all satisfied by
//! `x = 4`.  The unit-level regression is
//! `nixie-theories`' `unsat_core_of_a_sign_split_covers_both_branches`.
//!
//! The instance below is the frame's cube and the lemmas that survived a
//! greedy reduction (`x = a`, `y = b`); z3 4.16.0 answers `sat` with
//! `x = 4`, `y = 8`.

use nixie_solver::{Context, SolverResult};

/// Run an SMT-LIB2 script and collect the sequence of sat/unsat/unknown tokens.
fn run_script(script: &str) -> Vec<SolverResult> {
    let mut ctx = Context::new();
    ctx.execute_script(script)
        .unwrap_or_default()
        .into_iter()
        .filter_map(|tok| match tok.trim() {
            "sat" => Some(SolverResult::Sat),
            "unsat" => Some(SolverResult::Unsat),
            "unknown" => Some(SolverResult::Unknown),
            _ => None,
        })
        .collect()
}

#[test]
fn two_divmod_definitions_with_model_four_are_sat() {
    let r = run_script(
        r#"
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (<= 1 x))
(assert (not (<= 17 (* x 2))))
(assert (not (<= 17 x)))
(assert (not (<= (+ y 1) 0)))
(assert (not (and (<= (* y 2) 15) (<= 17 (* x 4)))))
(assert (not (and (<= 17 (* x 2)) (<= 1 (mod x 16)))))
(assert (not (<= (* y 16) 15)))
(assert (not (<= (+ (* y 8) 1) 0)))
(assert (not (<= (+ (* y 4) 1) 0)))
(assert (not (<= (+ (* y 2) 1) 0)))
(assert (<= y 15))
(assert (<= 8 y))
(assert (<= 17 (* x 8)))
(assert (= 0 (mod (+ (* x 2) 8) 16)))
(check-sat)
"#,
    );
    assert_eq!(r, vec![SolverResult::Sat]);
}
