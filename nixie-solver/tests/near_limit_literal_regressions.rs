//! Regressions for integer literals that *fit* `i64` but sit near its
//! limits: the sibling of `arith_wide_literal_regressions.rs`, which is about
//! literals beyond it.  Every goal here aborted the process on `main`
//! (2026-12-25; ADR 0032 makes the overflow a stop rather than a wrap), and
//! the first three are two atoms long.  The study is
//! `agent/memory/studies/2026-12-25-near-limit-constants.md`.
//!
//! The contract pinned is two things: the goal is answered - any answer,
//! never a stop - and an answer of `sat` or `unsat` is the one z3 gives.
//! `unknown` is always allowed: it is what the tree does with arithmetic it
//! cannot do, and an improvement that turns one into a verdict must not fail
//! this file.

use nixie_solver::{Context, SolverResult};

fn answers(script: &str, z3: SolverResult) {
    let mut ctx = Context::new();
    let out = ctx
        .execute_script(script)
        .expect("the script executes cleanly");
    assert_eq!(out.len(), 1, "exactly one check-sat in the script");
    let result = match out[0].as_str() {
        "sat" => SolverResult::Sat,
        "unsat" => SolverResult::Unsat,
        _ => SolverResult::Unknown,
    };
    assert!(
        result == z3 || result == SolverResult::Unknown,
        "answered {result:?} where z3 answers {z3:?}"
    );
}

#[test]
fn a_near_limit_goal_answers_1() {
    // On `main` this died in `patch_basic_column`: the dependency's `floor` of a numerator within a few units of `i64::MIN`.
    // z3: sat.
    let script = r#"(set-logic QF_LIA)
(declare-fun v0 () Int)
(declare-fun v1 () Int)
(declare-fun v2 () Int)
(assert (<= (+ (* 7 v0) (* 4 v1) (* 8 v2)) -9223372036854775807))
(assert (>= v0 0))
(check-sat)
"#;
    answers(script, SolverResult::Sat);
}

#[test]
fn a_near_limit_goal_answers_2() {
    // On `main` this died in the same frame.
    // z3: sat.
    let script = r#"(set-logic QF_LIA)
(declare-fun v0 () Int)
(declare-fun v1 () Int)
(assert (<= (+ (* 5 v0) (* 5 v1)) 4611686018427387905))
(assert (<= (+ (* 3 v0) (* 4 v1)) -9223372036854775807))
(check-sat)
"#;
    answers(script, SolverResult::Sat);
}

#[test]
fn a_near_limit_goal_answers_3() {
    // On `main` this died in the same frame.
    // z3: sat.
    let script = r#"(set-logic QF_LIA)
(declare-fun v0 () Int)
(declare-fun v1 () Int)
(assert (<= (+ (* 9 v0) (* 3 v1)) -9223372036854775807))
(assert (>= v0 0))
(check-sat)
"#;
    answers(script, SolverResult::Sat);
}

#[test]
fn a_near_limit_goal_answers_4() {
    // On `main` this died in `add_eq`: the negation of a constant of `i64::MIN`.
    // z3: sat.
    let script = r#"(set-logic QF_LIA)
(declare-fun v0 () Int)
(declare-fun v1 () Int)
(assert (>= v0 0))
(assert (= (+ v0 v1) (- 9223372036854775808)))
(check-sat)
"#;
    answers(script, SolverResult::Sat);
}

/// The one goal of the fuzzer's seed that the tree answered wrongly: `unsat`
/// where z3 has a model (checked by hand in exact integers).  The row behind
/// an atom's slack detached from its defining row - constants near 2^62 - and
/// the LP was refuted through it; the simplex's atom-row canary saw it in a
/// debug build and stopped, and in release nothing stood between the row and
/// the verdict.  A refutation that names a detached row answers `unknown` in
/// every build now.
#[test]
fn a_refutation_through_a_detached_row_is_unknown_not_unsat() {
    let script = r#"(set-logic QF_LIA)
(declare-fun v0 () Int)
(declare-fun v1 () Int)
(declare-fun v2 () Int)
(declare-fun v3 () Int)
(assert (> (+ (* 1 v0) (* 1 v1) (* 99 v2) (* 2 v3)) 4611686018427387904))
(assert (= (+ (* 7 v0) (* 3 v1) (* 49 v2) (* 7 v3)) 85))
(assert (< (+ (* 3 v0) (* 7 v1) (* 5 v2) (* 99 v3) -1) 4611686018427387905))
(assert (= (+ (* 51 v0) (* 49 v1) (* 5 v2) (* -3 v3)) -473529655329))
(assert (= (+ (* 2 v0) (* 3 v1) (* 49 v2) (* 3 v3) -9223372036854772917) -9223372036854775806))
(assert (>= v0 0))
(assert (not (= v1 v0)))
(check-sat)
"#;
    answers(script, SolverResult::Sat);
}

/// The relaxation engine and the model search, reached through the whole
/// pipeline (they need the nonlinear dispatch, hence the gate).
#[cfg(feature = "nlsat")]
mod nonlinear {
    use super::*;

    #[test]
    fn a_near_limit_nonlinear_goal_answers_1() {
        // On `main` this died in `build` of the model search: a left side near `i64::MIN` against a right side near `i64::MAX`.
        // z3: sat.
        let script = r#"(set-logic QF_NIA)
    (declare-fun v0 () Int)
    (declare-fun v1 () Int)
    (assert (< (+ (* 1 v0) (* 5 v1) (* 51 v1 v0) -9223372036854775807) -4611686018427387904))
    (assert (<= (+ (* 99 v0) (* -3 v1) 1) -9223372036854775807))
    (assert (>= (+ (* 51 v0) (* 99 v1) (* 7 v1 v0) 1) 4611686018427387904))
    (assert (= (+ (* -7 v0) (* -1 v1)) -9223372036854775807))
    (assert (>= v1 0))
    (assert (<= v0 9223372036854775805))
    (check-sat)
    "#;
        answers(script, SolverResult::Sat);
    }

    #[test]
    fn a_near_limit_nonlinear_goal_answers_2() {
        // On `main` this died in `bounded_concrete_search`: the product of the spans.
        // z3: sat.
        let script = r#"(set-logic QF_NIA)
    (declare-fun v0 () Int)
    (declare-fun v1 () Int)
    (declare-fun v2 () Int)
    (declare-fun v3 () Int)
    (assert (<= (+ (* -7 v0) (* -7 v1) (* 49 v2) (* 1 v3) -1) -9223372036854775806))
    (assert (< (+ (* 5 v0) (* 9 v1) (* 5 v2) (* -7 v3) (* 99 v3 v0) -1) 9223372036854775805))
    (assert (>= (+ (* 3 v0) (* 7 v1) (* 5 v2) (* 49 v3) (* 99 v3 v1) -1) -9223372036854775807))
    (assert (not (= v0 v2)))
    (assert (<= v0 9223372036854775807))
    (check-sat)
    "#;
        answers(script, SolverResult::Sat);
    }

    #[test]
    fn a_near_limit_nonlinear_goal_answers_3() {
        // On `main` this died in `bounded_concrete_search`: the window's ends.
        // z3: sat.
        let script = r#"(set-logic QF_NIA)
    (declare-fun v0 () Int)
    (declare-fun v1 () Int)
    (assert (<= (+ (* 1 v0) (* 49 v1)) -9223372036854775807))
    (assert (>= (+ (* 3 v0) (* 51 v1) (* -1 v1 v0)) 134811053020))
    (assert (>= v1 0))
    (check-sat)
    "#;
        answers(script, SolverResult::Sat);
    }

    #[test]
    fn a_near_limit_nonlinear_goal_answers_5() {
        // On `main` this died in `repair_and_verify`: `floor` of the rounded model.
        // z3: sat.
        let script = r#"(set-logic QF_NIA)
    (declare-fun v0 () Int)
    (declare-fun v1 () Int)
    (declare-fun v2 () Int)
    (assert (< (+ (* 7 v0) (* 49 v1) (* 2 v2) (* 1 v1 v2) -1) 9223372036854774346))
    (assert (> (+ (* 5 v0) (* -1 v1) (* 7 v2) (* 51 v1 v2) 1) 4611686018427387905))
    (assert (< (+ (* 51 v0) (* 3 v1) (* 2 v2)) 9223372036854775805))
    (assert (<= (+ (* 3 v0) (* 49 v1) (* 3 v2) (* -1 v0 v1) -1) 4611686018427387904))
    (assert (>= (+ (* 49 v0) (* 7 v1) (* 7 v2) (* 99 v0 v2)) 55))
    (assert (<= v0 4611686018427387905))
    (check-sat)
    "#;
        answers(script, SolverResult::Sat);
    }

    #[test]
    fn a_near_limit_nonlinear_goal_answers_6() {
        // On `main` this died in `round_int_model`: the same.
        // z3: sat.
        let script = r#"(set-logic QF_NIA)
    (declare-fun v0 () Int)
    (declare-fun v1 () Int)
    (declare-fun v2 () Int)
    (assert (= (+ (* 3 v0) (* 49 v1) (* 51 v2) (* -1 v1 v2)) 9223372036854775806))
    (assert (< (+ (* 51 v0) (* 51 v1) (* 99 v2) -1) 9223372036854775807))
    (assert (>= v1 0))
    (check-sat)
    "#;
        answers(script, SolverResult::Sat);
    }

    #[test]
    fn a_near_limit_nonlinear_goal_answers_7() {
        // On `main` this died in `branch_and_bound_balanced`: the dependency's
        // `ceil` of a model value near `i64::MAX`.
        // z3: sat.
        let script = r#"(set-logic QF_NIA)
(declare-fun v0 () Int)
(declare-fun v1 () Int)
(declare-fun v2 () Int)
(assert (> (+ (* 5 v0) (* 5 v1) (* 1 v2) (* 1 v1 v2)) 9223372036854775806))
(assert (<= (+ (* -3 v0) (* 1 v1) (* 3 v2) (* 2 v2 v1)) -63))
(assert (>= v2 0))
(assert (not (= v0 v2)))
(check-sat)
"#;
        answers(script, SolverResult::Sat);
    }
}
