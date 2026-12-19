//! Certified mode on conflicts that only the integers see: feasible over the
//! rationals, so beyond any Farkas certificate, and certified through cuts
//! (`nixie-proof/src/farkas.rs`, `nixie-solver/src/solver/certification/lia.rs`).

use nixie_solver::Context;

fn certified(script: &str) -> (Vec<String>, Option<String>) {
    let mut ctx = Context::new();
    ctx.require_certified_mode();
    let out = ctx
        .execute_script(script)
        .expect("a well-formed script executes");
    let reason = ctx.certification_failure().map(str::to_owned);
    (out, reason)
}

#[test]
fn a_parity_conflict_certifies_unsat() {
    let (out, reason) = certified(
        "(set-logic QF_LIA) (declare-const x Int) (declare-const y Int) (declare-const z Int)
        (assert (= x (+ (* 2 y) 1))) (assert (= x (* 2 z))) (check-sat)",
    );
    assert_eq!(out, vec!["unsat"]);
    assert!(reason.is_none(), "{reason:?}");
}

#[test]
fn an_equality_whose_gcd_divides_no_solution_certifies_unsat() {
    let (out, reason) = certified(
        "(set-logic QF_LIA) (declare-const x Int) (declare-const y Int)
        (assert (= (+ (* 3 x) (* 3 y)) 1)) (check-sat)",
    );
    assert_eq!(out, vec!["unsat"]);
    assert!(reason.is_none(), "{reason:?}");
}

#[test]
fn three_equalities_combine_into_one_cut() {
    // `check/int_incompleteness3.smt2`: `x1 + x2 = 8`, `x1 = 3x3`, `x2 = 6x4`.
    let (out, _) = certified(
        "(set-logic QF_LIA) (declare-const x1 Int) (declare-const x2 Int)
        (declare-const x3 Int) (declare-const x4 Int)
        (assert (and (= (+ x1 x2) 8) (= x1 (* 3 x3)) (= x2 (* 6 x4))))
        (check-sat)",
    );
    assert_eq!(out, vec!["unsat"]);
}

#[test]
fn a_cut_lemma_of_the_smt_lib_family_certifies_unsat() {
    // `cut_lemmas/10-vars/cut_lemma_01_001.smt2` as it stands.
    let (out, reason) = certified(
        "(set-logic QF_LIA) (declare-fun x3 () Int) (declare-fun x4 () Int)
        (declare-fun x7 () Int) (declare-fun x8 () Int)
        (assert (and (not (>= (+ (* x4 2) (+ (* x7 (- 2)) (* x8 (- 2)))) 2))
          (and (and (not (<= 1 x4)) (<= (+ (+ (+ (- x3) x8) (* x4 (- 2))) x7) (- 1)))
               (<= (+ (+ x3 x8) x7) 0))))
        (check-sat)",
    );
    assert_eq!(out, vec!["unsat"], "{reason:?}");
}

#[test]
fn a_conflict_of_mod_atoms_stays_unknown() {
    // `mod` is not a linear atom: no certificate of this form exists for it,
    // and the gate fails closed.
    let (out, reason) = certified(
        "(set-logic QF_LIA) (declare-const x Int)
        (assert (= (mod x 2) 1)) (assert (= (mod x 2) 0)) (check-sat)",
    );
    assert_eq!(out, vec!["unknown"]);
    assert!(
        reason.as_deref().is_some_and(|r| r.contains("consistent")),
        "{reason:?}"
    );
}
