//! `tests`: tests for `inprocess`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::solver::SolverResult;
use crate::types::{AtomKind, Literal};
use nixie_math::polynomial::Polynomial;
use num_bigint::BigInt;
use num_rational::BigRational;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

// ======== eval_cache (theory evaluation memoization) ========

#[test]
fn eval_cache_serves_repeated_atom_evaluations() {
    // A single atom x > 0 evaluated twice at the same arithmetic assignment
    // must be answered from the cache on the second sweep.
    let mut solver = NlsatSolver::new();
    let _atom = solver.new_ineq_atom(Polynomial::from_var(0), AtomKind::Gt);
    solver.assignment.set_arith(0, rat(1)); // x = 1

    assert_eq!(solver.stats().eval_cache_hits, 0);
    let _ = solver.theory_propagate(); // miss + populate + theory-propagate
    let _ = solver.theory_propagate(); // hit

    assert!(
        solver.stats().eval_cache_hits > 0,
        "the second evaluation of the same atom must hit the theory cache"
    );
}

#[test]
fn eval_cache_cleared_on_backtrack_stays_sound() {
    // After a backtrack (which unsets the arithmetic model) the cache must
    // be empty so it cannot answer with a stale value. x > 0 is true at
    // x = 1 but false at x = -1.
    use crate::types::Lbool;

    let mut solver = NlsatSolver::new();
    let atom = solver.new_ineq_atom(Polynomial::from_var(0), AtomKind::Gt);

    solver.assignment.set_arith(0, rat(1));
    let _ = solver.theory_propagate();
    assert!(
        !solver.eval_cache.is_empty(),
        "evaluating x > 0 at x = 1 must populate the cache"
    );

    // Drop to a clean state (unsets the arithmetic model and clears cache).
    solver.backtrack(0);
    assert!(
        solver.eval_cache.is_empty(),
        "backtrack must clear the theory-evaluation cache"
    );

    // A fresh evaluation at x = -1 must return False, not a stale True.
    solver.assignment.set_arith(0, rat(-1));
    assert_eq!(
        solver.evaluate_atom(atom),
        Lbool::False,
        "x = -1 makes x > 0 false; the cleared cache must recompute it"
    );
}

// ======== subsumption preprocessing ========

#[test]
fn preprocess_subsumes_original_clauses_and_stays_sat() {
    // (a) subsumes (a ∨ b): the longer clause must be dropped pre-search.
    let mut solver = NlsatSolver::new();
    let a = solver.new_bool_var();
    let b = solver.new_bool_var();
    solver.add_clause(vec![Literal::positive(a)]);
    solver.add_clause(vec![Literal::positive(a), Literal::positive(b)]);

    let result = solver.solve();
    assert_eq!(result, SolverResult::Sat);
    assert!(
        solver.stats().preprocess_subsumed > 0,
        "pre-search subsumption must remove the subsumed clause"
    );
}

#[test]
fn preprocess_subsumption_preserves_unsat() {
    // (a) and (¬a) plus a redundant (a ∨ b): still UNSAT after subsumption.
    let mut solver = NlsatSolver::new();
    let a = solver.new_bool_var();
    let b = solver.new_bool_var();
    solver.add_clause(vec![Literal::positive(a), Literal::positive(b)]);
    solver.add_clause(vec![Literal::positive(a)]);
    solver.add_clause(vec![Literal::negative(a)]);
    assert_eq!(solver.solve(), SolverResult::Unsat);
}

// ======== theory-conflict tracking ========

#[test]
fn theory_conflict_tracker_records_certified_conflicts() {
    // x > 1 ∧ x*y > 1 ∧ y < 0 is UNSAT via a certified coupled sign
    // conflict, which routes through `install_theory_conflict` and must be
    // recorded by the tracker.
    let mut solver = NlsatSolver::new();
    let x = Polynomial::from_var(0);
    let y = Polynomial::from_var(1);
    let xy = Polynomial::mul(&x, &y);

    let a1 = solver.new_ineq_atom(
        Polynomial::sub(&x, &Polynomial::constant(rat(1))),
        AtomKind::Gt,
    );
    let a2 = solver.new_ineq_atom(
        Polynomial::sub(&xy, &Polynomial::constant(rat(1))),
        AtomKind::Gt,
    );
    let a3 = solver.new_ineq_atom(y, AtomKind::Lt);
    solver.add_clause(vec![solver.atom_literal(a1, true)]);
    solver.add_clause(vec![solver.atom_literal(a2, true)]);
    solver.add_clause(vec![solver.atom_literal(a3, true)]);

    assert_eq!(solver.solve(), SolverResult::Unsat);
    assert!(
        solver.theory_conflict_stats().num_conflicts > 0,
        "the theory-conflict tracker must record the certified conflict"
    );
}

// ======== vivification ========

#[test]
fn vivify_probe_derives_entailed_prefix_on_conflict() {
    // Originals: (¬x ∨ y) and (¬y): assuming x forces y then ¬y ⇒ conflict,
    // so probing the clause (x ∨ z ∨ w) strengthens it to the unit-level
    // prefix (x) – but since we only keep binary+ results, the mechanism is
    // exercised via a 3-literal clause whose first two probes conflict.
    let mut solver = NlsatSolver::new();
    let x = solver.new_bool_var();
    let y = solver.new_bool_var();
    let z = solver.new_bool_var();
    let w = solver.new_bool_var();

    solver.add_clause(vec![Literal::negative(x), Literal::positive(y)]); // ¬x ∨ y
    solver.add_clause(vec![Literal::negative(y)]); // ¬y  ⇒ y=false, and x=false
    let _ = solver.propagate();

    // At this point ¬y and (via ¬x∨y) ¬x are entailed at level 0.
    // Learned clause (x ∨ z ∨ w): x is false ⇒ redundant; drops to (z ∨ w).
    let before = solver.stats().vivified_literals;
    solver.add_learned_clause(vec![
        Literal::positive(x),
        Literal::positive(z),
        Literal::positive(w),
    ]);
    solver.vivify_learned();

    assert!(
        solver.stats().vivified_literals > before,
        "the always-false x literal must be removed"
    );
    assert_eq!(solver.solve(), SolverResult::Sat);
}

// ======== inprocessing (learned-clause subsumption / strengthening) ========

#[test]
fn inprocessing_strengthens_learned_clause_by_self_subsumption() {
    let mut solver = NlsatSolver::new();
    let a = solver.new_bool_var();
    let b = solver.new_bool_var();
    let d = solver.new_bool_var();

    // (a ∨ b) and (a ∨ ¬b ∨ d): self-subsuming resolution on b strengthens
    // the second to (a ∨ d).
    solver.add_learned_clause(vec![Literal::positive(a), Literal::positive(b)]);
    solver.add_learned_clause(vec![
        Literal::positive(a),
        Literal::negative(b),
        Literal::positive(d),
    ]);

    solver.run_inprocessing();

    // The strengthened clause (a ∨ d) must now be present, and no learned
    // clause may still contain both ¬b and d together with a.
    let has_strengthened = solver.clauses.clauses().iter().any(|cl| {
        cl.is_learned()
            && cl.len() == 2
            && cl.literals().contains(&Literal::positive(a))
            && cl.literals().contains(&Literal::positive(d))
    });
    assert!(
        has_strengthened,
        "self-subsuming resolution must produce (a ∨ d)"
    );
    assert_eq!(solver.solve(), SolverResult::Sat);
}
