//! `tests`: tests for `kitten`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// External literal helper: DIMACS-style signed var → kitten code.
fn elit(lit: i32) -> u32 {
    let var = lit.unsigned_abs() - 1;
    2 * var + u32::from(lit < 0)
}

#[test]
fn kitten_solves_sat_and_unsat() {
    let mut k = Kitten::new();
    k.track_antecedents();
    // (1 ∨ 2) ∧ (¬1 ∨ 2) ∧ (¬2)
    k.clause(&[elit(1), elit(2)]);
    k.clause(&[elit(-1), elit(2)]);
    k.unit(elit(-2));
    assert_eq!(k.solve(), KittenResult::Inconsistent);
    // Values/flip are invalid now; a fresh SAT check after clear.
    k.clear();
    k.track_antecedents();
    k.clause(&[elit(1), elit(2)]);
    assert_eq!(k.solve(), KittenResult::Satisfied);
    let v1 = k.value(elit(1));
    let v2 = k.value(elit(2));
    assert!(v1 > 0 || v2 > 0, "at least one of x1/x2 true");
}

#[test]
fn kitten_unit_and_binary_apis() {
    let mut k = Kitten::new();
    k.unit(elit(1));
    k.binary(elit(2), elit(3));
    assert_eq!(k.solve(), KittenResult::Satisfied);
    assert_eq!(k.value(elit(1)), 1);
    assert_eq!(k.fixed(elit(1)), 1);
}

#[test]
fn kitten_assumptions_and_failed() {
    let mut k = Kitten::new();
    // x1 ∧ (¬1 ∨ ¬2): assuming 1 and 2 together is unsat.
    k.unit(elit(1));
    k.clause(&[elit(-1), elit(-2)]);
    k.assume(elit(2));
    assert_eq!(k.solve(), KittenResult::Inconsistent);
    // Status 20: the failed assumption is visible.
    assert!(k.failed(elit(2)));
    // Re-solve without assumptions.
    assert_eq!(k.solve(), KittenResult::Satisfied);
    assert_eq!(k.value(elit(1)), 1);
}

#[test]
fn kitten_clausal_core_of_unsat() {
    let mut k = Kitten::new();
    k.track_antecedents();
    // A tiny unsat formula needing learning:
    // (1∨2) (1∨¬2) (¬1∨2) (¬1∨¬2)
    k.clause(&[elit(1), elit(2)]);
    k.clause(&[elit(1), elit(-2)]);
    k.clause(&[elit(-1), elit(2)]);
    k.clause(&[elit(-1), elit(-2)]);
    assert_eq!(k.solve(), KittenResult::Inconsistent);
    let mut learned = 0u64;
    let original = k.compute_clausal_core(&mut learned);
    assert_eq!(original, 4, "all four originals are in the core");
    let mut clauses = 0usize;
    let mut saw_empty = false;
    k.traverse_core_clauses(|_learned, lits| {
        if lits.is_empty() {
            // The final learned empty clause closing the refutation.
            saw_empty = true;
        }
        clauses += 1;
    });
    assert!(saw_empty, "the core terminates in the empty clause");
    assert_eq!(clauses, 4 + learned as usize);
}

#[test]
fn kitten_flip_literal_in_sat_model() {
    let mut k = Kitten::new();
    // (1 ∨ 2): a model satisfies one of them; flipping a true
    // non-fixed literal must keep the model valid or fail safely.
    k.clause(&[elit(1), elit(2)]);
    assert_eq!(k.solve(), KittenResult::Satisfied);
    let flipped_ok = k.flip_literal(elit(1)) || k.flip_literal(elit(-1));
    // Root-level assigned literals cannot flip; here nothing is
    // fixed, so one polarity flips.
    assert!(flipped_ok);
    // The model still satisfies the clause.
    let v1 = k.value(elit(1));
    let v2 = k.value(elit(2));
    assert!(v1 > 0 || v2 > 0);
}

#[test]
fn kitten_phase_and_shuffle_control() {
    let mut k = Kitten::new();
    for v in 1..=20 {
        k.binary(elit(v), elit(v + 1));
    }
    k.randomize_phases();
    k.flip_phases();
    k.shuffle_clauses();
    assert_eq!(k.solve(), KittenResult::Satisfied);
}

#[test]
fn kitten_tick_budget_returns_unknown() {
    let mut k = Kitten::new();
    // A satisfiable formula that needs decisions: free binary
    // implications that never conflict.
    for i in 1..=30u32 {
        let a = 2 * i;
        let b = 2 * (i + 1);
        k.clause(&[a, b]);
        k.clause(&[a ^ 1, b ^ 1]);
    }
    // Budget of 0 ticks: any decision aborts as Unknown.
    k.set_ticks_limit_delta(0);
    assert_eq!(k.solve(), KittenResult::Unknown);
    // Unlimited budget solves it.
    k.no_ticks_limit();
    assert_eq!(k.solve(), KittenResult::Satisfied);
}

#[test]
fn kitten_clear_resets_problem() {
    let mut k = Kitten::new();
    k.unit(elit(1));
    assert_eq!(k.solve(), KittenResult::Satisfied);
    k.clear();
    k.track_antecedents();
    // Fresh (empty) formula: satisfied immediately.
    assert_eq!(k.solve(), KittenResult::Satisfied);
}

#[test]
fn kitten_id_and_exception_clause_form() {
    let mut k = Kitten::new();
    k.track_antecedents();
    // The id+exception form drops the excepted literal and tags the
    // clause id: encode (1 ∨ 2 ∨ 3) minus 2 with id 42.
    k.clause_with_id_and_exception(42, &[elit(1), elit(2), elit(3)], elit(2));
    k.unit(elit(-1));
    k.unit(elit(-3));
    assert_eq!(k.solve(), KittenResult::Inconsistent);
    let mut learned = 0u64;
    let original = k.compute_clausal_core(&mut learned);
    assert_eq!(original, 3);
}
