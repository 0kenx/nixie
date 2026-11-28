//! `tests`: tests for `preprocessing_core`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_tautology_detection() {
    let v0 = Var(0);
    let l0 = Lit::pos(v0);
    let l0_neg = Lit::neg(v0);

    // Tautology: x0 ∨ ~x0
    assert!(Preprocessor::is_tautology(&[l0, l0_neg]));

    // Not a tautology: x0 ∨ x0
    assert!(!Preprocessor::is_tautology(&[l0, l0]));
}

#[test]
fn test_pure_literal() {
    let mut clauses = ClauseDatabase::new();
    let v0 = Var(0);
    let v1 = Var(1);

    // Add clauses: (x0 ∨ x1), (x0)
    // x0 and x1 are pure (only positive)
    clauses.add_original([Lit::pos(v0), Lit::pos(v1)]);
    clauses.add_original([Lit::pos(v0)]);

    let mut prep = Preprocessor::new(2);
    let eliminated = prep.pure_literal_elimination(&mut clauses, &[]);

    assert_eq!(eliminated, 2);
}

#[test]
fn test_subsumption() {
    let mut clauses = ClauseDatabase::new();
    let v0 = Var(0);
    let v1 = Var(1);

    // Add clauses: (x0), (x0 ∨ x1)
    // First clause subsumes second
    clauses.add_original([Lit::pos(v0)]);
    clauses.add_original([Lit::pos(v0), Lit::pos(v1)]);

    let mut prep = Preprocessor::new(2);
    let eliminated = prep.subsumption_elimination(&mut clauses);

    assert_eq!(eliminated, 1);
}
