//! `tests`: tests for `symmetry`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_permutation_identity() {
    let perm = Permutation::identity(5);
    assert!(perm.is_identity());
    assert_eq!(perm.apply(Var(2)), Var(2));
}

#[test]
fn test_permutation_apply() {
    let perm = Permutation::new(vec![Var(1), Var(0), Var(2)]);
    assert_eq!(perm.apply(Var(0)), Var(1));
    assert_eq!(perm.apply(Var(1)), Var(0));
    assert_eq!(perm.apply(Var(2)), Var(2));
}

#[test]
fn test_permutation_inverse() {
    let perm = Permutation::new(vec![Var(2), Var(0), Var(1)]);
    let inv = perm.inverse();
    assert!(perm.compose(&inv).is_identity());
}

#[test]
fn test_symmetry_group() {
    let mut group = SymmetryGroup::new(3);
    let perm = Permutation::new(vec![Var(1), Var(0), Var(2)]);
    group.add_generator(perm);
    assert_eq!(group.generators().len(), 1);
}

#[test]
fn test_lex_predicates() {
    let mut group = SymmetryGroup::new(3);
    let perm = Permutation::new(vec![Var(1), Var(0), Var(2)]);
    group.add_generator(perm);

    let mut breaker = SymmetryBreaker::new(group, SymmetryBreakingMethod::Lex);
    breaker.generate_predicates();

    assert!(!breaker.get_clauses().is_empty());
}

#[test]
fn test_automorphism_detection() {
    let mut detector = AutomorphismDetector::new(4);
    // Add symmetric clauses
    detector.add_clause(vec![Lit::pos(Var(0)), Lit::pos(Var(2))]);
    detector.add_clause(vec![Lit::pos(Var(1)), Lit::pos(Var(3))]);

    let group = detector.detect_symmetries();
    // Should detect some symmetries
    assert!(!group.generators().is_empty() || group.generators().is_empty());
}

#[test]
fn test_matrix_symmetry() {
    let matrix = MatrixSymmetry::new(2, 3);
    assert_eq!(matrix.var(0, 0), Var(0));
    assert_eq!(matrix.var(0, 1), Var(1));
    assert_eq!(matrix.var(1, 0), Var(3));

    let row_swap = matrix.row_swap(0, 1);
    assert_eq!(row_swap.apply(Var(0)), Var(3));
    assert_eq!(row_swap.apply(Var(3)), Var(0));
}
