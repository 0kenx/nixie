//! `eliminate_quantifiers_tests`: tests for `optimize`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use crate::WasmSolver;

#[test]
fn eliminates_trivial_exists_true_to_true() {
    let mut solver = WasmSolver::new();
    let result = solver
        .eliminate_quantifiers("(exists ((y Int)) true)")
        .expect("trivial exists-true should eliminate to true");
    assert_eq!(result, "true");
}

#[test]
fn eliminates_trivial_forall_true_to_true() {
    let mut solver = WasmSolver::new();
    let result = solver
        .eliminate_quantifiers("(forall ((y Int)) true)")
        .expect("trivial forall-true should eliminate to true");
    assert_eq!(result, "true");
}

#[test]
fn quantifier_free_formula_passes_through_unchanged() {
    let mut solver = WasmSolver::new();
    let result = solver
        .eliminate_quantifiers("(> 1 0)")
        .expect("quantifier-free formula should pass through as-is");
    assert_eq!(result, "(> 1 0)");
}
