//! `tests`: tests for `ctg`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_ctg_strengthener_creation() {
    let mut terms = TermManager::new();
    let system = ChcSystem::new();
    let _ctg = CtgStrengthener::new(&mut terms, &system);
}

#[test]
fn test_ctg_result() {
    let mut terms = TermManager::new();
    let x = terms.mk_var("x", terms.sorts.int_sort);
    let y = terms.mk_var("y", terms.sorts.int_sort);

    let mut result = CtgResult::new(vec![x]);
    assert_eq!(result.lemma.len(), 1);
    assert!(!result.is_inductive);

    result.added.push(y);
    result.is_inductive = true;

    assert!(result.is_inductive);
    assert_eq!(result.added.len(), 1);
}

#[test]
fn test_ctg_result_to_formula() {
    use nixie_core::TermKind;

    let mut terms = TermManager::new();
    let x = terms.mk_var("x", terms.sorts.int_sort);
    let y = terms.mk_var("y", terms.sorts.int_sort);

    let result = CtgResult::new(vec![x, y]);
    let formula = result.to_formula(&mut terms);

    // Should be a conjunction
    if let Some(term) = terms.get(formula) {
        assert!(matches!(term.kind, TermKind::And(_)));
    }
}
