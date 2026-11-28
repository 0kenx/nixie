//! `tests`: tests for `interp`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::chc::PredId;
use nixie_core::TermManager;

#[test]
fn test_interpolant_creation() {
    let mut terms = TermManager::new();
    let formula = terms.mk_var("p", terms.sorts.bool_sort);

    let interp = Interpolant::new(formula);
    assert_eq!(interp.formula, formula);
    assert_eq!(interp.vars.len(), 0);
    assert_eq!(interp.strength, 0);
}

#[test]
fn test_interpolant_with_vars() {
    let mut terms = TermManager::new();
    let x = terms.mk_var("x", terms.sorts.int_sort);
    let formula = terms.mk_var("p", terms.sorts.bool_sort);

    let interp = Interpolant::with_vars(formula, [x]);
    assert_eq!(interp.formula, formula);
    assert_eq!(interp.vars.len(), 1);
    assert_eq!(interp.vars[0], x);
}

#[test]
fn test_interpolation_context() {
    let pred = PredId::new(0);
    let mut ctx = InterpolationContext::new(pred);

    assert_eq!(ctx.pred(), pred);
    assert_eq!(ctx.cached_interpolants().len(), 0);

    let mut terms = TermManager::new();
    let formula = terms.mk_var("p", terms.sorts.bool_sort);
    let interp = Interpolant::new(formula);

    ctx.cache_interpolant(interp);
    assert_eq!(ctx.cached_interpolants().len(), 1);

    ctx.clear_cache();
    assert_eq!(ctx.cached_interpolants().len(), 0);
}

#[test]
fn test_interpolator() {
    let mut interpolator = Interpolator::new();
    let pred = PredId::new(0);

    let ctx = interpolator.context(pred);
    assert_eq!(ctx.pred(), pred);
}

#[test]
fn test_basic_interpolation() {
    // A = (x >= 5), B = (x <= 3): A ∧ B is UNSAT over the shared symbol x.
    // The validated Craig interpolant is A's shared literal (x >= 5), which
    // is verified to contradict B before being returned.
    let mut terms = TermManager::new();
    let mut interpolator = Interpolator::new();

    let x = terms.mk_var("x", terms.sorts.int_sort);
    let five = terms.mk_int(5);
    let three = terms.mk_int(3);
    let a = terms.mk_ge(x, five);
    let b = terms.mk_le(x, three);

    let result = interpolator.interpolate(&mut terms, a, b);
    let interp = result.expect("a valid interpolant exists for x>=5 / x<=3");
    assert_eq!(
        interp.formula, a,
        "the shared literal x>=5 is the interpolant"
    );
}

#[test]
fn test_interpolation_fails_closed_without_contradiction() {
    // Two independent boolean variables: A ∧ B is satisfiable, so there is
    // no Craig interpolant. The validated interpolator must fail closed
    // instead of returning an unvalidated projection.
    let mut terms = TermManager::new();
    let mut interpolator = Interpolator::new();

    let a = terms.mk_var("a", terms.sorts.bool_sort);
    let b = terms.mk_var("b", terms.sorts.bool_sort);

    let result = interpolator.interpolate(&mut terms, a, b);
    assert!(
        result.is_err(),
        "no interpolant exists when A ∧ B is satisfiable; must not fabricate one"
    );
}

#[test]
fn test_sequence_interpolation() {
    // An UNSAT trace over the shared symbol x: x>=5, x<=3, x>=0. Every
    // prefix/suffix split is UNSAT, so each position yields a validated
    // interpolant.
    let mut terms = TermManager::new();
    let mut interpolator = Interpolator::new();

    let x = terms.mk_var("x", terms.sorts.int_sort);
    let five = terms.mk_int(5);
    let three = terms.mk_int(3);
    let zero = terms.mk_int(0);
    let a0 = terms.mk_ge(x, five);
    let a1 = terms.mk_le(x, three);
    let a2 = terms.mk_ge(x, zero);

    let trace = vec![a0, a1, a2];
    let result = interpolator.sequence_interpolate(&mut terms, &trace);
    let interpolants = result.expect("each split of the UNSAT trace interpolates");
    assert_eq!(interpolants.len(), 2);
}

#[test]
fn test_empty_trace() {
    let mut terms = TermManager::new();
    let mut interpolator = Interpolator::new();

    let trace = vec![];
    let result = interpolator.sequence_interpolate(&mut terms, &trace);
    assert!(result.is_err());
}
