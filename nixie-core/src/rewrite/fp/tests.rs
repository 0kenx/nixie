//! `tests`: tests for `fp`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn setup() -> (TermManager, RewriteContext, FpRewriter) {
    (TermManager::new(), RewriteContext::new(), FpRewriter::new())
}

#[test]
fn test_fp_neg_double() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let fp_sort = manager.sorts.float_sort(8, 24); // float32
    let x = manager.mk_var("x", fp_sort);
    let neg1 = manager.mk_fp_neg(x);
    let neg2 = manager.mk_fp_neg(neg1);

    let result = rewriter.rewrite(neg2, &mut ctx, &mut manager);
    assert!(result.was_rewritten());
    assert_eq!(result.term(), x);
}

#[test]
fn test_fp_abs_neg() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let fp_sort = manager.sorts.float_sort(8, 24);
    let x = manager.mk_var("x", fp_sort);
    let neg = manager.mk_fp_neg(x);
    let abs = manager.mk_fp_abs(neg);

    let result = rewriter.rewrite(abs, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::FpAbs(_)));
}

#[test]
fn test_fp_is_nan_true() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let nan = manager.mk_fp_nan(8, 24);
    let is_nan = manager.mk_fp_is_nan(nan);

    let result = rewriter.rewrite(is_nan, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::True));
}

#[test]
fn test_fp_is_inf_true() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let inf = manager.mk_fp_plus_infinity(8, 24);
    let is_inf = manager.mk_fp_is_infinite(inf);

    let result = rewriter.rewrite(is_inf, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::True));
}

#[test]
fn test_fp_add_inf_plus_symbolic_not_folded_to_inf() {
    // Regression test: `inf + x -> inf` used to fire for *any* `x` that
    // wasn't syntactically an infinity/NaN literal, including a plain
    // symbolic variable – unsound, since a model could assign that
    // variable NaN (inf + NaN = NaN, not inf).
    let (mut manager, mut ctx, mut rewriter) = setup();

    let fp_sort = manager.sorts.float_sort(8, 24);
    let x = manager.mk_var("x", fp_sort);
    let inf = manager.mk_fp_plus_infinity(8, 24);
    let add = manager.mk_fp_add(RoundingMode::RNE, inf, x);

    let result = rewriter.rewrite(add, &mut ctx, &mut manager);
    assert!(
        !result.was_rewritten(),
        "inf + <symbolic> must not be folded to inf"
    );
}

#[test]
fn test_fp_add_inf_plus_finite_literal_folds_to_inf() {
    // The rule must still fire for a genuinely finite operand.
    let (mut manager, mut ctx, mut rewriter) = setup();

    let inf = manager.mk_fp_plus_infinity(8, 24);
    let finite = manager.mk_fp_plus_zero(8, 24);
    let add = manager.mk_fp_add(RoundingMode::RNE, inf, finite);

    let result = rewriter.rewrite(add, &mut ctx, &mut manager);
    assert!(result.was_rewritten());
    assert_eq!(result.term(), inf);
}

#[test]
fn test_fp_div_symbolic_by_inf_not_folded_to_zero() {
    // Regression test: `x/inf -> 0` used to fire for any symbolic `x`.
    let (mut manager, mut ctx, mut rewriter) = setup();

    let fp_sort = manager.sorts.float_sort(8, 24);
    let x = manager.mk_var("x", fp_sort);
    let inf = manager.mk_fp_plus_infinity(8, 24);
    let div = manager.mk_fp_div(RoundingMode::RNE, x, inf);

    let result = rewriter.rewrite(div, &mut ctx, &mut manager);
    assert!(
        !result.was_rewritten(),
        "<symbolic>/inf must not be folded to 0"
    );
}

#[test]
fn test_fp_is_zero_true() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let zero = manager.mk_fp_plus_zero(8, 24);
    let is_zero = manager.mk_fp_is_zero(zero);

    let result = rewriter.rewrite(is_zero, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::True));
}

#[test]
fn test_fp_eq_nan() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let nan = manager.mk_fp_nan(8, 24);
    let eq = manager.mk_fp_eq(nan, nan);

    let result = rewriter.rewrite(eq, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::False));
}

#[test]
fn test_fp_eq_zeros() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let pos_zero = manager.mk_fp_plus_zero(8, 24);
    let neg_zero = manager.mk_fp_minus_zero(8, 24);
    let eq = manager.mk_fp_eq(pos_zero, neg_zero);

    let result = rewriter.rewrite(eq, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::True));
}
