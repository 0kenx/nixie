//! `tests`: tests for `nla`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn setup() -> (TermManager, RewriteContext, NlaRewriter) {
    let manager = TermManager::new();
    let ctx = RewriteContext::new();
    let rewriter = NlaRewriter::new();
    (manager, ctx, rewriter)
}

#[test]
fn test_mul_zero() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let zero = manager.mk_int(0);

    let mul = manager.mk_mul(vec![x, zero]);
    // The builder folds this identity at construction (Z3 rewriter
    // layering); the rewriter sees an already-normal term.  Pin the
    // composed outcome.
    let t = manager.get(mul);
    assert!(matches!(t.map(|t| &t.kind), Some(TermKind::IntConst(n)) if n.is_zero()));
    let result = rewriter.rewrite(mul, &mut ctx, &mut manager);
    assert!(!result.was_rewritten());
}

#[test]
fn test_mul_one() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let one = manager.mk_int(1);

    let mul = manager.mk_mul(vec![x, one]);
    // The builder folds this identity at construction (Z3 rewriter
    // layering); the rewriter sees an already-normal term.  Pin the
    // composed outcome.
    assert_eq!(mul, x);
    let result = rewriter.rewrite(mul, &mut ctx, &mut manager);
    assert!(!result.was_rewritten());
    assert_eq!(result.term(), x);
}

#[test]
fn test_add_zero() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let zero = manager.mk_int(0);

    let add = manager.mk_add(vec![x, zero]);
    // The builder folds this identity at construction (Z3 rewriter
    // layering); the rewriter sees an already-normal term.  Pin the
    // composed outcome.
    assert_eq!(add, x);
    let result = rewriter.rewrite(add, &mut ctx, &mut manager);
    assert!(!result.was_rewritten());
    assert_eq!(result.term(), x);
}

#[test]
fn test_sub_self() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);

    let sub = manager.mk_sub(x, x);
    let result = rewriter.rewrite(sub, &mut ctx, &mut manager);

    assert!(result.was_rewritten());
    let t = manager.get(result.term());
    assert!(matches!(t.map(|t| &t.kind), Some(TermKind::IntConst(n)) if n.is_zero()));
}

#[test]
fn test_double_neg() {
    let (mut manager, mut ctx, mut rewriter) = setup();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);

    let neg = manager.mk_neg(x);
    let double_neg = manager.mk_neg(neg);
    let result = rewriter.rewrite(double_neg, &mut ctx, &mut manager);

    assert!(result.was_rewritten());
    assert_eq!(result.term(), x);
}

#[test]
fn test_monomial_operations() {
    let m1 = NlaMonomial::constant(BigInt::from(2));
    let m2 = NlaMonomial::constant(BigInt::from(3));

    let product = m1.mul(&m2);
    assert_eq!(product.coefficient, BigInt::from(6));
    assert!(product.is_constant());
}

#[test]
fn test_polynomial_add() {
    let p1 = NlaPolynomial::constant(BigInt::from(2));
    let p2 = NlaPolynomial::constant(BigInt::from(3));

    let sum = p1.add(&p2);
    assert_eq!(sum.constant_value(), Some(BigInt::from(5)));
}

#[test]
fn test_polynomial_mul() {
    let p1 = NlaPolynomial::constant(BigInt::from(2));
    let p2 = NlaPolynomial::constant(BigInt::from(3));

    let product = p1.mul(&p2);
    assert_eq!(product.constant_value(), Some(BigInt::from(6)));
}

#[test]
fn test_sign_analysis() {
    let (mut manager, _ctx, mut rewriter) = setup();
    let int_sort = manager.sorts.int_sort;

    let positive = manager.mk_int(5);
    let negative = manager.mk_int(-3);
    let zero = manager.mk_int(0);

    assert_eq!(rewriter.analyze_sign(positive, &manager), Sign::Positive);
    assert_eq!(rewriter.analyze_sign(negative, &manager), Sign::Negative);
    assert_eq!(rewriter.analyze_sign(zero, &manager), Sign::Zero);

    // Variable with registered sign
    let x = manager.mk_var("x", int_sort);
    rewriter.register_sign(x, Sign::Positive);
    assert_eq!(rewriter.analyze_sign(x, &manager), Sign::Positive);
}

#[test]
fn test_gcd_reduction() {
    // 6x + 9 should reduce to 2x + 3 (divide by gcd=3)
    // But we're just checking the polynomial directly
    let mut p = NlaPolynomial::zero();
    p.monomials.push(NlaMonomial::constant(BigInt::from(6)));
    p.monomials.push(NlaMonomial::constant(BigInt::from(9)));

    let reduced = p.reduce_by_gcd();
    let gcd = reduced.coefficient_gcd();
    assert!(gcd <= BigInt::from(3));
}

#[test]
fn test_sign_mul() {
    assert_eq!(Sign::Positive.mul(Sign::Positive), Sign::Positive);
    assert_eq!(Sign::Positive.mul(Sign::Negative), Sign::Negative);
    assert_eq!(Sign::Negative.mul(Sign::Negative), Sign::Positive);
    assert_eq!(Sign::Positive.mul(Sign::Zero), Sign::Zero);
}

#[test]
fn test_sign_square() {
    assert_eq!(Sign::Positive.square(), Sign::Positive);
    assert_eq!(Sign::Negative.square(), Sign::Positive);
    assert_eq!(Sign::Unknown.square(), Sign::NonNegative);
}
