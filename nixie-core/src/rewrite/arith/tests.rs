//! `tests`: tests for `arith`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;

fn setup() -> (TermManager, RewriteContext, ArithRewriter) {
    (
        TermManager::new(),
        RewriteContext::new(),
        ArithRewriter::new(),
    )
}

#[test]
fn test_add_zero() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    // The builder itself folds `x + 0` to `x` at construction (Z3's
    // rewriter layering), so the rewriter sees an already-normal term.
    // Pin the composed outcome.
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let zero = manager.mk_int(0);
    let add = manager.mk_add([x, zero]);
    assert_eq!(add, x);

    let result = rewriter.rewrite(add, &mut ctx, &mut manager);
    assert!(!result.was_rewritten());
    assert_eq!(result.term(), x);
}

#[test]
fn test_add_constants() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    // The builder folds numeral sums exactly at construction now, so
    // `(+ 2 3)` never survives as an Add for the rewriter to fold; pin
    // the composed outcome (the value, either way, is 5).
    let two = manager.mk_int(2);
    let three = manager.mk_int(3);
    let add = manager.mk_add([two, three]);

    let t = manager.get(add).expect("term should exist");
    assert!(matches!(&t.kind, TermKind::IntConst(n) if n == &BigInt::from(5)));

    let result = rewriter.rewrite(add, &mut ctx, &mut manager);
    assert!(!result.was_rewritten());
}

#[test]
fn test_mul_zero() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    // The builder folds `x * 0` to `0` at construction; pin the composed
    // outcome.
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let zero = manager.mk_int(0);
    let mul = manager.mk_mul([x, zero]);

    let t = manager.get(mul).expect("term should exist");
    assert!(matches!(&t.kind, TermKind::IntConst(n) if n == &BigInt::from(0)));

    let result = rewriter.rewrite(mul, &mut ctx, &mut manager);
    assert!(!result.was_rewritten());
}

#[test]
fn test_mul_one() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    // The builder folds `x * 1` to `x` at construction; pin the composed
    // outcome.
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let one = manager.mk_int(1);
    let mul = manager.mk_mul([x, one]);
    assert_eq!(mul, x);

    let result = rewriter.rewrite(mul, &mut ctx, &mut manager);
    assert!(!result.was_rewritten());
    assert_eq!(result.term(), x);
}

#[test]
fn test_sub_self() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let sub = manager.mk_sub(x, x);

    let result = rewriter.rewrite(sub, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(&t.kind, TermKind::IntConst(n) if n == &BigInt::from(0)));
}

#[test]
fn test_double_neg() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let neg = manager.mk_neg(x);
    let double_neg = manager.mk_neg(neg);

    let result = rewriter.rewrite(double_neg, &mut ctx, &mut manager);
    assert!(result.was_rewritten());
    assert_eq!(result.term(), x);
}

#[test]
fn test_div_one() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let one = manager.mk_int(1);
    // `mk_div` folds the ±1 divisor at construction (the builder-level
    // identity fold), so this test reaches the REWRITER's own rule the
    // way a raw-interned term (built outside the builder) would.
    let div = manager.intern(TermKind::Div(x, one), manager.sorts.int_sort);

    let result = rewriter.rewrite(div, &mut ctx, &mut manager);
    assert!(result.was_rewritten());
    assert_eq!(result.term(), x);
}

#[test]
fn test_lt_self() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let lt = manager.intern(TermKind::Lt(x, x), manager.sorts.bool_sort);

    let result = rewriter.rewrite(lt, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::False));
}

#[test]
fn test_le_self() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    // `mk_le` itself folds reflexivity now (hash-consed identity, the
    // same rule `mk_str_le` applies), so build the *unfolded* node to
    // keep exercising the rewriter's own rule.
    let le = manager.intern(TermKind::Le(x, x), manager.sorts.bool_sort);

    let result = rewriter.rewrite(le, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::True));
}

#[test]
fn test_lt_constants() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    // The builder folds numeral comparisons at construction (Z3
    // rewriter layering), so the rewriter sees an already-folded term;
    // pin the composed outcome.
    let two = manager.mk_int(2);
    let five = manager.mk_int(5);
    let lt = manager.mk_lt(two, five);

    let t = manager.get(lt).expect("term should exist");
    assert!(matches!(t.kind, TermKind::True));

    let result = rewriter.rewrite(lt, &mut ctx, &mut manager);
    assert!(!result.was_rewritten());
}

#[test]
fn test_eq_self() {
    let (mut manager, _ctx, _rewriter) = setup();

    // Note: mk_eq already simplifies eq(x, x) -> true at term creation
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let eq = manager.mk_eq(x, x);

    // Verify the simplification happened at creation time
    let t = manager.get(eq).expect("term should exist");
    assert!(matches!(t.kind, TermKind::True));
}

#[test]
fn test_mod_one() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    let one = manager.mk_int(1);
    // Raw-interned node: the builder folds `mod(t, ±1)` at mk-time, so
    // the rewriter's own rule is only reachable for terms constructed
    // outside the builder.
    let modop = manager.intern(TermKind::Mod(x, one), manager.sorts.int_sort);

    let result = rewriter.rewrite(modop, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(&t.kind, TermKind::IntConst(n) if n == &BigInt::from(0)));
}
