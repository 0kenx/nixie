//! `tests`: tests for `bool`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn setup() -> (TermManager, RewriteContext, BoolRewriter) {
    (
        TermManager::new(),
        RewriteContext::new(),
        BoolRewriter::new(),
    )
}

#[test]
fn test_not_true() {
    let (mut manager, _ctx, _rewriter) = setup();

    // Note: mk_not already simplifies not(true) -> false at term creation
    let t = manager.mk_true();
    let not_t = manager.mk_not(t);

    // Verify the simplification happened at creation time
    let term = manager.get(not_t).expect("term should exist");
    assert!(matches!(term.kind, TermKind::False));
}

#[test]
fn test_double_negation() {
    let (mut manager, _ctx, _rewriter) = setup();

    // Note: mk_not already simplifies not(not(x)) -> x at term creation
    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let not_x = manager.mk_not(x);
    let not_not_x = manager.mk_not(not_x);

    // Verify the simplification happened at creation time
    assert_eq!(not_not_x, x);
}

#[test]
fn test_and_false() {
    let (mut manager, _ctx, _rewriter) = setup();

    // Note: mk_and already simplifies and(x, false) -> false at term creation
    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let f = manager.mk_false();
    let and = manager.mk_and([x, f]);

    // Verify the simplification happened at creation time
    let term = manager.get(and).expect("term should exist");
    assert!(matches!(term.kind, TermKind::False));
}

#[test]
fn test_and_true() {
    let (mut manager, _ctx, _rewriter) = setup();

    // Note: mk_and already simplifies and(x, true) -> x at term creation
    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let t = manager.mk_true();
    let and = manager.mk_and([x, t]);

    // Verify the simplification happened at creation time
    assert_eq!(and, x);
}

#[test]
fn test_and_complement() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let not_x = manager.mk_not(x);
    let and = manager.mk_and([x, not_x]);

    let result = rewriter.rewrite(and, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let term = manager.get(result.term()).expect("term should exist");
    assert!(matches!(term.kind, TermKind::False));
}

#[test]
fn test_or_true() {
    let (mut manager, _ctx, _rewriter) = setup();

    // Note: mk_or already simplifies or(x, true) -> true at term creation
    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let t = manager.mk_true();
    let or = manager.mk_or([x, t]);

    // Verify the simplification happened at creation time
    let term = manager.get(or).expect("term should exist");
    assert!(matches!(term.kind, TermKind::True));
}

#[test]
fn test_or_tautology() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let not_x = manager.mk_not(x);
    let or = manager.mk_or([x, not_x]);

    let result = rewriter.rewrite(or, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let term = manager.get(result.term()).expect("term should exist");
    assert!(matches!(term.kind, TermKind::True));
}

#[test]
fn test_implies_false_lhs() {
    let (mut manager, _ctx, _rewriter) = setup();

    // Note: mk_implies already simplifies implies(false, x) -> true at term creation
    let f = manager.mk_false();
    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let imp = manager.mk_implies(f, x);

    // Verify the simplification happened at creation time
    let term = manager.get(imp).expect("term should exist");
    assert!(matches!(term.kind, TermKind::True));
}

#[test]
fn test_ite_true_cond() {
    let (mut manager, _ctx, _rewriter) = setup();

    // Note: mk_ite already simplifies ite(true, x, y) -> x at term creation
    let t = manager.mk_true();
    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let y = manager.mk_var("y", manager.sorts.bool_sort);
    let ite = manager.mk_ite(t, x, y);

    // Verify the simplification happened at creation time
    assert_eq!(ite, x);
}

#[test]
fn test_ite_same_branches() {
    let (mut manager, _ctx, _rewriter) = setup();

    // Note: mk_ite already simplifies ite(c, x, x) -> x at term creation
    let c = manager.mk_var("c", manager.sorts.bool_sort);
    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let ite = manager.mk_ite(c, x, x);

    // Verify the simplification happened at creation time
    assert_eq!(ite, x);
}

#[test]
fn test_eq_self() {
    let (mut manager, _ctx, _rewriter) = setup();

    // Note: mk_eq already simplifies eq(x, x) -> true at term creation
    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let eq = manager.mk_eq(x, x);

    // Verify the simplification happened at creation time
    let term = manager.get(eq).expect("term should exist");
    assert!(matches!(term.kind, TermKind::True));
}
