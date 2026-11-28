//! `tests`: tests for `quantifier`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn setup() -> (TermManager, RewriteContext, QuantifierRewriter) {
    (
        TermManager::new(),
        RewriteContext::new(),
        QuantifierRewriter::new(),
    )
}

#[test]
fn test_forall_true() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let int_sort = manager.sorts.int_sort;
    let body = manager.mk_true();
    let forall = manager.mk_forall([("x", int_sort)], body);

    let result = rewriter.rewrite(forall, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term");
    assert!(matches!(t.kind, TermKind::True));
}

#[test]
fn test_exists_false() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let int_sort = manager.sorts.int_sort;
    let body = manager.mk_false();
    let exists = manager.mk_exists([("x", int_sort)], body);

    let result = rewriter.rewrite(exists, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term");
    assert!(matches!(t.kind, TermKind::False));
}

#[test]
fn test_elim_unused_forall() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let int_sort = manager.sorts.int_sort;
    let y_spur = manager.intern_str("y");

    // ∀x, y. y > 0 → ∀y. y > 0 (x is unused)
    let y_var = manager.mk_var("y", int_sort);
    let zero = manager.mk_int(0);
    let body = manager.mk_gt(y_var, zero);
    let forall = manager.mk_forall([("x", int_sort), ("y", int_sort)], body);

    let result = rewriter.rewrite(forall, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term");
    if let TermKind::Forall { vars, .. } = &t.kind {
        assert_eq!(vars.len(), 1);
        assert_eq!(vars[0].0, y_spur);
    } else {
        panic!("Expected Forall term");
    }
}

#[test]
fn test_elim_unused_exists() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let int_sort = manager.sorts.int_sort;
    let y_spur = manager.intern_str("y");

    // ∃x, y. y > 0 → ∃y. y > 0 (x is unused)
    let y_var = manager.mk_var("y", int_sort);
    let zero = manager.mk_int(0);
    let body = manager.mk_gt(y_var, zero);
    let exists = manager.mk_exists([("x", int_sort), ("y", int_sort)], body);

    let result = rewriter.rewrite(exists, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term");
    if let TermKind::Exists { vars, .. } = &t.kind {
        assert_eq!(vars.len(), 1);
        assert_eq!(vars[0].0, y_spur);
    } else {
        panic!("Expected Exists term");
    }
}

#[test]
fn test_empty_forall() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let body = manager.mk_true();
    // Use empty array for vars
    let forall = manager.mk_forall(core::iter::empty::<(&str, SortId)>(), body);

    let result = rewriter.rewrite(forall, &mut ctx, &mut manager);
    // Empty forall returns body directly, which is already true
    // The result should be the body itself
    assert_eq!(result.term(), body);
}

#[test]
fn test_collect_free_vars() {
    let (mut manager, _ctx, rewriter) = setup();

    let int_sort = manager.sorts.int_sort;
    let x_var = manager.mk_var("x", int_sort);
    let y_var = manager.mk_var("y", int_sort);
    let expr = manager.mk_add(vec![x_var, y_var]);

    let bound = FxHashSet::default();
    let free = rewriter.collect_free_vars(expr, &bound, &manager);

    let x = manager.intern_str("x");
    let y = manager.intern_str("y");
    assert!(free.contains(&x));
    assert!(free.contains(&y));
}

/// Regression: unused-variable elimination used a free-variable walk
/// that ignored the quantifier's own trigger patterns, so a variable
/// referenced *only* by a trigger looked unused and its binder was
/// dropped -- leaving the retained trigger mentioning a name nothing
/// binds any more.
#[test]
fn elim_unused_keeps_variable_used_only_in_a_trigger() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let int_sort = manager.sorts.int_sort;
    let y_var = manager.mk_var("y", int_sort);
    let x_var = manager.mk_var("x", int_sort);
    let zero = manager.mk_int(0);
    let body = manager.mk_gt(y_var, zero);
    let trigger = manager.mk_apply("f", [x_var], int_sort);

    // (forall ((x Int) (y Int)) (! (> y 0) :pattern ((f x))))
    let forall =
        manager.mk_forall_with_patterns([("x", int_sort), ("y", int_sort)], body, [vec![trigger]]);

    let result = rewriter.rewrite(forall, &mut ctx, &mut manager);
    let t = manager.get(result.term()).expect("term");
    let TermKind::Forall { vars, .. } = &t.kind else {
        panic!("Expected Forall term, got {:?}", t.kind);
    };
    assert_eq!(
        vars.len(),
        2,
        "x is referenced by the trigger, so its binder must be kept"
    );
}
