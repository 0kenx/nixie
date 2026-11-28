//! `tests`: tests for `datatype`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn setup() -> (TermManager, RewriteContext, DatatypeRewriter) {
    (
        TermManager::new(),
        RewriteContext::new(),
        DatatypeRewriter::new(),
    )
}

#[test]
fn test_selector_constructor() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let int_sort = manager.sorts.int_sort;
    let dt_sort = manager.sorts.mk_datatype_sort("Pair");

    let x = manager.mk_int(1);
    let y = manager.mk_int(2);

    let first = manager.intern_str("first");
    let second = manager.intern_str("second");
    let pair = manager.intern_str("Pair");
    let is_pair = manager.intern_str("is_Pair");

    // Register constructor info
    rewriter.register_constructor(pair, vec![first, second], is_pair);

    let constructor = manager.mk_dt_constructor("Pair", vec![x, y], dt_sort);
    let select = manager.mk_dt_selector("first", constructor, int_sort);

    let result = rewriter.rewrite(select, &mut ctx, &mut manager);
    assert!(result.was_rewritten());
    assert_eq!(result.term(), x);
}

#[test]
fn test_tester_true() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let dt_sort = manager.sorts.mk_datatype_sort("Color");
    let red = manager.intern_str("Red");
    let is_red = manager.intern_str("is_Red");

    // Register constructor info
    rewriter.register_constructor(red, vec![], is_red);

    let constructor = manager.mk_dt_constructor("Red", vec![], dt_sort);
    let tester = manager.mk_dt_tester("Red", constructor);

    let result = rewriter.rewrite(tester, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::True));
}

#[test]
fn test_tester_false() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let dt_sort = manager.sorts.mk_datatype_sort("Color");
    let _red = manager.intern_str("Red");

    let constructor = manager.mk_dt_constructor("Red", vec![], dt_sort);
    let tester = manager.mk_dt_tester("Blue", constructor);

    let result = rewriter.rewrite(tester, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::False));
}

#[test]
fn test_constructor_eq_same() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let dt_sort = manager.sorts.mk_datatype_sort("Pair");
    let int_sort = manager.sorts.int_sort;

    // Use variables instead of constants to avoid mk_eq simplifying the equalities
    let x1 = manager.mk_var("x1", int_sort);
    let y1 = manager.mk_var("y1", int_sort);
    let x2 = manager.mk_var("x2", int_sort);
    let y2 = manager.mk_var("y2", int_sort);

    let con1 = manager.mk_dt_constructor("Pair", vec![x1, y1], dt_sort);
    let con2 = manager.mk_dt_constructor("Pair", vec![x2, y2], dt_sort);
    let eq = manager.mk_eq_atom(con1, con2);

    // The eq term should be an Eq with two DtConstructors
    let eq_term = manager.get(eq).expect("eq term");
    assert!(
        matches!(eq_term.kind, TermKind::Eq(_, _)),
        "Expected Eq term, got {:?}",
        eq_term.kind
    );

    let result = rewriter.rewrite(eq, &mut ctx, &mut manager);
    assert!(result.was_rewritten(), "Expected rewrite to happen");

    // Should decompose to field equalities: x1==x2 ∧ y1==y2
    let t = manager.get(result.term()).expect("term should exist");
    assert!(
        matches!(t.kind, TermKind::And(_)),
        "Expected And term, got {:?}",
        t.kind
    );
}

#[test]
fn test_constructor_eq_nullary() {
    let (mut manager, _ctx, _rewriter) = setup();

    let dt_sort = manager.sorts.mk_datatype_sort("Unit");

    let con1 = manager.mk_dt_constructor("Unit", vec![], dt_sort);
    let con2 = manager.mk_dt_constructor("Unit", vec![], dt_sort);

    // Due to term interning, identical nullary constructors are the same term,
    // so mk_eq returns true directly (no rewriting needed)
    let eq = manager.mk_eq(con1, con2);

    let t = manager.get(eq).expect("term should exist");
    assert!(matches!(t.kind, TermKind::True));
}

#[test]
fn test_constructor_eq_diff() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let dt_sort = manager.sorts.mk_datatype_sort("Color");

    let con1 = manager.mk_dt_constructor("Red", vec![], dt_sort);
    let con2 = manager.mk_dt_constructor("Blue", vec![], dt_sort);
    let eq = manager.mk_eq_atom(con1, con2);

    let result = rewriter.rewrite(eq, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::False));
}
