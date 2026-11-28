//! `tests`: tests for `array`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn setup() -> (TermManager, RewriteContext, ArrayRewriter) {
    (
        TermManager::new(),
        RewriteContext::new(),
        ArrayRewriter::new(),
    )
}

#[test]
fn test_select_store_same_index() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let int_sort = manager.sorts.int_sort;
    let arr_sort = manager.sorts.array(int_sort, int_sort);
    let a = manager.mk_var("a", arr_sort);
    let i = manager.mk_var("i", int_sort);
    let v = manager.mk_int(42);

    let store = manager.mk_store(a, i, v);
    let select = manager.mk_select(store, i);

    let result = rewriter.rewrite(select, &mut ctx, &mut manager);
    assert!(result.was_rewritten());
    assert_eq!(result.term(), v);
}

#[test]
fn test_select_store_different_const_index() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let int_sort = manager.sorts.int_sort;
    let arr_sort = manager.sorts.array(int_sort, int_sort);
    let a = manager.mk_var("a", arr_sort);
    let i1 = manager.mk_int(1);
    let i2 = manager.mk_int(2);
    let v = manager.mk_int(42);

    let store = manager.mk_store(a, i1, v);
    let select = manager.mk_select(store, i2);

    let result = rewriter.rewrite(select, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    // Should be select(a, i2)
    let t = manager.get(result.term()).expect("term should exist");
    assert!(matches!(t.kind, TermKind::Select(_, _)));
}

#[test]
fn test_store_store_merge() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let int_sort = manager.sorts.int_sort;
    let arr_sort = manager.sorts.array(int_sort, int_sort);
    let a = manager.mk_var("a", arr_sort);
    let i = manager.mk_var("i", int_sort);
    let v1 = manager.mk_int(1);
    let v2 = manager.mk_int(2);

    let store1 = manager.mk_store(a, i, v1);
    let store2 = manager.mk_store(store1, i, v2);

    let result = rewriter.rewrite(store2, &mut ctx, &mut manager);
    assert!(result.was_rewritten());

    // Should be store(a, i, v2)
    let t = manager.get(result.term()).expect("term should exist");
    if let TermKind::Store(arr, _, val) = t.kind {
        assert_eq!(arr, a);
        assert_eq!(val, v2);
    } else {
        panic!("Expected Store term");
    }
}

#[test]
fn test_store_select_same() {
    let (mut manager, mut ctx, mut rewriter) = setup();

    let int_sort = manager.sorts.int_sort;
    let arr_sort = manager.sorts.array(int_sort, int_sort);
    let a = manager.mk_var("a", arr_sort);
    let i = manager.mk_var("i", int_sort);

    let select = manager.mk_select(a, i);
    let store = manager.mk_store(a, i, select);

    let result = rewriter.rewrite(store, &mut ctx, &mut manager);
    assert!(result.was_rewritten());
    assert_eq!(result.term(), a);
}

#[test]
fn test_array_eq_self() {
    let (mut manager, _ctx, _rewriter) = setup();

    // Note: mk_eq already simplifies eq(x, x) -> true at term creation
    let int_sort = manager.sorts.int_sort;
    let arr_sort = manager.sorts.array(int_sort, int_sort);
    let a = manager.mk_var("a", arr_sort);

    let eq = manager.mk_eq(a, a);

    // Verify the simplification happened at creation time
    let t = manager.get(eq).expect("term should exist");
    assert!(matches!(t.kind, TermKind::True));
}
