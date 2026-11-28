//! `tests`: tests for `congruence`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_empty_closure() {
    let cc = CongruenceClosure::new();
    assert_eq!(cc.parent.len(), 0);
}

#[test]
fn test_find_creates_class() {
    let mut cc = CongruenceClosure::new();
    let term = TermId(1);
    let root = cc.find(term);
    assert_eq!(root, term);
    assert_eq!(cc.find(term), root);
}

#[test]
fn test_merge_same_class() {
    let mut cc = CongruenceClosure::new();
    let a = TermId(1);
    let b = TermId(2);

    cc.merge(a, b, Explanation::Given);
    assert!(cc.are_equal(a, b));
}

#[test]
fn test_transitivity() {
    let mut cc = CongruenceClosure::new();
    let a = TermId(1);
    let b = TermId(2);
    let c = TermId(3);

    cc.merge(a, b, Explanation::Given);
    cc.merge(b, c, Explanation::Given);

    // a = b and b = c implies a = c
    assert!(cc.are_equal(a, c));
}

#[test]
fn test_get_class() {
    let mut cc = CongruenceClosure::new();
    let a = TermId(1);
    let b = TermId(2);
    let c = TermId(3);

    cc.merge(a, b, Explanation::Given);
    cc.merge(b, c, Explanation::Given);

    let class = cc.get_class(a);
    assert_eq!(class.len(), 3);
    assert!(class.contains(&a));
    assert!(class.contains(&b));
    assert!(class.contains(&c));
}

#[test]
fn test_num_classes() {
    let mut cc = CongruenceClosure::new();
    let a = TermId(1);
    let b = TermId(2);
    let c = TermId(3);
    let d = TermId(4);

    cc.find(a);
    cc.find(b);
    cc.find(c);
    cc.find(d);
    assert_eq!(cc.num_classes(), 4);

    cc.merge(a, b, Explanation::Given);
    assert_eq!(cc.num_classes(), 3);

    cc.merge(c, d, Explanation::Given);
    assert_eq!(cc.num_classes(), 2);

    cc.merge(a, c, Explanation::Given);
    assert_eq!(cc.num_classes(), 1);
}

#[test]
fn test_add_term_simple() {
    let mut manager = TermManager::new();
    let mut cc = CongruenceClosure::new();

    let x = manager.mk_var("x", manager.sorts.int_sort);
    cc.add_term(x, &manager);

    assert!(cc.parent.contains_key(&x));
}

#[test]
fn test_basic_usage() {
    let mut manager = TermManager::new();
    let mut cc = CongruenceClosure::new();

    // Create some simple terms
    let a = manager.mk_var("a", manager.sorts.int_sort);
    let b = manager.mk_var("b", manager.sorts.int_sort);
    let c = manager.mk_var("c", manager.sorts.int_sort);

    cc.add_term(a, &manager);
    cc.add_term(b, &manager);
    cc.add_term(c, &manager);

    // Initially all different
    assert!(!cc.are_equal(a, b));
    assert!(!cc.are_equal(b, c));

    // Merge a and b
    cc.merge(a, b, Explanation::Given);
    assert!(cc.are_equal(a, b));

    // Merge b and c
    cc.merge(b, c, Explanation::Given);
    assert!(cc.are_equal(b, c));
    assert!(cc.are_equal(a, c)); // Transitivity
}

#[test]
fn test_push_pop() {
    let mut cc = CongruenceClosure::new();
    let a = TermId(1);
    let b = TermId(2);
    let c = TermId(3);

    // Initial scope
    cc.merge(a, b, Explanation::Given);
    assert!(cc.are_equal(a, b));

    // Push new scope
    cc.push();
    cc.merge(b, c, Explanation::Given);
    assert!(cc.are_equal(a, c));

    // Pop scope - should undo b = c but keep a = b
    cc.pop();
    assert!(cc.are_equal(a, b));
    assert!(!cc.are_equal(b, c));
}

#[test]
fn test_diseq_conflict() {
    let mut cc = CongruenceClosure::new();
    let a = TermId(1);
    let b = TermId(2);

    // Assert a != b
    assert!(cc.assert_diseq(a, b).is_none());

    // Try to merge a and b - should create conflict
    let conflict = cc.merge(a, b, Explanation::Given);
    assert!(conflict.is_some());
}

#[test]
fn test_diseq_after_merge() {
    let mut cc = CongruenceClosure::new();
    let a = TermId(1);
    let b = TermId(2);

    // Merge a and b first
    cc.merge(a, b, Explanation::Given);

    // Try to assert a != b - should create conflict
    let conflict = cc.assert_diseq(a, b);
    assert!(conflict.is_some());
}

#[test]
fn test_congruence_over_uninterpreted_apply() {
    let mut manager = TermManager::new();
    let mut cc = CongruenceClosure::new();

    let int_sort = manager.sorts.int_sort;
    let a = manager.mk_var("a", int_sort);
    let b = manager.mk_var("b", int_sort);
    let fa = manager.mk_apply("f", [a], int_sort);
    let fb = manager.mk_apply("f", [b], int_sort);

    cc.add_term(fa, &manager);
    cc.add_term(fb, &manager);

    // Without a = b, f(a) and f(b) are distinct classes.
    assert!(!cc.are_equal(fa, fb));

    cc.merge(a, b, Explanation::Given);
    cc.close(&manager);

    // Congruence: a = b implies f(a) = f(b).
    assert!(cc.are_equal(fa, fb));
}

#[test]
fn test_apply_different_symbols_not_congruent() {
    let mut manager = TermManager::new();
    let mut cc = CongruenceClosure::new();

    let int_sort = manager.sorts.int_sort;
    let a = manager.mk_var("a", int_sort);
    let b = manager.mk_var("b", int_sort);
    let fa = manager.mk_apply("f", [a], int_sort);
    let gb = manager.mk_apply("g", [b], int_sort);

    cc.add_term(fa, &manager);
    cc.add_term(gb, &manager);
    cc.merge(a, b, Explanation::Given);
    cc.close(&manager);

    assert!(!cc.are_equal(fa, gb));
}

#[test]
fn test_add_term_registers_subterms() {
    let mut manager = TermManager::new();
    let mut cc = CongruenceClosure::new();

    let int_sort = manager.sorts.int_sort;
    let a = manager.mk_var("a", int_sort);
    let b = manager.mk_var("b", int_sort);
    let inner = manager.mk_apply("f", [a, b], int_sort);
    let outer = manager.mk_apply("g", [inner], int_sort);

    cc.add_term(outer, &manager);

    for t in [outer, inner, a, b] {
        assert!(cc.parent.contains_key(&t), "subterm not registered");
    }
}

#[test]
fn test_nested_congruence_propagates_upwards() {
    let mut manager = TermManager::new();
    let mut cc = CongruenceClosure::new();

    let int_sort = manager.sorts.int_sort;
    let a = manager.mk_var("a", int_sort);
    let b = manager.mk_var("b", int_sort);
    let fa = manager.mk_apply("f", [a], int_sort);
    let fb = manager.mk_apply("f", [b], int_sort);
    let gfa = manager.mk_apply("g", [fa], int_sort);
    let gfb = manager.mk_apply("g", [fb], int_sort);

    cc.add_term(gfa, &manager);
    cc.add_term(gfb, &manager);
    cc.merge(a, b, Explanation::Given);
    cc.close(&manager);

    assert!(cc.are_equal(fa, fb));
    assert!(cc.are_equal(gfa, gfb));
}

#[test]
fn test_add_term_deep_nesting_does_not_overflow() {
    // A left-nested chain f(f(...f(a)...)) far beyond any recursion
    // budget: the assertion is simply that `add_term` returns.
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let mut term = manager.mk_var("a", int_sort);
            for _ in 0..60_000 {
                term = manager.mk_apply("f", [term], int_sort);
            }

            let mut cc = CongruenceClosure::new();
            cc.add_term(term, &manager);
            cc.num_classes()
        })
        .expect("thread spawn should succeed");

    let classes = handle.join().expect("deep add_term must not overflow");
    assert_eq!(classes, 60_001);
}

#[test]
fn test_explanation() {
    let mut cc = CongruenceClosure::new();
    let a = TermId(1);
    let b = TermId(2);

    cc.merge(a, b, Explanation::Given);

    // Should have an explanation for this merge
    let exp = cc.get_explanation(a, b);
    assert!(exp.is_some());
    assert_eq!(
        exp.expect("test operation should succeed"),
        Explanation::Given
    );
}
