//! `tests`: tests for `traversal`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

#[test]
fn test_collect_subterms() {
    let mut manager = TermManager::new();

    // (+ x 2) -- a variable operand, because the builder's constant
    // folding reduces an all-numeral add to the numeral itself, leaving
    // no structure to collect.
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let two = manager.mk_int(2);
    let sum = manager.mk_add([x, two]);

    let subterms = collect_subterms(sum, &manager);
    // Should contain: x, 2, (+ x 2)
    assert_eq!(subterms.len(), 3);
    assert!(subterms.contains(&x));
    assert!(subterms.contains(&two));
    assert!(subterms.contains(&sum));
}

#[test]
fn test_collect_free_vars() {
    let mut manager = TermManager::new();

    // (+ x y)
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);
    let sum = manager.mk_add([x, y]);

    let free_vars = collect_free_vars(sum, &manager);
    assert_eq!(free_vars.len(), 2);
    assert!(free_vars.contains(&x));
    assert!(free_vars.contains(&y));
}

#[test]
fn test_compute_depth() {
    let mut manager = TermManager::new();

    // (+ (+ x 1) 3): a variable inside, because the builder's constant
    // folding collapses an all-numeral add into its sum (which would
    // leave no nesting to measure).
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let one = manager.mk_int(1);
    let three = manager.mk_int(3);
    let inner_sum = manager.mk_add([x, one]);
    let outer_sum = manager.mk_add([inner_sum, three]);

    assert_eq!(compute_depth(one, &manager), 1);
    assert_eq!(compute_depth(inner_sum, &manager), 2);
    assert_eq!(compute_depth(outer_sum, &manager), 3);
}

#[test]
fn test_contains_term() {
    let mut manager = TermManager::new();

    // Variable operand -- see `test_collect_subterms` for why not a
    // numeral chain (the builder folds those away).
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let two = manager.mk_int(2);
    let three = manager.mk_int(3);
    let sum = manager.mk_add([x, two]);

    assert!(contains_term(sum, x, &manager));
    assert!(contains_term(sum, two, &manager));
    assert!(!contains_term(sum, three, &manager));
}

#[test]
fn test_count_nodes() {
    let mut manager = TermManager::new();

    // (+ x y 3) -- the numeral operands of a structure test must not be
    // all-numeral (the builder folds such an add into its sum, leaving
    // one node); with variables the node set is exactly the leaves plus
    // the add itself.
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);
    let three = manager.mk_int(3);
    let sum = manager.mk_add([x, y, three]);

    // Should count: x, y, 3, (+ x y 3) = 4 nodes
    assert_eq!(count_nodes(sum, &manager), 4);
}

#[test]
fn test_map_terms_basic_substitution() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);
    let one = manager.mk_int(1);
    let expr = manager.mk_add([x, one]);

    let result = map_terms(
        expr,
        &mut manager,
        |id, _mgr| {
            if id == x { Some(y) } else { None }
        },
    );

    let expected = manager.mk_add([y, one]);
    assert_eq!(result, expected);
}

#[test]
fn test_map_terms_does_not_capture_bound_variable() {
    // Regression: map_terms used to rebuild children via a flat, private
    // TermId -> TermId cache (`transform_children`) with no binder-scope
    // awareness. Since bound and free occurrences of a same-named
    // variable share one hash-consed `TermId`, replacing the free
    // occurrence of `x` used to also silently rewrite the *bound* `x`
    // inside `forall ((x Int)) ...`, capturing it. map_terms now
    // delegates to `TermManager::substitute`, the shared exhaustive,
    // capture-avoiding implementation, which must leave the bound
    // occurrence untouched.
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    // Outer: P(x) -- free occurrence of x.
    let p_outer = manager.mk_apply("P", [x], bool_sort);
    // Inner: forall x. Q(x) -- x is bound here, shadowing the outer x.
    let q_inner = manager.mk_apply("Q", [x], bool_sort);
    let forall = manager.mk_forall([("x", int_sort)], q_inner);
    let term = manager.mk_and([p_outer, forall]);

    // Replace every occurrence of the `x` TermId with `y`.
    let result = map_terms(
        term,
        &mut manager,
        |id, _mgr| {
            if id == x { Some(y) } else { None }
        },
    );

    // The free occurrence must be rewritten: P(x) -> P(y).
    let p_outer_new = manager.mk_apply("P", [y], bool_sort);
    // The bound occurrence must NOT be captured: the forall body must
    // stay Q(x), not become Q(y).
    let q_inner_same = manager.mk_apply("Q", [x], bool_sort);
    let forall_same = manager.mk_forall([("x", int_sort)], q_inner_same);
    let expected = manager.mk_and([p_outer_new, forall_same]);

    assert_eq!(result, expected);
}

#[test]
fn test_visitor_pattern() {
    struct CountVisitor {
        count: usize,
    }

    impl TermVisitor for CountVisitor {
        fn visit_pre(&mut self, _term_id: TermId, _manager: &TermManager) -> VisitorAction {
            self.count += 1;
            VisitorAction::Continue
        }
    }

    let mut manager = TermManager::new();
    // Variable operand -- an all-numeral add folds to one numeral at
    // construction, leaving a single node to visit.
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let two = manager.mk_int(2);
    let sum = manager.mk_add([x, two]);

    let mut visitor = CountVisitor { count: 0 };
    traverse(sum, &manager, &mut visitor).expect("test operation should succeed");

    // Should visit each node once (due to visited set)
    assert_eq!(visitor.count, 3);
}
