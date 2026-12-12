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

#[test]
fn test_postorder_dag_and_fold_dag_postorder_share_dag_nodes() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let shared = manager.mk_apply("f", [x, y], int_sort);
    let root = manager.mk_apply("g", [shared, shared], int_sort);

    let order = postorder_dag(root, &manager);
    // Each reachable node appears once, children before parents.
    assert_eq!(order.len(), 4);
    assert_eq!(*order.last().expect("non-empty"), root);
    let pos = |id: TermId| order.iter().position(|&t| t == id).expect("present");
    assert!(pos(x) < pos(shared));
    assert!(pos(y) < pos(shared));
    assert!(pos(shared) < pos(root));

    let mut memo: FxHashMap<TermId, usize> = FxHashMap::default();
    let mut visits = 0usize;
    fold_dag_postorder(root, &manager, &mut memo, |_id, term, done| {
        visits += 1;
        let Some(t) = term else {
            return 0;
        };
        let mut total = 1usize;
        t.kind.for_each_child(|c| {
            total += done.get(&c).copied().unwrap_or(0);
        });
        total
    });
    assert_eq!(visits, 4, "shared DAG node must be folded only once");
    // Size counting sharing occurrences: g(f(x,y), f(x,y)) = 1 + 3 + 3 = 7.
    assert_eq!(memo.get(&root).copied(), Some(7));

    // Reusing `memo` on an already-folded node must not revisit it.
    fold_dag_postorder(shared, &manager, &mut memo, |_id, _term, _done| {
        visits += 1;
        0
    });
    assert_eq!(visits, 4);
}

#[test]
fn test_fold_dag_postorder_survives_deep_chain_on_small_stack() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 17) // 128 KiB
        .spawn(|| {
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let mut cur = manager.mk_var("x", int_sort);
            for _ in 0..10_000 {
                cur = manager.mk_apply("f", [cur], int_sort);
            }
            let mut memo: FxHashMap<TermId, usize> = FxHashMap::default();
            fold_dag_postorder(cur, &manager, &mut memo, |_id, term, done| {
                let Some(t) = term else {
                    return 0;
                };
                let mut child_depth = 0usize;
                t.kind.for_each_child(|c| {
                    child_depth = child_depth.max(done.get(&c).copied().unwrap_or(0));
                });
                child_depth + 1
            });
            assert_eq!(memo.get(&cur).copied(), Some(10_001));
        })
        .expect("spawn small-stack thread");
    handle
        .join()
        .expect("deep postorder fold must not overflow stack");
}
