//! `deep_walk_tests`: tests for `trigger`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

#[test]
fn test_bound_var_seen_under_array_select() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let array_sort = manager.sorts.array(int_sort, int_sort);
    let arr = manager.mk_var("a", array_sort);
    let x = manager.mk_var("x", int_sort);
    let sel = manager.mk_select(arr, x);

    let x_name = manager.intern_str("x");
    let var_names: FxHashSet<Spur> = [x_name].into_iter().collect();
    let generator = TriggerGenerator::new_default();

    assert!(
        generator
            .contains_bound_var_quick(sel, &var_names, &manager)
            .expect("walk should succeed"),
        "bound variable below `select` was reported as absent"
    );

    let mut covered = FxHashSet::default();
    generator
        .collect_vars_recursive(sel, &var_names, &mut covered, &manager)
        .expect("walk should succeed");
    assert!(covered.contains(&x_name));
}

/// A pattern's head must be uninterpreted.  For `∀x y. x ≤ y ⇒ f(x) ≤ f(y)`
/// the only admissible candidates are `f(x)` and `f(y)`: the guard `x ≤ y`
/// and the consequent `f(x) ≤ f(y)` are headed by `≤`, an interpreted
/// relation shared by every arithmetic atom in the problem, so using either
/// as a trigger makes the axiom fire on every inequality in the e-graph –
/// including the ones its own instances add.  That matching loop turned the
/// UFLIA / UFLRA / AUFLIA `sat`-certification benchmarks from a
/// millisecond `sat` into an unbounded instantiation run.
#[test]
fn test_interpreted_heads_are_not_trigger_candidates() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let fx = manager.mk_apply("f", [x], int_sort);
    let fy = manager.mk_apply("f", [y], int_sort);
    let guard = manager.mk_le(x, y);
    let consequent = manager.mk_le(fx, fy);
    let body = manager.mk_implies(guard, consequent);

    let x_name = manager.intern_str("x");
    let y_name = manager.intern_str("y");
    let vars = [(x_name, int_sort), (y_name, int_sort)];

    let generator = TriggerGenerator::new_default();
    let candidates = generator
        .collect_candidates(body, &vars, &manager)
        .expect("candidate collection should succeed");

    assert!(
        candidates.contains(&fx) && candidates.contains(&fy),
        "the uninterpreted applications must still be offered: {candidates:?}"
    );
    assert!(
        !candidates.contains(&guard) && !candidates.contains(&consequent),
        "a comparison must never be offered as a trigger head: {candidates:?}"
    );
}

#[test]
fn test_contains_bound_var_shared_dag_is_fast() {
    // 55 doubling levels: exponential without a visited set.
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let y = manager.mk_var("y", int_sort);
    let mut level = manager.mk_apply("f", [y, y], int_sort);
    for _ in 0..55 {
        level = manager.mk_apply("f", [level, level], int_sort);
    }

    let x_name = manager.intern_str("x");
    let var_names: FxHashSet<Spur> = [x_name].into_iter().collect();
    let generator = TriggerGenerator::new_default();
    assert!(
        !generator
            .contains_bound_var_quick(level, &var_names, &manager)
            .expect("walk should succeed")
    );
}

#[test]
fn test_trigger_walks_deep_nesting_do_not_overflow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let x = manager.mk_var("x", int_sort);
            let mut term = x;
            for _ in 0..60_000 {
                term = manager.mk_apply("f", [term], int_sort);
            }

            let x_name = manager.intern_str("x");
            let var_names: FxHashSet<Spur> = [x_name].into_iter().collect();
            let generator = TriggerGenerator::new_default();

            let contains = generator
                .contains_bound_var_quick(term, &var_names, &manager)
                .expect("walk should succeed");
            let depth = generator
                .compute_depth(term, &manager)
                .expect("walk should succeed");
            let cost = generator
                .estimate_cost(term, &manager)
                .expect("walk should succeed");
            (contains, depth, cost)
        })
        .expect("thread spawn should succeed");

    let (contains, depth, cost) = handle.join().expect("deep walks must not overflow");
    assert!(contains);
    assert_eq!(depth, 60_001);
    assert!(cost > 0);
}
