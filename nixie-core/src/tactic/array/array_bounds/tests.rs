//! `tests`: tests for `array_bounds`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_index_bound_creation() {
    let bound = IndexBound::new(Some(0), Some(10));
    assert_eq!(bound.lower, Some(0));
    assert_eq!(bound.upper, Some(10));
    assert!(!bound.is_contradictory());
}

#[test]
fn test_index_bound_intersection() {
    let bound1 = IndexBound::new(Some(0), Some(10));
    let bound2 = IndexBound::new(Some(5), Some(15));

    let intersection = bound1.intersect(&bound2);
    assert_eq!(intersection.lower, Some(5));
    assert_eq!(intersection.upper, Some(10));
}

#[test]
fn test_contradictory_bounds() {
    let bound = IndexBound::new(Some(10), Some(5));
    assert!(bound.is_contradictory());

    let valid = IndexBound::new(Some(5), Some(10));
    assert!(!valid.is_contradictory());
}

#[test]
fn test_tighter_bounds() {
    let loose = IndexBound::new(Some(0), Some(100));
    let tight = IndexBound::new(Some(10), Some(50));

    assert!(tight.is_tighter_than(&loose));
    assert!(!loose.is_tighter_than(&tight));
}

#[test]
fn test_tactic_creation() {
    let manager = TermManager::default();
    let tactic = ArrayBoundsTactic::default_config(manager);
    assert_eq!(tactic.stats().index_bounds_propagated, 0);
}

#[test]
fn test_config_default() {
    let config = ArrayBoundsConfig::default();
    assert!(config.propagate_index_bounds);
    assert!(config.propagate_value_bounds);
    assert!(config.simplify_store_select);
}

/// Run `body` on a worker thread with a deliberately small (1 MiB) stack,
/// so a recursive peel over a deep store chain would abort instead of
/// getting away with the main thread's much larger stack.
fn run_with_small_stack<F>(body: F)
where
    F: FnOnce() + Send + 'static,
{
    std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(body)
        .expect("thread spawn should succeed")
        .join()
        .expect("deep-nesting walk must not overflow the stack");
}

#[test]
fn test_simplify_select_peels_deep_store_chain_iteratively() {
    run_with_small_stack(|| {
        const CHAIN: usize = 50_000;

        let mut manager = TermManager::default();
        let int_sort = manager.sorts.int_sort;
        let array_sort = manager.sorts.array(int_sort, int_sort);
        let base = manager.mk_var("a", array_sort);

        // store(...store(a, 1, 1)..., CHAIN, CHAIN): every index is a
        // distinct integer constant, and none of them is 0.
        let mut array = base;
        for i in 1..=CHAIN {
            let index = manager.mk_int(i as i64);
            let value = manager.mk_int((i * 2) as i64);
            array = manager.mk_store(array, index, value);
        }

        let probe = manager.mk_int(0);
        let selected = manager.mk_select(array, probe);

        let mut tactic = ArrayBoundsTactic::default_config(manager);
        let simplified = tactic.apply(selected);

        // The whole chain is provably disjoint from index 0, so the peel
        // bottoms out at `select(a, 0)`.
        assert_ne!(simplified, selected);
        assert_eq!(tactic.stats().store_select_simplified as usize, CHAIN);
    });
}

#[test]
fn test_simplify_select_same_index_returns_stored_value() {
    let mut manager = TermManager::default();
    let int_sort = manager.sorts.int_sort;
    let array_sort = manager.sorts.array(int_sort, int_sort);
    let base = manager.mk_var("a", array_sort);
    let index = manager.mk_var("i", int_sort);
    let value = manager.mk_int(42);

    let stored = manager.mk_store(base, index, value);
    let selected = manager.mk_select(stored, index);

    let mut tactic = ArrayBoundsTactic::default_config(manager);
    assert_eq!(tactic.apply(selected), value);
}

#[test]
fn test_simplify_select_stops_at_possibly_aliasing_index() {
    // select(store(store(a, j, v2), i, v1), j) with `i` and `j` unrelated
    // variables must NOT be peeled down to `v2`: if `i = j` the answer is
    // `v1`. The previous recursive version descended past the unknown
    // outer index and returned `v2`, which is unsound.
    let mut manager = TermManager::default();
    let int_sort = manager.sorts.int_sort;
    let array_sort = manager.sorts.array(int_sort, int_sort);
    let base = manager.mk_var("a", array_sort);
    let i = manager.mk_var("i", int_sort);
    let j = manager.mk_var("j", int_sort);
    let v1 = manager.mk_int(1);
    let v2 = manager.mk_int(2);

    let inner = manager.mk_store(base, j, v2);
    let outer = manager.mk_store(inner, i, v1);
    let selected = manager.mk_select(outer, j);

    let mut tactic = ArrayBoundsTactic::default_config(manager);
    let simplified = tactic.apply(selected);

    assert_ne!(simplified, v2);
    assert_eq!(simplified, selected);
}

#[test]
fn test_stats() {
    let manager = TermManager::default();
    let mut tactic = ArrayBoundsTactic::default_config(manager);

    tactic.stats.index_bounds_propagated = 5;
    tactic.stats.store_select_simplified = 3;

    assert_eq!(tactic.stats().index_bounds_propagated, 5);
    assert_eq!(tactic.stats().store_select_simplified, 3);

    tactic.reset_stats();
    assert_eq!(tactic.stats().index_bounds_propagated, 0);
}
