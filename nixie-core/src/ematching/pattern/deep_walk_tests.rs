//! `deep_walk_tests`: tests for `pattern`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

#[test]
fn test_pattern_variables_seen_under_store() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let array_sort = manager.sorts.array(int_sort, int_sort);
    let arr = manager.mk_var("a", array_sort);
    let x = manager.mk_var("x", int_sort);
    let value = manager.mk_int(1);
    let stored = manager.mk_store(arr, x, value);

    let x_name = manager.intern_str("x");
    let bound_vars = vec![(x_name, int_sort)];
    let mut compiler = PatternCompiler::new_default();
    let pattern = compiler
        .compile(stored, &bound_vars, &manager)
        .expect("compilation should succeed");

    assert!(
        pattern.variables.iter().any(|v| v.name == x_name),
        "pattern variable below `store` was lost"
    );
    assert!(!pattern.is_ground);

    // The DAG must carry the operands of `store`.
    let nodes = compiler
        .build_dag(&pattern, &manager)
        .expect("dag build should succeed");
    let root = nodes.last().expect("dag has a root node");
    assert_eq!(root.term, stored);
    assert_eq!(root.children.len(), 3);
}

#[test]
fn test_pattern_walks_deep_nesting_do_not_overflow() {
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
            let var_map: FxHashMap<Spur, usize> = [(x_name, 0)].into_iter().collect();
            let compiler = PatternCompiler::new_default();

            let contains = compiler
                .contains_bound_var(term, &var_map, &manager)
                .expect("walk should succeed");
            let depth = compiler
                .compute_depth(term, &manager)
                .expect("walk should succeed");
            let cost = compiler
                .compute_cost(term, &manager)
                .expect("walk should succeed");
            let kind = compiler
                .classify_pattern(term, &var_map, &manager)
                .expect("walk should succeed");
            (contains, depth, cost, kind)
        })
        .expect("thread spawn should succeed");

    let (contains, depth, cost, kind) = handle.join().expect("deep walks must not overflow");
    assert!(contains);
    assert_eq!(depth, 60_001);
    assert!(cost > 0);
    assert_eq!(kind, PatternKind::Nested);
}

#[test]
fn test_pattern_cost_shared_dag_is_fast() {
    // 40 doubling levels: exponential re-expansion would never finish.
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let mut level = x;
    for _ in 0..40 {
        level = manager.mk_apply("f", [level, level], int_sort);
    }

    let compiler = PatternCompiler::new_default();
    let cost = compiler
        .compute_cost(level, &manager)
        .expect("walk should succeed");
    assert_eq!(cost, u32::MAX, "saturating accumulation expected");
    let depth = compiler
        .compute_depth(level, &manager)
        .expect("walk should succeed");
    assert_eq!(depth, 41);
}
