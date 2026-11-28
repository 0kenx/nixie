//! `deep_walk_tests`: tests for `interpolation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

#[test]
fn test_collect_symbols_sees_apply_arguments() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let a = manager.mk_var("a", int_sort);
    let fa = manager.mk_apply("f", [a], int_sort);

    let mut symbols = FxHashSet::default();
    collect_symbols(fa, &mut symbols, &manager);
    assert!(
        symbols.contains(&a),
        "symbol below a function application was lost"
    );
}

#[test]
fn test_collect_symbols_shared_dag_is_fast() {
    // 55 doubling levels: exponential without a visited set.
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let a = manager.mk_var("a", int_sort);
    let mut level = a;
    for _ in 0..55 {
        level = manager.mk_apply("f", [level, level], int_sort);
    }

    let mut symbols = FxHashSet::default();
    collect_symbols(level, &mut symbols, &manager);
    assert_eq!(symbols.len(), 1);
}

#[test]
fn test_interpolation_walks_deep_nesting_do_not_overflow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let bool_sort = manager.sorts.bool_sort;
            let p = manager.mk_var("p", bool_sort);
            let mut term = p;
            for _ in 0..60_000 {
                term = manager.mk_not(term);
            }

            let mut symbols = FxHashSet::default();
            collect_symbols(term, &mut symbols, &manager);

            let mut ctx = InterpolationContext::new();
            ctx.add_to_partition_a(p, &manager);
            ctx.finalize();
            let projected = ctx.project_to_shared(term, &mut manager);
            (symbols.len(), projected)
        })
        .expect("thread spawn should succeed");

    let (num_symbols, _projected) = handle.join().expect("deep walks must not overflow");
    assert_eq!(num_symbols, 1);
}
