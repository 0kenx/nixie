//! `tests`: tests for `interpolation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_empty_context() {
    let ctx = InterpolationContext::new();
    assert_eq!(ctx.partition_a.len(), 0);
    assert_eq!(ctx.partition_b.len(), 0);
}

#[test]
fn test_add_to_partitions() {
    let mut ctx = InterpolationContext::new();
    let manager = TermManager::new();

    let term_a = TermId(1);
    let term_b = TermId(2);

    ctx.add_to_partition_a(term_a, &manager);
    ctx.add_to_partition_b(term_b, &manager);

    assert!(ctx.is_in_a(term_a));
    assert!(ctx.is_in_b(term_b));
    assert!(!ctx.is_in_a(term_b));
    assert!(!ctx.is_in_b(term_a));
}

#[test]
fn test_shared_symbols() {
    let mut manager = TermManager::new();
    let mut ctx = InterpolationContext::new();

    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);

    // x appears in both partitions
    let term_a = manager.mk_add(vec![x, y]);
    let term_b = manager.mk_add(vec![x]);

    ctx.add_to_partition_a(term_a, &manager);
    ctx.add_to_partition_b(term_b, &manager);
    ctx.finalize();

    // x should be shared
    assert!(ctx.is_shared_symbol(x));
    // y should not be shared
    assert!(!ctx.is_shared_symbol(y));
}

#[test]
fn test_statistics() {
    let mut ctx = InterpolationContext::new();
    let mut manager = TermManager::new();

    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);

    ctx.add_to_partition_a(x, &manager);

    let stats = ctx.statistics();
    assert_eq!(stats.partition_a_size, 1);
    assert_eq!(stats.partition_b_size, 0);
}

#[test]
fn test_project_to_shared() {
    let mut manager = TermManager::new();
    let mut ctx = InterpolationContext::new();

    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);

    // Make x shared
    ctx.symbols_a.insert(x);
    ctx.symbols_b.insert(x);
    ctx.symbols_a.insert(y); // y only in A
    ctx.shared_symbols.insert(x);

    // Project a term containing both x and y
    let term = manager.mk_add(vec![x, y]);
    let projected = ctx.project_to_shared(term, &mut manager);

    // Should keep x, replace y
    assert!(manager.get(projected).is_some());
}
