//! `deep_walk_tests`: tests for `multi_pattern`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

#[test]
fn test_match_recursive_binds_and_rejects() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let a = manager.mk_var("a", int_sort);
    let b = manager.mk_var("b", int_sort);

    // Pattern f(x, x) matches f(a, a) but not f(a, b).
    let pattern = manager.mk_apply("f", [x, x], int_sort);
    let good = manager.mk_apply("f", [a, a], int_sort);
    let bad = manager.mk_apply("f", [a, b], int_sort);

    let matcher = MultiPatternMatcher::new_default();
    let x_name = manager.intern_str("x");

    let subst = matcher
        .match_recursive(pattern, good, Substitution::new(), &manager)
        .expect("match should succeed")
        .expect("pattern must match");
    assert_eq!(subst.get(&x_name), Some(a));

    assert!(
        matcher
            .match_recursive(pattern, bad, Substitution::new(), &manager)
            .expect("match should succeed")
            .is_none(),
        "inconsistent binding must be rejected"
    );
}

#[test]
fn test_match_recursive_deep_nesting_does_not_overflow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let x = manager.mk_var("x", int_sort);
            let a = manager.mk_var("a", int_sort);
            let (mut pattern, mut term) = (x, a);
            for _ in 0..60_000 {
                pattern = manager.mk_apply("f", [pattern], int_sort);
                term = manager.mk_apply("f", [term], int_sort);
            }

            let matcher = MultiPatternMatcher::new_default();
            matcher
                .match_recursive(pattern, term, Substitution::new(), &manager)
                .expect("match should succeed")
                .is_some()
        })
        .expect("thread spawn should succeed");

    assert!(handle.join().expect("deep match must not overflow"));
}
