//! `tests`: tests for `inference`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

#[test]
fn test_infer_bool_constants() {
    let manager = TermManager::new();
    let t = manager.mk_true();
    let f = manager.mk_false();

    if let Some(true_term) = manager.get(t) {
        let inferred = infer_term_sort(true_term, &manager).expect("test operation should succeed");
        assert_eq!(inferred, manager.sorts.bool_sort);
    }

    if let Some(false_term) = manager.get(f) {
        let inferred =
            infer_term_sort(false_term, &manager).expect("test operation should succeed");
        assert_eq!(inferred, manager.sorts.bool_sort);
    }
}

#[test]
fn test_infer_int_const() {
    let mut manager = TermManager::new();
    let five = manager.mk_int(5);

    if let Some(term) = manager.get(five) {
        let inferred = infer_term_sort(term, &manager).expect("test operation should succeed");
        assert_eq!(inferred, manager.sorts.int_sort);
    }
}

#[test]
fn test_infer_arithmetic() {
    let mut manager = TermManager::new();
    let five = manager.mk_int(5);
    let ten = manager.mk_int(10);
    let sum = manager.mk_add(vec![five, ten]);

    if let Some(term) = manager.get(sum) {
        let inferred = infer_term_sort(term, &manager).expect("test operation should succeed");
        assert_eq!(inferred, manager.sorts.int_sort);
    }
}

#[test]
fn test_infer_comparison() {
    let mut manager = TermManager::new();
    let five = manager.mk_int(5);
    let ten = manager.mk_int(10);
    let lt = manager.mk_lt(five, ten);

    if let Some(term) = manager.get(lt) {
        let inferred = infer_term_sort(term, &manager).expect("test operation should succeed");
        assert_eq!(inferred, manager.sorts.bool_sort);
    }
}

#[test]
fn test_infer_boolean_ops() {
    let mut manager = TermManager::new();
    let t = manager.mk_true();
    let f = manager.mk_false();
    let and = manager.mk_and(vec![t, f]);

    if let Some(term) = manager.get(and) {
        let inferred = infer_term_sort(term, &manager).expect("test operation should succeed");
        assert_eq!(inferred, manager.sorts.bool_sort);
    }
}

#[test]
fn test_infer_ite() {
    let mut manager = TermManager::new();
    let cond = manager.mk_true();
    let five = manager.mk_int(5);
    let ten = manager.mk_int(10);
    let ite = manager.mk_ite(cond, five, ten);

    if let Some(term) = manager.get(ite) {
        let inferred = infer_term_sort(term, &manager).expect("test operation should succeed");
        assert_eq!(inferred, manager.sorts.int_sort);
    }
}

#[test]
fn test_check_homogeneous_sorts() {
    let mut manager = TermManager::new();
    let five = manager.mk_int(5);
    let ten = manager.mk_int(10);

    let location = crate::error::SourceLocation::start();
    let span = crate::error::SourceSpan::from_location(location);

    let result = check_homogeneous_sorts(&[five, ten], &manager, span);
    assert!(result.is_ok());
    assert_eq!(
        result.expect("test operation should succeed"),
        manager.sorts.int_sort
    );
}

#[test]
fn test_check_sort_compatibility_success() {
    let manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let location = crate::error::SourceLocation::start();
    let span = crate::error::SourceSpan::from_location(location);

    let result = check_sort_compatibility(int_sort, int_sort, &manager.sorts, span);
    assert!(result.is_ok());
}

#[test]
fn test_check_sort_compatibility_failure() {
    let manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    let location = crate::error::SourceLocation::start();
    let span = crate::error::SourceSpan::from_location(location);

    let result = check_sort_compatibility(int_sort, bool_sort, &manager.sorts, span);
    assert!(result.is_err());
}

#[test]
fn test_format_sort_nested_array() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;
    let inner = manager.sorts.array(int_sort, bool_sort);
    let outer = manager.sorts.array(inner, int_sort);

    assert_eq!(
        format_sort(outer, &manager.sorts),
        "(Array (Array Int Bool) Int)"
    );
}

#[test]
fn test_format_sort_deep_nesting_does_not_overflow() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let mut current = int_sort;
            for _ in 0..6_250 {
                current = manager.sorts.array(int_sort, current);
            }
            // Formatting an error message must not overflow the stack.
            let rendered = format_sort(current, &manager.sorts);
            (
                rendered.starts_with("(Array Int (Array Int "),
                // The innermost level is `(Array Int Int)`.
                rendered.contains("Int Int)"),
                rendered.matches("(Array").count(),
            )
        })
        .expect("thread spawn should succeed");

    let (starts, ends, count) = handle.join().expect("deep formatting must not overflow");
    assert!(starts);
    assert!(ends);
    assert_eq!(count, 6_250);
}
