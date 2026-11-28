//! `tests`: tests for `easy`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_check_sat_str_sat() {
    let result = EasySolver::check_sat_str("(declare-const x Int) (assert (> x 5)) (check-sat)");
    assert!(result.is_ok());
    assert_eq!(result.expect("should succeed"), "sat");
}

#[test]
fn test_check_sat_str_unsat() {
    let result = EasySolver::check_sat_str(
        "(declare-const x Int) (assert (> x 5)) (assert (< x 3)) (check-sat)",
    );
    assert!(result.is_ok());
    assert_eq!(result.expect("should succeed"), "unsat");
}

#[test]
fn test_builder_sat() {
    let mut solver = EasySolver::new();
    solver.int_var("x").assert_gt("x", 0).assert_lt("x", 10);
    assert!(solver.check_sat().is_sat());
}

#[test]
fn test_builder_unsat() {
    let mut solver = EasySolver::new();
    solver.int_var("x").assert_gt("x", 10).assert_lt("x", 5);
    assert!(solver.check_sat().is_unsat());
}

#[test]
fn test_is_sat_is_unsat() {
    let mut solver = EasySolver::new();
    solver.bool_var("p").assert_true("p");
    assert!(solver.is_sat());

    let mut solver2 = EasySolver::new();
    solver2.bool_var("p").assert_true("p").assert_false("p");
    assert!(solver2.is_unsat());
}

#[test]
fn test_get_model_value_int() {
    let mut solver = EasySolver::new();
    solver.int_var("x").assert_eq_int("x", 42);
    assert!(solver.check_sat().is_sat());
    assert_eq!(solver.get_int_value("x"), Some(42));
    assert_eq!(solver.get_model_value("x").as_deref(), Some("42"));
}

#[test]
fn test_get_model_value_bool() {
    let mut solver = EasySolver::new();
    solver.bool_var("p").assert_true("p");
    assert!(solver.check_sat().is_sat());
    assert_eq!(solver.get_bool_value("p"), Some(true));
}

#[test]
fn test_multiple_vars() {
    let mut solver = EasySolver::new();
    solver
        .int_var("x")
        .int_var("y")
        .assert_gt("x", 0)
        .assert_lt("y", 10)
        .assert_sum_eq("x", "y", 7);
    assert!(solver.check_sat().is_sat());
    // The solver should find values that satisfy x > 0, y < 10, x + y = 7
    // We just verify the sum constraint holds if model values are available
    if let (Some(x_val), Some(y_val)) = (solver.get_int_value("x"), solver.get_int_value("y")) {
        assert_eq!(x_val + y_val, 7);
    }
}

#[test]
fn test_push_pop() {
    let mut solver = EasySolver::new();
    solver.int_var("x").assert_gt("x", 0);
    solver.push();
    solver.assert_lt("x", -1);
    assert!(solver.is_unsat());
    solver.pop();
    assert!(solver.is_sat());
}

#[test]
fn test_ge_le_constraints() {
    let mut solver = EasySolver::new();
    solver.int_var("x").assert_ge("x", 5).assert_le("x", 5);
    assert!(solver.check_sat().is_sat());
    assert_eq!(solver.get_int_value("x"), Some(5));
}

#[test]
fn test_eq_vars_constraint() {
    let mut solver = EasySolver::new();
    solver
        .int_var("x")
        .int_var("y")
        .assert_eq_int("x", 10)
        .assert_eq_vars("x", "y");
    assert!(solver.check_sat().is_sat());
    assert_eq!(solver.get_int_value("y"), Some(10));
}

#[test]
fn test_neq_vars_constraint() {
    let mut solver = EasySolver::new();
    solver
        .int_var("x")
        .int_var("y")
        .assert_eq_int("x", 5)
        .assert_eq_int("y", 5)
        .assert_neq_vars("x", "y");
    assert!(solver.check_sat().is_unsat());
}

#[test]
fn test_easy_result_methods() {
    assert!(EasyResult::Sat.is_sat());
    assert!(!EasyResult::Sat.is_unsat());
    assert!(EasyResult::Unsat.is_unsat());
    assert!(EasyResult::Unknown.is_unknown());
    assert!(EasyResult::Error("test".into()).is_error());
    assert!(EasyResult::ResourceExhausted(ResourceExhausted::Timeout).is_resource_exhausted());
}

#[test]
fn test_timeout_integration() {
    let mut solver = EasySolver::new();
    solver
        .int_var("x")
        .assert_gt("x", 0)
        .timeout(Duration::from_secs(60));
    assert!(solver.check_sat().is_sat());
}

#[test]
fn test_reset() {
    let mut solver = EasySolver::new();
    solver.int_var("x").assert_gt("x", 0);
    assert!(solver.is_sat());
    solver.reset();
    assert!(solver.check_sat().is_sat());
}

#[test]
fn test_get_model_value_before_check() {
    let solver = EasySolver::new();
    assert!(solver.get_model_value("x").is_none());
    assert!(solver.get_int_value("x").is_none());
    assert!(solver.get_bool_value("x").is_none());
}

// Regression tests: `assert_*` on an undeclared variable name must not
// silently drop the constraint. Previously the builder methods matched
// on `self.vars.get(name)` and did nothing on `None`, so a typo'd
// variable name (e.g. asserting on "y" after declaring "Y") produced a
// solver result for a strictly weaker (incomplete) formula with no
// indication anything was wrong. They must now surface as
// `EasyResult::Error` from `check_sat`.

#[test]
fn test_assert_gt_unknown_var_is_reported() {
    let mut solver = EasySolver::new();
    solver.int_var("x").assert_gt("typo_x", 5);
    let result = solver.check_sat();
    assert!(result.is_error(), "expected Error, got {result:?}");
    if let EasyResult::Error(msg) = result {
        assert!(msg.contains("typo_x"));
    }
}

#[test]
fn test_assert_unknown_var_does_not_silently_solve_wrong_formula() {
    // Without the fix, this would silently drop the "x < 3" constraint
    // (typo: "xx") and incorrectly report Sat for what should be
    // detected as a builder error, since the real intended formula
    // (x > 5 AND x < 3) is unsatisfiable.
    let mut solver = EasySolver::new();
    solver.int_var("x").assert_gt("x", 5).assert_lt("xx", 3);
    let result = solver.check_sat();
    assert!(result.is_error(), "expected Error, got {result:?}");
}

#[test]
fn test_assert_eq_vars_unknown_reports_both_names() {
    let mut solver = EasySolver::new();
    solver.int_var("x").assert_eq_vars("x", "missing_y");
    let result = solver.check_sat();
    assert!(result.is_error());
    if let EasyResult::Error(msg) = result {
        assert!(msg.contains("missing_y"));
    }
}

#[test]
fn test_assert_sum_eq_unknown_var_reports_error() {
    let mut solver = EasySolver::new();
    solver.int_var("x").assert_sum_eq("x", "missing_y", 7);
    let result = solver.check_sat();
    assert!(result.is_error());
}

#[test]
fn test_reset_clears_pending_error() {
    let mut solver = EasySolver::new();
    solver.assert_gt("missing", 5);
    assert!(solver.check_sat().is_error());
    solver.reset();
    solver.int_var("x").assert_gt("x", 0);
    assert!(solver.check_sat().is_sat());
}

// `format_term_value` had no `TermKind::StringLit` arm, so any
// String-sorted model value fell through to the `_ => "?"` catch-all:
// a caller of this ergonomic API could not read a string result back at
// all. It now returns the raw string content, matching every sibling
// arm (`True`/`False`/`IntConst`/`RealConst`/`BitVecConst`), none of
// which render an SMT-LIB literal either – they render the plain value.

/// Control: plain ASCII passes through unchanged, with no quoting.
#[test]
fn test_format_term_value_string_lit_plain_ascii() {
    let mut solver = EasySolver::new();
    let sort = solver.tm.sorts.string_sort();
    let value = solver.format_term_value(&TermKind::StringLit("hello world".to_string()), sort);
    assert_eq!(value, "hello world");
}

/// A `"`, a `\`, a `\u`-prefixed literal substring, a non-ASCII code
/// point, and a control character must all survive verbatim: this is
/// the raw value, not an SMT-LIB literal, so none of them are escaped.
#[test]
fn test_format_term_value_string_lit_special_chars_are_not_smtlib_escaped() {
    let mut solver = EasySolver::new();
    let sort = solver.tm.sorts.string_sort();
    for raw in ["a\"b", "a\\b", "\\u0041", "caf\u{e9}", "line\u{0}break"] {
        let value = solver.format_term_value(&TermKind::StringLit(raw.to_string()), sort);
        assert_eq!(value, raw, "expected the raw string back unchanged");
    }
}

/// End-to-end regression for the defect as originally reported: before
/// the fix this returned `"?"` for *any* string value, regardless of
/// content.
#[test]
fn test_format_term_value_string_lit_is_never_a_bare_question_mark() {
    let mut solver = EasySolver::new();
    let sort = solver.tm.sorts.string_sort();
    let value = solver.format_term_value(&TermKind::StringLit(String::new()), sort);
    assert_ne!(value, "?");
    assert_eq!(value, "");
}
