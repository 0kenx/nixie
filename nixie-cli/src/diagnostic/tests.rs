//! `tests`: tests for `diagnostic`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_syntax_check_balanced() {
    let script = "(declare-const x Int) (assert (= x 5))";
    let issues = check_syntax(script);
    assert!(issues.is_empty());
}

#[test]
fn test_syntax_check_unbalanced() {
    let script = "(declare-const x Int) (assert (= x 5)";
    let issues = check_syntax(script);
    assert!(!issues.is_empty());
    assert_eq!(issues[0].severity, IssueSeverity::Error);
}

#[test]
fn test_symbol_check_undeclared() {
    let script = "(assert (= x 5))";
    let issues = check_symbols(script);
    assert!(!issues.is_empty());
    assert!(issues.iter().any(|i| i.description.contains("Undeclared")));
}

#[test]
fn test_symbol_check_unused() {
    let script = "(declare-const x Int) (declare-const y Int) (assert (= x 5))";
    let issues = check_symbols(script);
    assert!(issues.iter().any(|i| i.description.contains("never used")));
}

#[test]
fn test_full_diagnostic() {
    let script = r#"
            (declare-const x Int)
            (assert (= x 5))
            (check-sat)
        "#;
    let result = diagnose_problem(script);
    assert_eq!(result.status, DiagnosticStatus::Healthy);
}

#[test]
fn test_diagnostic_with_errors() {
    let script = "(assert (= x 5))"; // Undeclared x
    let result = diagnose_problem(script);
    assert_eq!(result.status, DiagnosticStatus::Error);
    assert!(result.summary.errors > 0);
}
