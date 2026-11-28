//! `tests`: tests for `unsat_core`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_unsat_core_creation() {
    let core = UnsatCore::new(vec![0, 2, 5], 10);
    assert_eq!(core.size(), 3);
    assert_eq!(core.total_assertions, 10);
    assert!((core.reduction_percent() - 70.0).abs() < 0.1);
}

#[test]
fn test_core_format() {
    let core = UnsatCore::new(vec![0, 1], 5);
    let names = vec!["(= x 1)".to_string(), "(= x 2)".to_string()];
    let formatted = core.format(&names);
    assert!(formatted.contains("2 of 5"));
    assert!(formatted.contains("(= x 1)"));
    assert!(formatted.contains("(= x 2)"));
}

#[test]
fn test_extract_core_from_output() {
    let output = "(a0 a2 a5)";
    let core = extract_core_from_output(output);
    assert!(core.is_some());
    let core = core.expect("test operation should succeed");
    assert_eq!(core.assertions, vec![0, 2, 5]);
}

#[test]
fn test_proof_dot_generation() {
    let proof = r#"
            (step s1 (assume (= x 1)))
            (step s2 (assume (= x 2)))
            (step s3 (resolution s1 s2))
        "#;

    let mut output = Vec::new();
    let result = generate_proof_dot(proof, &mut output);
    assert!(result.is_ok());

    let dot_str = String::from_utf8(output).expect("test operation should succeed");
    assert!(dot_str.contains("digraph proof"));
    assert!(dot_str.contains("rankdir=TB"));
    assert!(dot_str.contains("shape=box"));
}

#[test]
fn test_model_validation() {
    let model = r#"
            (define-fun x () Int 5)
            (define-fun y () Bool true)
        "#;

    let assertions = vec![
        "(= x 5)".to_string(),
        "(= y true)".to_string(),
        "(> z 10)".to_string(),
    ];

    let result = validate_model(model, &assertions);
    assert!(result.is_ok());
}
