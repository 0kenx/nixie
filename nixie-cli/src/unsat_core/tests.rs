//! `tests`: tests for `unsat_core`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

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
