//! `tests`: tests for `validation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_validator_new() {
    let validator = FormatValidator::new();
    assert!(!validator.allow_empty);
    assert!(validator.check_cycles);
    assert!(validator.validate_syntax);
}

#[test]
fn test_validator_with_settings() {
    let validator = FormatValidator::new()
        .allow_empty(true)
        .check_cycles(false)
        .validate_syntax(false);
    assert!(validator.allow_empty);
    assert!(!validator.check_cycles);
    assert!(!validator.validate_syntax);
}

#[test]
fn test_validate_empty_proof() {
    let validator = FormatValidator::new();
    let proof = Proof::new();
    assert!(validator.validate_proof(&proof).is_err());

    let validator = FormatValidator::new().allow_empty(true);
    assert!(validator.validate_proof(&proof).is_ok());
}

#[test]
fn test_validate_syntax_balanced_parens() {
    let validator = FormatValidator::new();
    assert!(validator.validate_conclusion_syntax("(x = y)").is_ok());
    assert!(validator.validate_conclusion_syntax("f(x, g(y))").is_ok());
}

#[test]
fn test_validate_syntax_unbalanced_parens() {
    let validator = FormatValidator::new();
    assert!(validator.validate_conclusion_syntax("(x = y").is_err());
    assert!(validator.validate_conclusion_syntax("x = y)").is_err());
}

#[test]
fn test_validate_syntax_empty() {
    let validator = FormatValidator::new();
    assert!(validator.validate_conclusion_syntax("").is_err());
    assert!(validator.validate_conclusion_syntax("   ").is_err());
}

#[test]
fn test_validation_error_display() {
    let err = ValidationError::EmptyProof;
    assert_eq!(err.to_string(), "Proof is empty");

    let err = ValidationError::MissingField {
        field: "conclusion".to_string(),
        location: "step 5".to_string(),
    };
    assert!(err.to_string().contains("Missing required field"));
}

#[test]
fn test_validate_nonempty_proof() {
    let validator = FormatValidator::new();
    let mut proof = Proof::new();
    proof.add_axiom("x = x");
    assert!(validator.validate_proof(&proof).is_ok());
}

#[test]
fn test_validate_with_invalid_syntax() {
    let validator = FormatValidator::new();
    assert!(validator.validate_conclusion_syntax("(x = y").is_err());
}

/// The stack size and `CHAIN_LEN` are scaled together on purpose: what is
/// pinned is the ratio, ~17 bytes per DFS frame, which no real call frame
/// fits into. Never raise one without raising the other.
#[test]
fn test_cycle_check_deep_premise_chain_does_not_overflow() {
    const CHAIN_LEN: u32 = 7_500;

    let handle = std::thread::Builder::new()
        .stack_size(1 << 17)
        .spawn(|| {
            // A resolution-style chain: every step's only premise is the
            // previous step, so the DFS depth equals the chain length.
            let mut proof = Proof::new();
            let mut current = proof.add_axiom("c0");
            for i in 1..CHAIN_LEN {
                current = proof.add_inference("resolve", vec![current], format!("c{i}"));
            }

            FormatValidator::new().validate_proof(&proof)
        })
        .expect("thread spawn should succeed");

    assert!(
        handle
            .join()
            .expect("deep cycle check must not overflow")
            .is_ok(),
        "an acyclic chain must validate"
    );
}

#[test]
fn test_cycle_check_shared_premises_are_visited_once() {
    // A diamond DAG: without the `visited` set this re-expands
    // exponentially. 60 levels would be 2^60 visits.
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut proof = Proof::new();
            let mut left = proof.add_axiom("l0");
            let mut right = proof.add_axiom("r0");
            for i in 1..60u32 {
                let next_left = proof.add_inference("resolve", vec![left, right], format!("l{i}"));
                let next_right = proof.add_inference("resolve", vec![right, left], format!("r{i}"));
                left = next_left;
                right = next_right;
            }
            FormatValidator::new().validate_proof(&proof)
        })
        .expect("thread spawn should succeed");

    assert!(handle.join().expect("diamond check must terminate").is_ok());
}

#[test]
fn test_cycle_check_still_detects_a_cycle() {
    use crate::proof::ProofNodeId;

    let mut proof = Proof::new();
    // p0, then a mutually-referential pair: p1's premise is p2 (a
    // forward reference that becomes valid once p2 exists) and p2's
    // premise is p1.
    let first = proof.add_axiom("a");
    assert_eq!(first, ProofNodeId(0));
    let second = proof.add_inference("resolve", vec![ProofNodeId(2)], "b");
    let third = proof.add_inference("resolve", vec![ProofNodeId(1)], "c");
    assert_eq!((second, third), (ProofNodeId(1), ProofNodeId(2)));

    let err = FormatValidator::new()
        .validate_proof(&proof)
        .expect_err("a cycle must be reported");
    match err {
        ValidationError::CircularDependency { steps } => {
            let mut seen = FxHashSet::default();
            let repeated = steps.iter().any(|s| !seen.insert(s.clone()));
            assert!(repeated, "the path must revisit a node: {steps:?}");
        }
        other => panic!("expected CircularDependency, got {other:?}"),
    }
}
