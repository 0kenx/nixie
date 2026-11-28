//! `tests`: tests for `proof_check`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_proof_checker_creation() {
    let checker = ParallelProofChecker::default_config();
    assert_eq!(checker.config.chunk_size, 100);
}

#[test]
fn test_empty_proof() {
    let checker = ParallelProofChecker::default_config();
    let result = checker.check_proof(&[]);
    assert!(matches!(result, ProofCheckResult::Valid));
}

#[test]
fn test_proof_check_result() {
    let valid = ProofCheckResult::Valid;
    assert!(matches!(valid, ProofCheckResult::Valid));

    let invalid = ProofCheckResult::Invalid {
        step_id: 42,
        reason: "test".to_string(),
    };
    assert!(matches!(invalid, ProofCheckResult::Invalid { .. }));
}

// Finding 4: a well-formed but semantically unverified proof must report
// Incomplete, never a fabricated Valid.
#[test]
fn test_wellformed_proof_is_incomplete_not_valid() {
    let checker = ParallelProofChecker::default_config();
    let steps = vec![
        ProofStep {
            id: 1,
            rule: ProofRule::Input,
            premises: vec![],
        },
        ProofStep {
            id: 2,
            rule: ProofRule::Input,
            premises: vec![],
        },
        ProofStep {
            id: 3,
            rule: ProofRule::Resolution,
            premises: vec![1, 2],
        },
    ];
    let result = checker.check_proof(&steps);
    assert!(
        matches!(result, ProofCheckResult::Incomplete),
        "unverified proof must be Incomplete, got {result:?}"
    );
}

// A malformed step (premise referencing a later/self id, or a resolution
// with no premises) must be rejected as Invalid.
#[test]
fn test_malformed_proof_is_invalid() {
    let checker = ParallelProofChecker::default_config();
    let steps = vec![
        ProofStep {
            id: 1,
            rule: ProofRule::Input,
            premises: vec![],
        },
        // Resolution referencing a not-yet-defined id 5.
        ProofStep {
            id: 2,
            rule: ProofRule::Resolution,
            premises: vec![5],
        },
    ];
    let result = checker.check_proof(&steps);
    assert!(
        matches!(result, ProofCheckResult::Invalid { step_id: 2, .. }),
        "forward premise reference must be Invalid, got {result:?}"
    );
}

#[test]
fn test_resolution_without_premises_is_invalid() {
    let checker = ParallelProofChecker::default_config();
    let steps = vec![ProofStep {
        id: 1,
        rule: ProofRule::Resolution,
        premises: vec![],
    }];
    let result = checker.check_proof(&steps);
    assert!(matches!(result, ProofCheckResult::Invalid { .. }));
}
