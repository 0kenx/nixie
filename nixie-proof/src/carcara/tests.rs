//! `tests`: tests for `carcara`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_carcara_proof_creation() {
    let proof = CarcaraProof::new();
    assert!(proof.is_empty());
    assert_eq!(proof.len(), 0);
}

#[test]
fn test_add_assume() {
    let mut proof = CarcaraProof::new();
    let idx = proof
        .add_assume("p")
        .expect("test operation should succeed");
    assert_eq!(idx, 1);
    assert_eq!(proof.len(), 1);
}

#[test]
fn test_add_step_with_premise() {
    let mut proof = CarcaraProof::new();
    let p1 = proof
        .add_assume("p")
        .expect("test operation should succeed");
    let p2 = proof
        .add_assume("q")
        .expect("test operation should succeed");

    let step = proof.add_step(
        vec!["(or p q)".to_string()],
        AletheRule::Resolution,
        vec![p1, p2],
        vec![],
    );

    assert!(step.is_ok());
    assert_eq!(proof.len(), 3);
}

#[test]
fn test_undefined_premise_error() {
    let mut proof = CarcaraProof::new();

    // Try to use premise 99 which doesn't exist
    let result = proof.add_step(
        vec!["p".to_string()],
        AletheRule::Resolution,
        vec![99],
        vec![],
    );

    assert!(result.is_err());
    assert!(result.unwrap_err().contains("not yet defined"));
}

#[test]
fn test_validation() {
    let mut proof = CarcaraProof::new();
    proof
        .add_assume("p")
        .expect("test operation should succeed");
    proof
        .add_assume("q")
        .expect("test operation should succeed");

    let result = proof.validate();
    assert!(result.is_ok());
}

#[test]
fn test_sequential_indices() {
    let mut proof = CarcaraProof::new();
    let i1 = proof
        .add_assume("p")
        .expect("test operation should succeed");
    let i2 = proof
        .add_assume("q")
        .expect("test operation should succeed");
    let i3 = proof
        .add_assume("r")
        .expect("test operation should succeed");

    assert_eq!(i1, 1);
    assert_eq!(i2, 2);
    assert_eq!(i3, 3);
}

#[test]
fn test_clear() {
    let mut proof = CarcaraProof::new();
    proof
        .add_assume("p")
        .expect("test operation should succeed");
    proof
        .add_assume("q")
        .expect("test operation should succeed");

    assert_eq!(proof.len(), 2);

    proof.clear();
    assert!(proof.is_empty());

    // After clear, indices should start from 1 again
    let idx = proof
        .add_assume("r")
        .expect("test operation should succeed");
    assert_eq!(idx, 1);
}

#[test]
fn test_anchor() {
    let mut proof = CarcaraProof::new();
    let idx = proof
        .add_anchor(vec![("x".to_string(), "Int".to_string())])
        .expect("test operation should succeed");
    assert_eq!(idx, 1);
    assert_eq!(proof.len(), 1);
}

#[test]
fn test_validate_for_carcara() {
    let mut alethe = AletheProof::new();
    alethe.assume("p");
    alethe.assume("q");

    let result = validate_for_carcara(&alethe);
    assert!(result.is_ok());
}

#[test]
fn test_to_carcara_format() {
    let mut alethe = AletheProof::new();
    let p = alethe.assume("p");
    let q = alethe.assume("q");
    alethe.step(
        vec!["(or p q)".to_string()],
        AletheRule::Resolution,
        vec![p, q],
        vec![],
    );

    let carcara = to_carcara_format(&alethe).expect("test operation should succeed");
    assert_eq!(carcara.len(), 3);
    assert!(carcara.validate().is_ok());
}
