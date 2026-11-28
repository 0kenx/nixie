//! `tests`: tests for `proof_checker`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_proof_creation() {
    let mut proof = Proof::new();
    proof.add_step(ProofStep {
        id: 1,
        clause: vec![1, 2],
        rule: "axiom".to_string(),
        parents: vec![],
        metadata: HashMap::new(),
    });

    assert_eq!(proof.steps.len(), 1);
    assert!(proof.roots.contains(&1));
}

#[test]
fn test_simple_resolution() {
    let mut proof = Proof::new();

    // Axiom 1: [1, 2]
    proof.add_step(ProofStep {
        id: 1,
        clause: vec![1, 2],
        rule: "axiom".to_string(),
        parents: vec![],
        metadata: HashMap::new(),
    });

    // Axiom 2: [-1, 3]
    proof.add_step(ProofStep {
        id: 2,
        clause: vec![-1, 3],
        rule: "axiom".to_string(),
        parents: vec![],
        metadata: HashMap::new(),
    });

    // Resolution on 1: [2, 3]
    proof.add_step(ProofStep {
        id: 3,
        clause: vec![2, 3],
        rule: "resolution".to_string(),
        parents: vec![1, 2],
        metadata: HashMap::new(),
    });

    assert!(proof.verify().is_ok());
}

#[test]
fn test_proof_parsing() {
    let proof_text = r#"
            1: axiom -> [1, 2]
            2: axiom -> [-1, 3]
            3: resolution 1 2 -> [2, 3]
            4: axiom -> [-2]
            5: resolution 3 4 -> [3]
            6: axiom -> [-3]
            7: resolution 5 6 -> []
        "#;

    let proof = parse_simple_proof(proof_text).expect("test operation should succeed");
    assert_eq!(proof.steps.len(), 7);
    assert!(proof.verify().is_ok());
    assert_eq!(proof.conclusion, Some(7));
}

#[test]
fn test_unsat_core_extraction() {
    let proof_text = r#"
            1: axiom -> [1]
            2: axiom -> [-1]
            3: resolution 1 2 -> []
        "#;

    let proof = parse_simple_proof(proof_text).expect("test operation should succeed");
    let core = proof.extract_unsat_core();

    assert_eq!(core.len(), 2);
    assert!(core.contains(&1));
    assert!(core.contains(&2));
}

#[test]
fn test_invalid_resolution() {
    let mut proof = Proof::new();

    proof.add_step(ProofStep {
        id: 1,
        clause: vec![1, 2],
        rule: "axiom".to_string(),
        parents: vec![],
        metadata: HashMap::new(),
    });

    proof.add_step(ProofStep {
        id: 2,
        clause: vec![1, 3],
        rule: "axiom".to_string(),
        parents: vec![],
        metadata: HashMap::new(),
    });

    // Invalid resolution - no complementary literals
    proof.add_step(ProofStep {
        id: 3,
        clause: vec![2, 3],
        rule: "resolution".to_string(),
        parents: vec![1, 2],
        metadata: HashMap::new(),
    });

    assert!(proof.verify().is_err());
}
