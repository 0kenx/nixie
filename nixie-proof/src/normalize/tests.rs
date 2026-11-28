//! `tests`: tests for `normalize`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_normalize_proof_axioms() {
    let mut proof = Proof::new();
    proof.add_axiom("z");
    proof.add_axiom("a");
    proof.add_axiom("m");

    let normalized = normalize_proof(&proof);

    // Check that axioms are sorted
    let nodes: Vec<_> = normalized.nodes().iter().collect();
    assert_eq!(nodes.len(), 3);

    if let ProofStep::Axiom { conclusion } = &nodes[0].step {
        assert_eq!(conclusion, "a");
    } else {
        panic!("Expected axiom");
    }

    if let ProofStep::Axiom { conclusion } = &nodes[1].step {
        assert_eq!(conclusion, "m");
    } else {
        panic!("Expected axiom");
    }

    if let ProofStep::Axiom { conclusion } = &nodes[2].step {
        assert_eq!(conclusion, "z");
    } else {
        panic!("Expected axiom");
    }
}

#[test]
fn test_normalize_proof_with_inferences() {
    let mut proof = Proof::new();
    let z = proof.add_axiom("z");
    let a = proof.add_axiom("a");
    proof.add_inference("and", vec![z, a], "z ∧ a");

    let normalized = normalize_proof(&proof);

    assert_eq!(normalized.len(), 3);
}

#[test]
fn test_canonicalize_conclusions() {
    let mut proof = Proof::new();
    proof.add_axiom("p   q   r"); // Extra spaces
    proof.add_axiom("  x  y  "); // Leading/trailing spaces

    let canonical = canonicalize_conclusions(&proof);

    let nodes: Vec<_> = canonical.nodes().iter().collect();
    if let ProofStep::Axiom { conclusion } = &nodes[0].step {
        assert_eq!(conclusion, "p q r");
    } else {
        panic!("Expected axiom");
    }

    if let ProofStep::Axiom { conclusion } = &nodes[1].step {
        assert_eq!(conclusion, "x y");
    } else {
        panic!("Expected axiom");
    }
}

#[test]
fn test_canonicalize_string() {
    assert_eq!(canonicalize_string("  a  b  c  "), "a b c");
    assert_eq!(canonicalize_string("x"), "x");
    assert_eq!(canonicalize_string("  "), "");
}

#[test]
fn test_normalize_empty_proof() {
    let proof = Proof::new();
    let normalized = normalize_proof(&proof);
    assert!(normalized.is_empty());
}

#[test]
fn test_canonicalize_empty_proof() {
    let proof = Proof::new();
    let canonical = canonicalize_conclusions(&proof);
    assert!(canonical.is_empty());
}
