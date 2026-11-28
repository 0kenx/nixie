//! `tests`: tests for `proof_transform`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::proof::ProofRule;

#[test]
fn test_empty_nd_proof() {
    let proof = NaturalDeductionProof::new();
    assert_eq!(proof.size(), 0);
}

#[test]
fn test_nd_proof_add_node() {
    let mut proof = NaturalDeductionProof::new();
    let id = proof.new_id();

    let node = NaturalDeductionNode {
        id,
        rule: NaturalDeductionRule::Assume,
        conclusion: TermId(1),
        premises: Vec::new(),
    };

    proof.add_node(node);
    assert_eq!(proof.size(), 1);
}

#[test]
fn test_resolution_to_nd_empty() {
    let res_proof = Proof::new();
    let manager = TermManager::new();

    let nd_proof = resolution_to_natural_deduction(&res_proof, &manager);
    assert_eq!(nd_proof.size(), 0);
}

#[test]
fn test_resolution_to_nd_simple() {
    let mut res_proof = Proof::new();
    let manager = TermManager::new();

    // Create a simple proof with one assumption
    let node = ProofNode::new(
        ProofId(0),
        ProofRule::Assume {
            name: Some("H1".to_string()),
        },
        TermId(1),
    );
    res_proof.add_node(node);
    res_proof.set_root(ProofId(0));

    let nd_proof = resolution_to_natural_deduction(&res_proof, &manager);
    assert_eq!(nd_proof.size(), 1);

    let nd_node = nd_proof
        .get_node(ProofId(0))
        .expect("test operation should succeed");
    assert_eq!(nd_node.rule, NaturalDeductionRule::Assume);
}

#[test]
fn test_generate_lfsc_certificate() {
    let proof = Proof::new();
    let cert = generate_lfsc_certificate(&proof);
    assert!(cert.contains("LFSC"));
    assert!(cert.contains("Nixie"));
}

#[test]
fn test_generate_alethe_certificate() {
    let proof = Proof::new();
    let cert = generate_alethe_certificate(&proof);
    assert!(cert.contains("Alethe"));
    assert!(cert.contains("Nixie"));
}

#[test]
fn test_generate_drat_certificate() {
    let proof = Proof::new();
    let cert = generate_drat_certificate(&proof);
    assert!(cert.contains("DRAT"));
}

#[test]
fn test_generate_coq_certificate() {
    let proof = Proof::new();
    let cert = generate_coq_certificate(&proof);
    assert!(cert.contains("Coq"));
    assert!(cert.contains("Theorem"));
}

#[test]
fn test_generate_isabelle_certificate() {
    let proof = Proof::new();
    let cert = generate_isabelle_certificate(&proof);
    assert!(cert.contains("Isabelle"));
    assert!(cert.contains("lemma"));
}

#[test]
fn test_certificate_format_variants() {
    let proof = Proof::new();
    let manager = TermManager::new();

    // Test all formats
    for format in [
        CertificateFormat::LFSC,
        CertificateFormat::Alethe,
        CertificateFormat::DRAT,
        CertificateFormat::Coq,
        CertificateFormat::Isabelle,
    ] {
        let cert = generate_certificate(&proof, format, &manager);
        assert!(!cert.is_empty());
    }
}
