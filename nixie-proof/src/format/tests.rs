//! `tests`: tests for `format`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_format_extension() {
    assert_eq!(ProofFormat::Coq.extension(), "v");
    assert_eq!(ProofFormat::Lean4.extension(), "lean");
    assert_eq!(ProofFormat::Isabelle.extension(), "thy");
}

#[test]
fn test_format_name() {
    assert_eq!(ProofFormat::Coq.name(), "Coq");
    assert_eq!(ProofFormat::Lean3.name(), "Lean 3");
    assert_eq!(ProofFormat::Isabelle.name(), "Isabelle/HOL");
}

#[test]
fn test_format_display() {
    assert_eq!(ProofFormat::Coq.to_string(), "Coq");
    assert_eq!(ProofFormat::Lean4.to_string(), "Lean 4");
}

#[test]
fn test_convert_to_coq() {
    let mut proof = Proof::new();
    proof.add_axiom("p");

    let result = ProofFormat::Coq.convert(&proof);
    assert!(!result.is_empty());
}

#[test]
fn test_convert_to_lean() {
    let mut proof = Proof::new();
    proof.add_axiom("p");

    let result = ProofFormat::Lean4.convert(&proof);
    assert!(!result.is_empty());
}

#[test]
fn test_convert_to_isabelle() {
    let mut proof = Proof::new();
    proof.add_axiom("p");

    let result = ProofFormat::Isabelle.convert(&proof);
    assert!(!result.is_empty());
}

#[test]
fn test_quick_conversion_coq() {
    let mut proof = Proof::new();
    proof.add_axiom("p");

    let result = quick::to_coq(&proof);
    assert!(!result.is_empty());
}

#[test]
fn test_quick_conversion_lean() {
    let mut proof = Proof::new();
    proof.add_axiom("p");

    let result = quick::to_lean(&proof);
    assert!(!result.is_empty());
}

#[test]
fn test_quick_conversion_isabelle() {
    let mut proof = Proof::new();
    proof.add_axiom("p");

    let result = quick::to_isabelle(&proof);
    assert!(!result.is_empty());
}
