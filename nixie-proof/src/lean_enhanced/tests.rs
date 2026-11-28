//! `tests`: tests for `lean_enhanced`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_lean_proof_term_var() {
    let term = LeanProofTerm::Var("H".to_string());
    assert_eq!(term.to_lean(), "H");
}

#[test]
fn test_lean_proof_term_lambda() {
    let term = LeanProofTerm::Lambda {
        params: vec![("x".to_string(), LeanType::Prop)],
        body: Box::new(LeanProofTerm::Var("x".to_string())),
    };
    assert_eq!(term.to_lean(), "fun (x : Prop) => x");
}

#[test]
fn test_lean_tactic_rfl() {
    let tactic = LeanTactic::Rfl;
    assert_eq!(tactic.to_lean(), "rfl");
}

#[test]
fn test_lean_tactic_apply() {
    let tactic = LeanTactic::Apply("foo".to_string());
    assert_eq!(tactic.to_lean(), "apply foo");
}

#[test]
fn test_export_with_proof_terms() {
    let mut proof = Proof::new();
    let axiom = proof.add_axiom("P");
    let _conclusion = proof.add_inference("refl", vec![axiom], "P = P");

    let lean_code = export_to_lean_enhanced(&proof);
    assert!(lean_code.contains("rfl"));
    assert!(lean_code.contains("complete proof terms"));
}
