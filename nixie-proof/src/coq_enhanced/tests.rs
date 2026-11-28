//! `tests`: tests for `coq_enhanced`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_coq_proof_term_var() {
    let term = CoqProofTerm::Var("H".to_string());
    assert_eq!(term.to_coq(), "H");
}

#[test]
fn test_coq_proof_term_app() {
    let term = CoqProofTerm::App {
        function: Box::new(CoqProofTerm::Var("f".to_string())),
        args: vec![
            CoqProofTerm::Var("x".to_string()),
            CoqProofTerm::Var("y".to_string()),
        ],
    };
    assert_eq!(term.to_coq(), "(f x y)");
}

#[test]
fn test_coq_proof_term_lambda() {
    let term = CoqProofTerm::Lambda {
        params: vec![("x".to_string(), CoqType::Prop)],
        body: Box::new(CoqProofTerm::Var("x".to_string())),
    };
    assert_eq!(term.to_coq(), "(fun (x : Prop) => x)");
}

#[test]
fn test_coq_type_arrow() {
    let ty = CoqType::Arrow(Box::new(CoqType::Prop), Box::new(CoqType::Prop));
    assert_eq!(ty.to_coq(), "(Prop -> Prop)");
}

#[test]
fn test_enhanced_exporter_creation() {
    let exporter = EnhancedCoqExporter::new();
    assert_eq!(exporter.node_to_ident.len(), 0);
}

#[test]
fn test_export_with_proof_terms() {
    let mut proof = Proof::new();
    let axiom = proof.add_axiom("P");
    let _conclusion = proof.add_inference("refl", vec![axiom], "P = P");

    let coq_code = export_to_coq_enhanced(&proof);
    assert!(coq_code.contains("reflexivity"));
    assert!(coq_code.contains("complete proof terms"));
}
