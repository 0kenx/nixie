//! `tests`: tests for `isabelle_enhanced`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_isabelle_method_auto() {
    let method = IsabelleMethod::Auto;
    assert_eq!(method.to_isabelle(), "auto");
}

#[test]
fn test_isabelle_method_simp() {
    let method = IsabelleMethod::Simp {
        lemmas: vec!["foo".to_string(), "bar".to_string()],
    };
    assert_eq!(method.to_isabelle(), "simp add: foo bar");
}

#[test]
fn test_isabelle_type_fun() {
    let ty = IsabelleType::Fun(Box::new(IsabelleType::Int), Box::new(IsabelleType::Bool));
    assert_eq!(ty.to_isabelle(), "int ⇒ bool");
}

#[test]
fn test_enhanced_exporter_creation() {
    let exporter = EnhancedIsabelleExporter::new("Test");
    assert_eq!(exporter.theory_name, "Test");
    assert!(exporter.use_isar);
}

#[test]
fn test_apply_style_exporter() {
    let exporter = EnhancedIsabelleExporter::new("Test").with_apply_style();
    assert!(!exporter.use_isar);
}

#[test]
fn test_export_with_isar_proofs() {
    let mut proof = Proof::new();
    let axiom = proof.add_axiom("P");
    let _conclusion = proof.add_inference("refl", vec![axiom], "P = P");

    let isabelle_code = export_to_isabelle_enhanced(&proof, "TestProof");
    assert!(isabelle_code.contains("complete Isar proofs"));
    assert!(isabelle_code.contains("theory TestProof"));
}
