//! `tests`: tests for `isabelle`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_isabelle_exporter_creation() {
    let exporter = IsabelleExporter::new("Test");
    assert_eq!(exporter.theory_name, "Test");
}

#[test]
fn test_default_exporter() {
    let exporter = IsabelleExporter::default();
    assert_eq!(exporter.theory_name, "GeneratedProof");
}

#[test]
fn test_fresh_ident() {
    let mut exporter = IsabelleExporter::new("Test");
    let id1 = exporter.fresh_ident("test");
    let id2 = exporter.fresh_ident("test");
    assert_ne!(id1, id2);
    assert!(id1.starts_with("test_"));
    assert!(id2.starts_with("test_"));
}

#[test]
fn test_escape_string() {
    assert_eq!(IsabelleExporter::escape_string("hello"), "hello");
    assert_eq!(IsabelleExporter::escape_string("a\\b"), "a\\\\b");
    assert_eq!(IsabelleExporter::escape_string("a\"b"), "a\\\"b");
    // Non-ASCII and control characters are neither `"` nor `\`, so they
    // pass through unchanged: Isabelle's outer-syntax term quotation
    // accepts raw UTF-8 text, and only `"`/`\` are special to it.
    assert_eq!(IsabelleExporter::escape_string("caf\u{e9}"), "caf\u{e9}");
    assert_eq!(IsabelleExporter::escape_string("a\u{0}b"), "a\u{0}b");
}

/// Confirmation (not a fix): a `"` in a conclusion could break the
/// enclosing `"..."` term quotation every proposition is wrapped in, but
/// `conclusion_to_prop` already routes every conclusion through
/// `escape_string` before embedding it, turning `"` into `\"`. This pins
/// that the *whole* export pipeline – not just the helper in isolation –
/// keeps the outer quotation balanced when a conclusion contains one.
#[test]
fn test_export_proof_conclusion_with_quote_keeps_outer_quotes_balanced() {
    let mut proof = Proof::new();
    proof.add_axiom("has \"quote\" inside");

    let isabelle_code = export_to_isabelle(&proof, "QuoteProof");
    assert!(
        isabelle_code.contains("\\\"quote\\\""),
        "the quote must be escaped, not raw, in: {isabelle_code}"
    );
    for line in isabelle_code.lines().filter(|l| l.contains(": \"")) {
        let after = line.split_once(": \"").expect("filtered line matches").1;
        let mut chars = after.chars();
        let mut terminated = false;
        while let Some(c) = chars.next() {
            if c == '\\' {
                chars.next();
                continue;
            }
            if c == '"' {
                terminated = true;
                break;
            }
        }
        assert!(
            terminated,
            "outer term quotation never reaches an unescaped closing quote in: {line}"
        );
    }
}

#[test]
fn test_export_simple_proof() {
    let mut proof = Proof::new();
    let _axiom = proof.add_axiom("P");

    let isabelle_code = export_to_isabelle(&proof, "SimpleProof");
    assert!(isabelle_code.contains("theory SimpleProof"));
    assert!(isabelle_code.contains("imports Main"));
    assert!(isabelle_code.contains("axiomatization"));
    assert!(isabelle_code.contains("end"));
}

#[test]
fn test_export_inference_proof() {
    let mut proof = Proof::new();
    let axiom1 = proof.add_axiom("P");
    let axiom2 = proof.add_axiom("P -> Q");
    let _conclusion = proof.add_inference("modus_ponens", vec![axiom1, axiom2], "Q");

    let isabelle_code = export_to_isabelle(&proof, "InferenceProof");
    assert!(isabelle_code.contains("lemma"));
    assert!(isabelle_code.contains("modus_ponens"));
    assert!(isabelle_code.contains("sorry"));
}

#[test]
fn test_export_theory_proof() {
    let theory_proof = TheoryProof::new();
    let isabelle_code = export_theory_to_isabelle(&theory_proof, "TheoryProof");
    assert!(isabelle_code.contains("theory TheoryProof"));
    assert!(isabelle_code.contains("theory proof"));
    assert!(isabelle_code.contains("end"));
}

#[test]
fn test_main_result_generation() {
    let mut proof = Proof::new();
    let _axiom = proof.add_axiom("P");

    let isabelle_code = export_to_isabelle(&proof, "Test");
    assert!(isabelle_code.contains("theorem main_result"));
    assert!(isabelle_code.contains("proof -"));
    assert!(isabelle_code.contains("qed"));
}
