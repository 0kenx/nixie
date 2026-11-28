//! `tests`: tests for `coq`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_coq_exporter_creation() {
    let exporter = CoqExporter::new();
    assert_eq!(exporter.definitions.len(), 0);
    assert_eq!(exporter.lemmas.len(), 0);
}

#[test]
fn test_fresh_ident() {
    let mut exporter = CoqExporter::new();
    let id1 = exporter.fresh_ident("test");
    let id2 = exporter.fresh_ident("test");
    assert_ne!(id1, id2);
    assert!(id1.starts_with("test_"));
    assert!(id2.starts_with("test_"));
}

#[test]
fn test_escape_string() {
    assert_eq!(CoqExporter::escape_string("hello"), "hello");
    assert_eq!(CoqExporter::escape_string("a\\b"), "a\\\\b");
    assert_eq!(CoqExporter::escape_string("a\"b"), "a\\\"b");
    assert_eq!(CoqExporter::escape_string("a\nb"), "a\\nb");
    // Non-ASCII and control characters are neither `"` nor `\`, so they
    // pass through unchanged: Coq string literals accept raw UTF-8, and
    // only `"`/`\` are special to them.
    assert_eq!(CoqExporter::escape_string("caf\u{e9}"), "caf\u{e9}");
    assert_eq!(CoqExporter::escape_string("a\u{0}b"), "a\u{0}b");
}

/// Confirmation (not a fix): a `"` in a conclusion could break the
/// `"..."` Coq string literal `conclusion_to_prop` wraps every
/// proposition in, but every conclusion already routes through
/// `escape_string` first, turning `"` into `\"`. This pins that the
/// *whole* export pipeline keeps that string literal balanced.
#[test]
fn test_export_proof_conclusion_with_quote_keeps_string_literal_balanced() {
    let mut proof = Proof::new();
    proof.add_axiom("has \"quote\" inside");

    let coq_code = export_to_coq(&proof);
    assert!(
        coq_code.contains("\\\"quote\\\""),
        "the quote must be escaped, not raw, in: {coq_code}"
    );
    for line in coq_code.lines().filter(|l| l.contains("Prop_of_string \"")) {
        let after = line
            .split_once("Prop_of_string \"")
            .expect("filtered line matches")
            .1;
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
            "the Prop_of_string literal never reaches an unescaped closing quote in: {line}"
        );
    }
}

#[test]
fn test_export_simple_proof() {
    let mut proof = Proof::new();
    let _axiom = proof.add_axiom("P");

    let coq_code = export_to_coq(&proof);
    assert!(coq_code.contains("Require Import"));
    assert!(coq_code.contains("Axiom"));
    assert!(coq_code.contains("Prop_of_string"));
}

#[test]
fn test_export_inference_proof() {
    let mut proof = Proof::new();
    let axiom1 = proof.add_axiom("P");
    let axiom2 = proof.add_axiom("P -> Q");
    let _conclusion = proof.add_inference("modus_ponens", vec![axiom1, axiom2], "Q");

    let coq_code = export_to_coq(&proof);
    assert!(coq_code.contains("Lemma"));
    assert!(coq_code.contains("modus_ponens"));
}

#[test]
fn test_export_theory_proof() {
    let theory_proof = TheoryProof::new();
    let coq_code = export_theory_to_coq(&theory_proof);
    assert!(coq_code.contains("theory proof"));
    assert!(coq_code.contains("Require Import"));
}
