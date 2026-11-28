//! `tests`: tests for `lean`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_lean_exporter_creation() {
    let exporter = LeanExporter::new();
    assert!(exporter.use_lean4);
}

#[test]
fn test_lean3_exporter_creation() {
    let exporter = LeanExporter::lean3();
    assert!(!exporter.use_lean4);
}

#[test]
fn test_fresh_ident() {
    let mut exporter = LeanExporter::new();
    let id1 = exporter.fresh_ident("test");
    let id2 = exporter.fresh_ident("test");
    assert_ne!(id1, id2);
    assert!(id1.starts_with("test_"));
    assert!(id2.starts_with("test_"));
}

#[test]
fn test_escape_string() {
    assert_eq!(LeanExporter::escape_string("hello"), "hello");
    assert_eq!(LeanExporter::escape_string("a\\b"), "a\\\\b");
    assert_eq!(LeanExporter::escape_string("a\"b"), "a\\\"b");
    // Non-ASCII and control characters are neither `"` nor `\`, so they
    // pass through unchanged: Lean string literals accept raw UTF-8, and
    // only `"`/`\` are special to them.
    assert_eq!(LeanExporter::escape_string("caf\u{e9}"), "caf\u{e9}");
    assert_eq!(LeanExporter::escape_string("a\u{0}b"), "a\u{0}b");
}

/// Confirmation (not a fix): a `"` in a conclusion could break the
/// `"..."` Lean string literal `conclusion_to_prop` wraps every
/// proposition in, but every conclusion already routes through
/// `escape_string` first, turning `"` into `\"`. This pins that the
/// *whole* export pipeline keeps that string literal balanced.
#[test]
fn test_export_proof_conclusion_with_quote_keeps_string_literal_balanced() {
    let mut proof = Proof::new();
    proof.add_axiom("has \"quote\" inside");

    let lean_code = export_to_lean(&proof);
    assert!(
        lean_code.contains("\\\"quote\\\""),
        "the quote must be escaped, not raw, in: {lean_code}"
    );
    for line in lean_code.lines().filter(|l| l.contains("PropOf \"")) {
        let after = line
            .split_once("PropOf \"")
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
            "the PropOf string literal never reaches an unescaped closing quote in: {line}"
        );
    }
}

#[test]
fn test_export_simple_proof_lean4() {
    let mut proof = Proof::new();
    let _axiom = proof.add_axiom("P");

    let lean_code = export_to_lean(&proof);
    assert!(lean_code.contains("import Std"));
    assert!(lean_code.contains("axiom"));
    assert!(lean_code.contains("PropOf"));
}

#[test]
fn test_export_simple_proof_lean3() {
    let mut proof = Proof::new();
    let _axiom = proof.add_axiom("P");

    let lean_code = export_to_lean3(&proof);
    assert!(lean_code.contains("import logic"));
    assert!(lean_code.contains("axiom"));
}

#[test]
fn test_export_inference_proof() {
    let mut proof = Proof::new();
    let axiom1 = proof.add_axiom("P");
    let axiom2 = proof.add_axiom("P -> Q");
    let _conclusion = proof.add_inference("modus_ponens", vec![axiom1, axiom2], "Q");

    let lean_code = export_to_lean(&proof);
    assert!(lean_code.contains("theorem"));
    assert!(lean_code.contains("modus_ponens"));
    assert!(lean_code.contains("by"));
}

#[test]
fn test_export_theory_proof() {
    let theory_proof = TheoryProof::new();
    let lean_code = export_theory_to_lean(&theory_proof);
    assert!(lean_code.contains("theory proof"));
    assert!(lean_code.contains("import Std"));
}
