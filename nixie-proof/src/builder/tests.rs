//! `tests`: tests for `builder`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_proof_builder_basic() {
    let mut builder = ProofBuilder::new("p");
    let root = builder
        .get_named("root")
        .expect("test operation should succeed");
    let p2 = builder.axiom("q", Some("q_axiom".to_string()));
    let p3 = builder.inference("and", vec![root, p2], "(and p q)", None);

    builder.set_root(p3);

    let proof = builder.build();
    assert_eq!(proof.len(), 3);
}

#[test]
fn test_proof_builder_named() {
    let mut builder = ProofBuilder::new("p");
    builder.axiom("q", Some("q".to_string()));
    builder.axiom("r", Some("r".to_string()));

    let q_id = builder
        .get_named("q")
        .expect("test operation should succeed");
    let r_id = builder
        .get_named("r")
        .expect("test operation should succeed");

    assert!(builder.proof.get_node(q_id).is_some());
    assert!(builder.proof.get_node(r_id).is_some());
}

#[test]
fn test_theory_proof_builder() {
    let mut builder = TheoryProofBuilder::new();

    let s1 = builder.axiom(
        TheoryRule::Custom("assert".into()),
        "(= x y)",
        Some("xy_eq".to_string()),
    );
    let s2 = builder.axiom(
        TheoryRule::Custom("assert".into()),
        "(= y z)",
        Some("yz_eq".to_string()),
    );

    builder.trans(s1, s2, "x", "z", Some("xz_eq".to_string()));

    let proof = builder.build();
    assert_eq!(proof.len(), 3);
}

#[test]
fn test_theory_proof_builder_refl() {
    let mut builder = TheoryProofBuilder::new();
    builder.refl("x", Some("x_refl".to_string()));

    assert!(builder.get_named("x_refl").is_some());

    let proof = builder.build();
    assert_eq!(proof.len(), 1);
}

/// A proof object that is *built* is only evidence of anything once it
/// is *checked*: this round-trips a well-formed transitivity chain built
/// via [`TheoryProofBuilder`] through [`crate::checker::ProofChecker`]
/// with semantic verification enabled, and confirms the checker actually
/// accepts it.
#[test]
fn test_theory_proof_builder_output_passes_checker_with_valid_chain() {
    let mut builder = TheoryProofBuilder::new();
    let s1 = builder.axiom(TheoryRule::Custom("assert".into()), "(= x y)", None);
    let s2 = builder.axiom(TheoryRule::Custom("assert".into()), "(= y z)", None);
    builder.trans(s1, s2, "x", "z", None);

    let proof = builder.build();

    let mut checker = crate::checker::ProofChecker::with_config(crate::checker::CheckerConfig {
        verify_conclusions: true,
        ..Default::default()
    });
    let result = checker.check_theory_proof(&proof);
    assert!(
        matches!(result, crate::checker::CheckResult::Valid),
        "a genuine (x=y),(y=z) |- (x=z) chain must pass semantic verification: {result:?}"
    );
}

/// Companion: a *malformed* transitivity chain -- concluding `(= x w)`
/// from premises that only chain `x` through `z`, never mentioning `w`
/// at all -- must be *rejected* by the checker. `TheoryProofBuilder`
/// itself performs no semantic validation (that is deliberately the
/// checker's job, not the builder's -- see `Solver::Trans`'s doc comment
/// in `theory.rs`), so this is the test that actually proves the checker
/// does its job: a checker that accepts everything would also pass the
/// test above.
#[test]
fn test_theory_proof_builder_output_is_rejected_by_checker_with_invalid_chain() {
    let mut builder = TheoryProofBuilder::new();
    let s1 = builder.axiom(TheoryRule::Custom("assert".into()), "(= x y)", None);
    let s2 = builder.axiom(TheoryRule::Custom("assert".into()), "(= y z)", None);
    // Wrong on purpose: the premises chain x -> y -> z, but this claims
    // x = w, a term that appears nowhere above.
    builder.trans(s1, s2, "x", "w", None);

    let proof = builder.build();

    let mut checker = crate::checker::ProofChecker::with_config(crate::checker::CheckerConfig {
        verify_conclusions: true,
        ..Default::default()
    });
    let result = checker.check_theory_proof(&proof);
    assert!(
        matches!(result, crate::checker::CheckResult::Invalid { .. }),
        "a transitivity step concluding something the premises do not \
             actually chain to must be rejected: {result:?}"
    );
}
