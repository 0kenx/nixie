//! `tests`: tests for `theory_explainer`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_sat::Var;

fn lit(var: u32, positive: bool) -> Lit {
    let v = Var::new(var);
    if positive { Lit::pos(v) } else { Lit::neg(v) }
}

#[test]
fn test_explainer_creation() {
    let explainer = TheoryExplainer::new();
    assert_eq!(explainer.stats().explanations_generated, 0);
}

#[test]
fn test_equality_explanation() {
    let mut explainer = TheoryExplainer::new();
    let lits = vec![lit(0, true), lit(1, false), lit(2, true)];

    let explanation = explainer.explain_equality_conflict(lits.clone(), None);

    assert_eq!(explanation.explanation_type, ExplanationType::Equality);
    assert!(!explanation.literals.is_empty());
    assert_eq!(explainer.stats().explanations_generated, 1);
}

#[test]
fn test_bounds_explanation() {
    let mut explainer = TheoryExplainer::new();
    let lits = vec![lit(0, true), lit(1, true)];

    let explanation = explainer.explain_bounds_conflict(lits, Some("x > 10 and x < 5".to_string()));

    assert_eq!(explanation.explanation_type, ExplanationType::Bounds);
    assert_eq!(explainer.stats().explanations_generated, 1);
}

#[test]
fn test_arithmetic_explanation() {
    let mut explainer = TheoryExplainer::new();
    let lits = vec![lit(0, false), lit(1, false), lit(2, false)];

    let explanation = explainer.explain_arithmetic_conflict(lits, None, None);

    assert_eq!(explanation.explanation_type, ExplanationType::Arithmetic);
    assert_eq!(explainer.stats().explanations_generated, 1);
}

#[test]
fn test_minimization() {
    let config = ExplainerConfig {
        minimize: true,
        ..Default::default()
    };
    let mut explainer = TheoryExplainer::with_config(config);

    let lits = vec![lit(0, true), lit(1, false), lit(2, true), lit(3, false)];

    let explanation = explainer.explain_equality_conflict(lits, None);

    // Should attempt minimization
    assert!(explanation.literals.len() <= 4);
}

#[test]
fn test_proof_generation() {
    let config = ExplainerConfig {
        generate_proofs: true,
        ..Default::default()
    };
    let mut explainer = TheoryExplainer::with_config(config);

    let lits = vec![lit(0, true), lit(1, false)];

    let explanation = explainer.explain_equality_conflict(lits, None);

    assert!(explanation.proof_trace.is_some());
    let trace = explanation
        .proof_trace
        .expect("test operation should succeed");
    assert!(!trace.is_empty());
}

#[test]
fn test_max_size_enforcement() {
    let config = ExplainerConfig {
        max_size: 2,
        ..Default::default()
    };
    let mut explainer = TheoryExplainer::with_config(config);

    let lits = vec![lit(0, true), lit(1, false), lit(2, true), lit(3, false)];

    let explanation = explainer.explain_bounds_conflict(lits, None);

    assert!(explanation.literals.len() <= 2);
}
