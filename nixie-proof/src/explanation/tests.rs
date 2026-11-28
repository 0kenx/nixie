//! `tests`: tests for `explanation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_explain_axiom() {
    let explainer = ProofExplainer::new();
    let mut proof = Proof::new();
    let id = proof.add_axiom("p");
    let node = proof.get_node(id).expect("test operation should succeed");

    let explained = explainer.explain_node(&proof, node);
    assert!(explained.explanation.contains("Assumed"));
}

#[test]
fn test_explain_inference() {
    let explainer = ProofExplainer::new();
    let mut proof = Proof::new();
    let a1 = proof.add_axiom("p");
    let a2 = proof.add_axiom("q");
    let i1 = proof.add_inference("and", vec![a1, a2], "p /\\ q");
    let node = proof.get_node(i1).expect("test operation should succeed");

    let explained = explainer.explain_node(&proof, node);
    assert!(explained.explanation.contains("conjunction"));
}

#[test]
fn test_verbosity_levels() {
    let mut proof = Proof::new();
    let a1 = proof.add_axiom("p");
    let a2 = proof.add_axiom("q");
    let i1 = proof.add_inference("and", vec![a1, a2], "p /\\ q");
    let node = proof.get_node(i1).expect("test operation should succeed");

    let minimal = ProofExplainer::with_verbosity(Verbosity::Minimal);
    let concise = ProofExplainer::with_verbosity(Verbosity::Concise);
    let detailed = ProofExplainer::with_verbosity(Verbosity::Detailed);
    let verbose = ProofExplainer::with_verbosity(Verbosity::Verbose);

    let exp_min = minimal.explain_node(&proof, node);
    let exp_con = concise.explain_node(&proof, node);
    let exp_det = detailed.explain_node(&proof, node);
    let exp_ver = verbose.explain_node(&proof, node);

    // Verbosity should increase explanation length
    assert!(exp_min.explanation.len() < exp_con.explanation.len());
    assert!(exp_det.explanation.len() > exp_con.explanation.len());
    assert!(exp_ver.explanation.len() > exp_det.explanation.len());
}

#[test]
fn test_explain_proof() {
    let explainer = ProofExplainer::new();
    let mut proof = Proof::new();
    proof.add_axiom("p");
    proof.add_axiom("q");

    let explanations = explainer.explain_proof(&proof);
    assert_eq!(explanations.len(), 2);
}

#[test]
fn test_summarize_proof() {
    let explainer = ProofExplainer::new();
    let mut proof = Proof::new();
    proof.add_axiom("p");
    proof.add_axiom("q");

    let summary = explainer.summarize_proof(&proof);
    assert!(summary.contains("Proof Summary"));
    assert!(summary.contains("2 steps"));
}

#[test]
fn test_critical_path() {
    let explainer = ProofExplainer::new();
    let mut proof = Proof::new();
    let a1 = proof.add_axiom("p");
    let a2 = proof.add_axiom("q");
    let i1 = proof.add_inference("and", vec![a1, a2], "p /\\ q");
    let i2 = proof.add_inference("not", vec![i1], "!(p /\\ q)");

    let path = explainer.critical_path(&proof);
    assert!(path.len() >= 2);
    assert_eq!(*path.last().expect("collection should not be empty"), i2);
}

#[test]
fn test_analyze_complexity() {
    let explainer = ProofExplainer::new();
    let mut proof = Proof::new();
    let a1 = proof.add_axiom("p");
    let a2 = proof.add_axiom("q");
    proof.add_inference("and", vec![a1, a2], "p /\\ q");

    let complexity = explainer.analyze_complexity(&proof);
    assert_eq!(complexity.total_steps, 3);
    assert_eq!(complexity.axiom_count, 2);
    assert_eq!(complexity.inference_count, 1);
    assert_eq!(complexity.max_depth, 1);
}

#[test]
fn test_empty_proof_complexity() {
    let explainer = ProofExplainer::new();
    let proof = Proof::new();

    let complexity = explainer.analyze_complexity(&proof);
    assert_eq!(complexity.total_steps, 0);
    assert_eq!(complexity.max_depth, 0);
}

#[test]
fn test_rule_descriptions() {
    let explainer = ProofExplainer::new();

    assert_eq!(explainer.describe_rule("and"), "conjunction introduction");
    assert_eq!(explainer.describe_rule("resolution"), "resolution");
    assert_eq!(explainer.describe_rule("farkas"), "Farkas lemma");
    assert_eq!(explainer.describe_rule("unknown"), "unknown");
}

#[test]
fn test_complexity_display() {
    let complexity = ProofComplexity {
        total_steps: 10,
        max_depth: 5,
        axiom_count: 3,
        inference_count: 7,
        avg_premises: 2.5,
        branching_factor: 2.0,
    };

    let display = complexity.to_string();
    assert!(display.contains("Total steps: 10"));
    assert!(display.contains("Maximum depth: 5"));
}
