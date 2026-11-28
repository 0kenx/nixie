//! `tests`: tests for `simplify`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::proof::ProofNodeId;

#[test]
fn test_simplification_config_default() {
    let config = SimplificationConfig::default();
    assert!(config.apply_demorgan);
    assert!(config.simplify_double_negation);
    assert_eq!(config.max_passes, 5);
}

#[test]
fn test_simplification_config_builder() {
    let config = SimplificationConfig::new()
        .without_demorgan()
        .with_max_passes(3);
    assert!(!config.apply_demorgan);
    assert_eq!(config.max_passes, 3);
}

#[test]
fn test_simplification_stats_total() {
    let stats = SimplificationStats {
        double_negations: 2,
        demorgan_applications: 3,
        identities_removed: 1,
        ..Default::default()
    };
    assert_eq!(stats.total_simplifications(), 6);
}

#[test]
fn test_simplification_stats_reduction_ratio() {
    let stats = SimplificationStats {
        nodes_before: 100,
        nodes_after: 80,
        ..Default::default()
    };
    assert!((stats.reduction_ratio() - 0.2).abs() < 1e-6);
}

#[test]
fn test_simplify_double_negation_sexp() {
    let simplifier = ProofSimplifier::new();
    let conclusion = "(not (not p))";
    let result = simplifier.simplify_conclusion_double_neg(conclusion);
    assert_eq!(result, Some("p".to_string()));
}

#[test]
fn test_simplify_double_negation_unicode() {
    let simplifier = ProofSimplifier::new();
    let conclusion = "¬¬p";
    let result = simplifier.simplify_conclusion_double_neg(conclusion);
    assert_eq!(result, Some("p".to_string()));
}

#[test]
fn test_apply_demorgan_not_and() {
    let simplifier = ProofSimplifier::new();
    let conclusion = "(not (and p q))";
    let result = simplifier.apply_demorgan_to_conclusion(conclusion);
    assert_eq!(result, Some("(or (not p) (not q))".to_string()));
}

#[test]
fn test_apply_demorgan_not_or() {
    let simplifier = ProofSimplifier::new();
    let conclusion = "(not (or p q))";
    let result = simplifier.apply_demorgan_to_conclusion(conclusion);
    assert_eq!(result, Some("(and (not p) (not q))".to_string()));
}

#[test]
fn test_remove_identity_and_true() {
    let simplifier = ProofSimplifier::new();
    let conclusion = "(and p true)";
    let result = simplifier.remove_identities_from_conclusion(conclusion);
    assert_eq!(result, Some("p".to_string()));
}

#[test]
fn test_remove_identity_or_false() {
    let simplifier = ProofSimplifier::new();
    let conclusion = "(or p false)";
    let result = simplifier.remove_identities_from_conclusion(conclusion);
    assert_eq!(result, Some("p".to_string()));
}

#[test]
fn test_is_tautology_or_not() {
    let simplifier = ProofSimplifier::new();
    assert!(simplifier.is_tautology("(or p (not p))"));
    assert!(simplifier.is_tautology("(or (not p) p)"));
    assert!(!simplifier.is_tautology("(or p q)"));
}

#[test]
fn test_extract_binary_args_simple() {
    let simplifier = ProofSimplifier::new();
    let result = simplifier.extract_binary_args("p q)");
    assert_eq!(result, Some(("p".to_string(), "q".to_string())));
}

#[test]
fn test_extract_binary_args_nested() {
    let simplifier = ProofSimplifier::new();
    let result = simplifier.extract_binary_args("(and a b) q)");
    assert_eq!(result, Some(("(and a b)".to_string(), "q".to_string())));
}

#[test]
fn test_simplify_proof_empty() {
    let mut proof = Proof::new();
    let stats = simplify_proof(&mut proof);
    assert_eq!(stats.total_simplifications(), 0);
    assert_eq!(stats.nodes_before, 0);
    assert_eq!(stats.nodes_after, 0);
}

#[test]
fn test_simplify_proof_double_negation() {
    let mut proof = Proof::new();
    proof.add_axiom("(not (not p))".to_string());

    let stats = simplify_proof(&mut proof);
    assert!(stats.double_negations > 0);

    // Check that conclusion was simplified
    let node = proof
        .get_node(ProofNodeId(0))
        .expect("test operation should succeed");
    assert_eq!(node.conclusion(), "p");
}

#[test]
fn test_simplify_proof_identity() {
    let mut proof = Proof::new();
    proof.add_axiom("(and p true)".to_string());

    let stats = simplify_proof(&mut proof);
    assert!(stats.identities_removed > 0);

    let node = proof
        .get_node(ProofNodeId(0))
        .expect("test operation should succeed");
    assert_eq!(node.conclusion(), "p");
}

#[test]
fn test_simplify_proof_tautology() {
    let mut proof = Proof::new();
    proof.add_axiom("(or p (not p))".to_string());

    let stats = simplify_proof(&mut proof);
    assert!(stats.tautologies_simplified > 0);

    let node = proof
        .get_node(ProofNodeId(0))
        .expect("test operation should succeed");
    assert_eq!(node.conclusion(), "true");
}

#[test]
fn test_simplify_proof_multiple_passes() {
    let mut proof = Proof::new();
    // Double negation of identity: (not (not (and p true)))
    // Should simplify in multiple passes: → (and p true) → p
    proof.add_axiom("(not (not (and p true)))".to_string());

    let config = SimplificationConfig::new().with_max_passes(3);
    let simplifier = ProofSimplifier::with_config(config);
    let stats = simplifier.simplify(&mut proof);

    assert!(stats.passes >= 2);
    // Note: Current implementation may not fully simplify this in all cases
    // This test validates that multiple passes occur
}

#[test]
fn test_simplifier_with_custom_config() {
    let config = SimplificationConfig::new().without_demorgan();
    let simplifier = ProofSimplifier::with_config(config);

    let mut proof = Proof::new();
    proof.add_axiom("(not (and p q))".to_string());

    let stats = simplifier.simplify(&mut proof);
    // De Morgan should not be applied
    assert_eq!(stats.demorgan_applications, 0);
}

// ======== todo-1147: combine_inference_chains regression tests ========

#[test]
fn test_combine_inference_chains_basic() {
    let simplifier = ProofSimplifier::new();
    let mut proof = Proof::new();
    let ax = proof.add_axiom("p");
    let a = proof.add_inference("rule_a", vec![ax], "q");
    proof.add_inference("rule_b", vec![a], "r");

    assert_eq!(proof.node_count(), 3);

    let combined = simplifier.combine_inference_chains(&mut proof);
    assert_eq!(combined, 1);
    assert_eq!(proof.node_count(), 2);

    let combined_node = proof
        .nodes()
        .iter()
        .find(|n| n.conclusion() == "r")
        .expect("combined node with conclusion r should exist");

    match &combined_node.step {
        ProofStep::Inference {
            rule,
            premises,
            conclusion,
            ..
        } => {
            assert_eq!(rule, "combine(rule_a;rule_b)");
            assert_eq!(conclusion, "r");
            assert_eq!(premises.len(), 1);
            let premise_node = proof
                .get_node(premises[0])
                .expect("premise node should exist");
            assert_eq!(premise_node.conclusion(), "p");
        }
        ProofStep::Axiom { .. } => panic!("expected combined node to be an Inference"),
    }

    // Provenance of the folded intermediate step must be preserved.
    let metadata = proof
        .get_metadata(combined_node.id)
        .expect("combined node should carry metadata");
    assert_eq!(
        metadata.get_attribute("combined_intermediate_conclusion"),
        Some("q")
    );
    assert_eq!(
        metadata.get_attribute("combined_intermediate_rule"),
        Some("rule_a")
    );
}

#[test]
fn test_combine_inference_chains_skips_shared_premise() {
    // A node used by two different consumers must never be folded
    // away: doing so would silently discard whichever consumer isn't
    // chosen, or duplicate the derivation.
    let simplifier = ProofSimplifier::new();
    let mut proof = Proof::new();
    let ax = proof.add_axiom("p");
    let a = proof.add_inference("rule_a", vec![ax], "q");
    proof.add_inference("rule_b1", vec![a], "r1");
    proof.add_inference("rule_b2", vec![a], "r2");

    let before = proof.node_count();
    let combined = simplifier.combine_inference_chains(&mut proof);
    assert_eq!(combined, 0);
    assert_eq!(proof.node_count(), before);
}

#[test]
fn test_combine_inference_chains_no_candidates() {
    let simplifier = ProofSimplifier::new();
    let mut proof = Proof::new();
    let ax1 = proof.add_axiom("p");
    let ax2 = proof.add_axiom("q");
    // Two premises: never eligible to absorb a folded predecessor.
    proof.add_inference("and_intro", vec![ax1, ax2], "p and q");

    let before = proof.node_count();
    let combined = simplifier.combine_inference_chains(&mut proof);
    assert_eq!(combined, 0);
    assert_eq!(proof.node_count(), before);
}

#[test]
fn test_combine_inference_chains_multi_hop_needs_multiple_passes() {
    // PF-related soundness check: a three-hop chain must never lose
    // its root premise across the rebuild, even though only one
    // adjacent pair can safely combine per pass.
    let simplifier = ProofSimplifier::new();
    let mut proof = Proof::new();
    let ax = proof.add_axiom("p0");
    let n1 = proof.add_inference("r1", vec![ax], "p1");
    let n2 = proof.add_inference("r2", vec![n1], "p2");
    proof.add_inference("r3", vec![n2], "p3");

    assert_eq!(proof.node_count(), 4);

    let first = simplifier.combine_inference_chains(&mut proof);
    assert_eq!(first, 1);
    assert_eq!(proof.node_count(), 3);

    let second = simplifier.combine_inference_chains(&mut proof);
    assert_eq!(second, 1);
    assert_eq!(proof.node_count(), 2);

    let final_node = proof
        .nodes()
        .iter()
        .find(|n| n.conclusion() == "p3")
        .expect("final combined node should exist");
    if let ProofStep::Inference { premises, .. } = &final_node.step {
        assert_eq!(premises.len(), 1);
        let root_premise = proof
            .get_node(premises[0])
            .expect("root premise should still exist");
        assert_eq!(root_premise.conclusion(), "p0");
    } else {
        panic!("expected the final surviving node to be an Inference");
    }
}

#[test]
fn test_simplify_proof_combines_inference_chain() {
    // End-to-end: `combine_inferences` (on by default) must no longer
    // be an inert no-op when driven through the public `simplify_proof`.
    let mut proof = Proof::new();
    let ax = proof.add_axiom("base");
    let mid = proof.add_inference("step1", vec![ax], "mid");
    proof.add_inference("step2", vec![mid], "final");

    let stats = simplify_proof(&mut proof);
    assert!(stats.inferences_combined > 0);
    assert_eq!(proof.node_count(), 2);

    let final_node = proof
        .nodes()
        .iter()
        .find(|n| n.conclusion() == "final")
        .expect("final combined node should exist");
    assert!(
        matches!(&final_node.step, ProofStep::Inference { rule, .. } if rule.starts_with("combine("))
    );
}
