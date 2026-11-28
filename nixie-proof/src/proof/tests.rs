//! `tests`: tests for `proof`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_proof_creation() {
    let proof = Proof::new();
    assert!(proof.is_empty());
    assert_eq!(proof.len(), 0);
}

#[test]
fn test_add_axiom() {
    let mut proof = Proof::new();
    let id = proof.add_axiom("p");

    assert_eq!(proof.len(), 1);
    let node = proof.get_node(id).expect("test operation should succeed");
    assert_eq!(node.id, ProofNodeId(0));
    assert_eq!(node.depth, 0);
}

#[test]
fn test_add_inference() {
    let mut proof = Proof::new();
    let a1 = proof.add_axiom("p");
    let a2 = proof.add_axiom("q");
    let i1 = proof.add_inference("and", vec![a1, a2], "p /\\ q");

    assert_eq!(proof.len(), 3);
    let node = proof.get_node(i1).expect("test operation should succeed");
    assert_eq!(node.depth, 1);
}

#[test]
fn test_proof_deduplication() {
    let mut proof = Proof::new();
    let id1 = proof.add_axiom("p");
    let id2 = proof.add_axiom("p"); // Same conclusion

    assert_eq!(id1, id2);
    assert_eq!(proof.len(), 1); // Only one node created
}

#[test]
fn test_proof_depth() {
    let mut proof = Proof::new();
    let a1 = proof.add_axiom("p");
    let a2 = proof.add_axiom("q");
    let i1 = proof.add_inference("and", vec![a1, a2], "p /\\ q");
    let i2 = proof.add_inference("not", vec![i1], "~(p /\\ q)");

    let node = proof.get_node(i2).expect("test operation should succeed");
    assert_eq!(node.depth, 2);
}

#[test]
fn test_proof_stats() {
    let mut proof = Proof::new();
    proof.add_axiom("p");
    proof.add_axiom("q");
    let a1 = proof.add_axiom("r");
    let a2 = proof.add_axiom("s");
    proof.add_inference("and", vec![a1, a2], "r /\\ s");

    let stats = proof.stats();
    assert_eq!(stats.total_nodes, 5);
    assert_eq!(stats.axiom_count, 4);
    assert_eq!(stats.inference_count, 1);
    assert_eq!(stats.max_depth, 1);
}

#[test]
fn test_proof_clear() {
    let mut proof = Proof::new();
    proof.add_axiom("p");
    proof.add_axiom("q");

    assert_eq!(proof.len(), 2);
    proof.clear();
    assert!(proof.is_empty());
}

#[test]
fn test_proof_display() {
    let mut proof = Proof::new();
    let a1 = proof.add_axiom("p");
    proof.add_inference("not", vec![a1], "~p");

    let output = proof.to_string_repr();
    assert!(output.contains("axiom"));
    assert!(output.contains("not"));
}

#[test]
fn test_dependent_tracking() {
    let mut proof = Proof::new();
    let a1 = proof.add_axiom("p");
    let a2 = proof.add_axiom("q");
    let i1 = proof.add_inference("and", vec![a1, a2], "p /\\ q");

    let node_a1 = proof.get_node(a1).expect("test operation should succeed");
    assert!(node_a1.dependents.contains(&i1));

    let node_a2 = proof.get_node(a2).expect("test operation should succeed");
    assert!(node_a2.dependents.contains(&i1));
}

// Metadata tests
#[test]
fn test_metadata_set_get() {
    use crate::metadata::{Difficulty, Priority};

    let mut proof = Proof::new();
    let id = proof.add_axiom("p");

    let meta = ProofMetadata::new()
        .with_priority(Priority::High)
        .with_difficulty(Difficulty::Easy);

    proof.set_metadata(id, meta);

    let retrieved = proof
        .get_metadata(id)
        .expect("test operation should succeed");
    assert_eq!(retrieved.priority(), Priority::High);
    assert_eq!(retrieved.difficulty(), Difficulty::Easy);
}

#[test]
fn test_metadata_tags() {
    let mut proof = Proof::new();
    let id1 = proof.add_axiom("p");
    let id2 = proof.add_axiom("q");

    proof.set_metadata(id1, ProofMetadata::new().with_tag("important"));
    proof.set_metadata(id2, ProofMetadata::new().with_tag("trivial"));

    let important_nodes = proof.nodes_with_tag("important");
    assert_eq!(important_nodes.len(), 1);
    assert_eq!(important_nodes[0], id1);
}

#[test]
fn test_metadata_priority_filter() {
    use crate::metadata::Priority;

    let mut proof = Proof::new();
    let id1 = proof.add_axiom("p");
    let id2 = proof.add_axiom("q");
    let id3 = proof.add_axiom("r");

    proof.set_metadata(id1, ProofMetadata::new().with_priority(Priority::High));
    proof.set_metadata(id2, ProofMetadata::new().with_priority(Priority::High));
    proof.set_metadata(id3, ProofMetadata::new().with_priority(Priority::Low));

    let high_priority = proof.nodes_with_priority(Priority::High);
    assert_eq!(high_priority.len(), 2);
}

#[test]
fn test_metadata_strategy_filter() {
    use crate::metadata::Strategy;

    let mut proof = Proof::new();
    let id1 = proof.add_axiom("p");
    let id2 = proof.add_axiom("q");

    proof.set_metadata(
        id1,
        ProofMetadata::new().with_strategy(Strategy::Resolution),
    );
    proof.set_metadata(id2, ProofMetadata::new().with_strategy(Strategy::Theory));

    let resolution_nodes = proof.nodes_with_strategy(Strategy::Resolution);
    assert_eq!(resolution_nodes.len(), 1);
    assert_eq!(resolution_nodes[0], id1);
}

#[test]
fn test_metadata_remove() {
    let mut proof = Proof::new();
    let id = proof.add_axiom("p");

    proof.set_metadata(id, ProofMetadata::new().with_tag("temp"));
    assert!(proof.has_metadata(id));

    proof.remove_metadata(id);
    assert!(!proof.has_metadata(id));
}

#[test]
fn test_metadata_get_or_create() {
    use crate::metadata::Priority;

    let mut proof = Proof::new();
    let id = proof.add_axiom("p");

    let meta = proof.get_or_create_metadata(id);
    meta.set_priority(Priority::VeryHigh);

    let retrieved = proof
        .get_metadata(id)
        .expect("test operation should succeed");
    assert_eq!(retrieved.priority(), Priority::VeryHigh);
}

#[test]
fn test_metadata_clear() {
    let mut proof = Proof::new();
    let id = proof.add_axiom("p");
    proof.set_metadata(id, ProofMetadata::new().with_tag("test"));

    proof.clear();
    assert!(!proof.has_metadata(id));
}

// Property-based tests
mod proptests {
    use super::*;
    use proptest::prelude::*;

    // Strategy for generating variable names
    fn var_name() -> impl Strategy<Value = String> {
        "[a-z][0-9]*".prop_map(|s| s.to_string())
    }

    // Strategy for generating rule names
    fn rule_name() -> impl Strategy<Value = String> {
        prop_oneof![
            Just("and".to_string()),
            Just("or".to_string()),
            Just("not".to_string()),
            Just("imp".to_string()),
            Just("resolution".to_string()),
        ]
    }

    proptest! {
        /// Adding axioms should never fail and always increase size
        #[test]
        fn prop_axiom_increases_size(conclusion in var_name()) {
            let mut proof = Proof::new();
            let initial_len = proof.len();
            proof.add_axiom(&conclusion);
            prop_assert!(proof.len() > initial_len || proof.len() == 1);
        }

        /// Axiom depth is always 0
        #[test]
        fn prop_axiom_depth_zero(conclusion in var_name()) {
            let mut proof = Proof::new();
            let id = proof.add_axiom(&conclusion);
            let node = proof.get_node(id).expect("test operation should succeed");
            prop_assert_eq!(node.depth, 0);
        }

        /// Deduplication: Adding same axiom twice gives same ID
        #[test]
        fn prop_axiom_deduplication(conclusion in var_name()) {
            let mut proof = Proof::new();
            let id1 = proof.add_axiom(&conclusion);
            let id2 = proof.add_axiom(&conclusion);
            prop_assert_eq!(id1, id2);
            prop_assert_eq!(proof.len(), 1);
        }

        /// Inference depth is always greater than max premise depth
        #[test]
        fn prop_inference_depth(
            rule in rule_name(),
            conclusions in prop::collection::vec(var_name(), 1..5)
        ) {
            let mut proof = Proof::new();
            let mut axiom_ids = Vec::new();

            for conclusion in &conclusions {
                let id = proof.add_axiom(conclusion);
                axiom_ids.push(id);
            }

            if !axiom_ids.is_empty() {
                let inf_id = proof.add_inference(
                    &rule,
                    axiom_ids.clone(),
                    format!("({} {})", rule, conclusions.join(" "))
                );
                let inf_node = proof.get_node(inf_id).expect("test operation should succeed");

                for &premise_id in &axiom_ids {
                    let premise_node = proof.get_node(premise_id).expect("test operation should succeed");
                    prop_assert!(inf_node.depth > premise_node.depth);
                }
            }
        }

        /// Stats should be consistent with actual proof structure
        #[test]
        fn prop_stats_consistency(
            axiom_count in 1..10_usize,
            inference_count in 0..5_usize
        ) {
            let mut proof = Proof::new();
            let mut axiom_ids = Vec::new();

            // Add axioms
            for i in 0..axiom_count {
                let id = proof.add_axiom(format!("p{}", i));
                axiom_ids.push(id);
            }

            // Add inferences
            for i in 0..inference_count {
                if axiom_ids.len() >= 2 {
                    let premises = vec![axiom_ids[0], axiom_ids[1]];
                    let id = proof.add_inference(
                        "and",
                        premises,
                        format!("q{}", i)
                    );
                    axiom_ids.push(id);
                }
            }

            let stats = proof.stats();
            prop_assert_eq!(stats.axiom_count, axiom_count);
            prop_assert!(stats.inference_count <= inference_count);
            prop_assert_eq!(stats.total_nodes, stats.axiom_count + stats.inference_count);
        }

        /// Node count equals axioms plus inferences
        #[test]
        fn prop_node_count_invariant(
            axioms in prop::collection::vec(var_name(), 0..10)
        ) {
            let mut proof = Proof::new();
            for axiom in &axioms {
                proof.add_axiom(axiom);
            }

            let stats = proof.stats();
            prop_assert_eq!(proof.len(), stats.total_nodes);
            prop_assert_eq!(stats.total_nodes, stats.axiom_count + stats.inference_count);
        }

        /// All nodes should be reachable
        #[test]
        fn prop_all_nodes_reachable(
            conclusions in prop::collection::vec(var_name(), 1..8)
        ) {
            let mut proof = Proof::new();
            for conclusion in &conclusions {
                proof.add_axiom(conclusion);
            }

            for i in 0..proof.len() {
                let id = ProofNodeId(i as u32);
                prop_assert!(proof.get_node(id).is_some());
            }
        }

        /// Clearing proof resets everything
        #[test]
        fn prop_clear_resets(
            conclusions in prop::collection::vec(var_name(), 1..10)
        ) {
            let mut proof = Proof::new();
            for conclusion in &conclusions {
                proof.add_axiom(conclusion);
            }

            proof.clear();
            prop_assert!(proof.is_empty());
            prop_assert_eq!(proof.len(), 0);
            prop_assert_eq!(proof.next_id, 0);
        }

        /// Max depth is at least as large as any individual node depth
        #[test]
        fn prop_max_depth_bound(
            conclusions in prop::collection::vec(var_name(), 1..8)
        ) {
            let mut proof = Proof::new();
            let mut ids = Vec::new();

            for conclusion in &conclusions {
                ids.push(proof.add_axiom(conclusion));
            }

            // Add some inferences
            if ids.len() >= 2 {
                let id = proof.add_inference("and", vec![ids[0], ids[1]], "result");
                ids.push(id);
            }

            let stats = proof.stats();
            for id in &ids {
                if let Some(node) = proof.get_node(*id) {
                    prop_assert!(stats.max_depth >= node.depth);
                }
            }
        }

        /// Premise IDs must exist in the proof
        #[test]
        fn prop_premise_validity(
            rule in rule_name(),
            conclusions in prop::collection::vec(var_name(), 2..6)
        ) {
            let mut proof = Proof::new();
            let mut premise_ids = Vec::new();

            for conclusion in &conclusions {
                premise_ids.push(proof.add_axiom(conclusion));
            }

            if premise_ids.len() >= 2 {
                let inf_id = proof.add_inference(
                    &rule,
                    premise_ids.clone(),
                    "result"
                );

                if let Some(premises) = proof.premises(inf_id) {
                    for &premise_id in premises {
                        prop_assert!(proof.get_node(premise_id).is_some());
                    }
                }
            }
        }
    }
}
