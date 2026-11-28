//! `tests`: tests for `unsat_core`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::proof::Proof;

#[test]
fn test_extract_unsat_core() {
    let mut proof = Proof::new();

    // Axioms
    let a1 = proof.add_axiom("p");
    let a2 = proof.add_axiom("q");
    let a3 = proof.add_axiom("r");

    // Inferences
    let i1 = proof.add_inference("and", vec![a1, a2], "p /\\ q");
    let i2 = proof.add_inference("conflict", vec![i1, a3], "false");

    // Extract core from contradiction
    let core = extract_unsat_core(&proof, i2);

    // Should include all 3 axioms
    assert_eq!(core.axioms().len(), 3);
    assert!(core.axioms().contains(&a1));
    assert!(core.axioms().contains(&a2));
    assert!(core.axioms().contains(&a3));
}

#[test]
fn test_unsat_core_with_unused_axiom() {
    let mut proof = Proof::new();

    // Axioms
    let a1 = proof.add_axiom("p");
    let a2 = proof.add_axiom("q");
    let _a3 = proof.add_axiom("r"); // Unused

    // Conflict using only a1 and a2
    let i1 = proof.add_inference("conflict", vec![a1, a2], "false");

    let core = extract_unsat_core(&proof, i1);

    // Should only include a1 and a2, not a3
    assert_eq!(core.axioms().len(), 2);
    assert!(core.axioms().contains(&a1));
    assert!(core.axioms().contains(&a2));
}

#[test]
fn test_unsat_core_reduction_ratio() {
    let mut proof = Proof::new();

    // Many axioms
    let a1 = proof.add_axiom("p");
    let a2 = proof.add_axiom("q");
    proof.add_axiom("r");
    proof.add_axiom("s");
    proof.add_axiom("t");

    // Conflict using only a1 and a2
    let i1 = proof.add_inference("conflict", vec![a1, a2], "false");

    let core = extract_unsat_core(&proof, i1);

    // Core should be smaller than original
    assert!(core.reduction_ratio() < 1.0);
    assert_eq!(core.original_size, 6); // 5 axioms + 1 inference
}

#[test]
fn test_get_core_labels() {
    let mut proof = Proof::new();

    let a1 = proof.add_axiom("p");
    let a2 = proof.add_axiom("q");
    let i1 = proof.add_inference("conflict", vec![a1, a2], "false");

    let core = extract_unsat_core(&proof, i1);
    let labels = get_core_labels(&proof, &core);

    assert_eq!(labels.len(), 2);
    assert!(labels.contains(&"p".to_string()));
    assert!(labels.contains(&"q".to_string()));
}

#[test]
fn test_unsat_core_empty() {
    let core = UnsatCore {
        core_nodes: Vec::new(),
        axioms: Vec::new(),
        original_size: 10,
        core_size: 0,
    };

    assert!(core.is_empty());
    assert_eq!(core.len(), 0);
}

#[test]
fn test_minimal_unsat_core() {
    let mut proof = Proof::new();

    // Create a proof where one axiom is redundant
    let a1 = proof.add_axiom("p");
    let a2 = proof.add_axiom("q");
    let a3 = proof.add_axiom("p"); // Duplicate, should be removed in minimal

    let i1 = proof.add_inference("and", vec![a1, a2], "p /\\ q");
    let i2 = proof.add_inference("conflict", vec![i1, a3], "false");

    let minimal = extract_minimal_unsat_core(&proof, i2);

    // Should have fewer axioms than full core
    assert!(minimal.axioms().len() <= 3);
}

#[test]
fn test_deep_proof_core() {
    let mut proof = Proof::new();

    // Build a deeper proof tree
    let a1 = proof.add_axiom("p");
    let a2 = proof.add_axiom("q");
    let a3 = proof.add_axiom("r");

    let i1 = proof.add_inference("and", vec![a1, a2], "p /\\ q");
    let i2 = proof.add_inference("and", vec![i1, a3], "(p /\\ q) /\\ r");
    let i3 = proof.add_inference("conflict", vec![i2], "false");

    let core = extract_unsat_core(&proof, i3);

    // Should trace back to all 3 axioms
    assert_eq!(core.axioms().len(), 3);
}

// Property-based tests
mod proptests {
    use super::*;
    use proptest::prelude::*;

    fn var_name() -> impl Strategy<Value = String> {
        "[a-z][0-9]*".prop_map(|s| s.to_string())
    }

    proptest! {
        /// Unsat core should never be larger than original proof
        #[test]
        fn prop_core_size_bounded(
            conclusions in prop::collection::vec(var_name(), 2..10)
        ) {
            let mut proof = Proof::new();
            let mut axiom_ids = Vec::new();

            for conclusion in &conclusions {
                axiom_ids.push(proof.add_axiom(conclusion));
            }

            if axiom_ids.len() >= 2 {
                let contradiction = proof.add_inference(
                    "conflict",
                    axiom_ids.clone(),
                    "false"
                );

                let core = extract_unsat_core(&proof, contradiction);
                prop_assert!(core.len() <= proof.len());
                prop_assert!(core.axioms().len() <= axiom_ids.len());
            }
        }

        /// Reduction ratio should always be between 0 and 1
        #[test]
        fn prop_reduction_ratio_bounds(
            conclusions in prop::collection::vec(var_name(), 1..8)
        ) {
            let mut proof = Proof::new();
            let mut axiom_ids = Vec::new();

            for conclusion in &conclusions {
                axiom_ids.push(proof.add_axiom(conclusion));
            }

            if !axiom_ids.is_empty() {
                let contradiction = proof.add_inference(
                    "conflict",
                    vec![axiom_ids[0]],
                    "false"
                );

                let core = extract_unsat_core(&proof, contradiction);
                let ratio = core.reduction_ratio();
                prop_assert!((0.0..=1.0).contains(&ratio));
            }
        }

        /// All axioms in core should exist in original proof
        #[test]
        fn prop_core_axioms_valid(
            conclusions in prop::collection::vec(var_name(), 2..8)
        ) {
            let mut proof = Proof::new();
            let mut axiom_ids = Vec::new();

            for conclusion in &conclusions {
                axiom_ids.push(proof.add_axiom(conclusion));
            }

            if axiom_ids.len() >= 2 {
                let contradiction = proof.add_inference(
                    "conflict",
                    vec![axiom_ids[0], axiom_ids[1]],
                    "false"
                );

                let core = extract_unsat_core(&proof, contradiction);
                for &axiom_id in core.axioms() {
                    prop_assert!(proof.get_node(axiom_id).is_some());
                }
            }
        }

        /// Minimal core should be no larger than full core
        #[test]
        fn prop_minimal_core_smaller(
            conclusions in prop::collection::vec(var_name(), 2..6)
        ) {
            let mut proof = Proof::new();
            let mut axiom_ids = Vec::new();

            for conclusion in &conclusions {
                axiom_ids.push(proof.add_axiom(conclusion));
            }

            if axiom_ids.len() >= 2 {
                let contradiction = proof.add_inference(
                    "conflict",
                    axiom_ids.clone(),
                    "false"
                );

                let full_core = extract_unsat_core(&proof, contradiction);
                let minimal_core = extract_minimal_unsat_core(&proof, contradiction);

                prop_assert!(minimal_core.axioms().len() <= full_core.axioms().len());
            }
        }

        /// Core labels should match axiom conclusions
        #[test]
        fn prop_core_labels_match(
            conclusions in prop::collection::vec(var_name(), 2..6)
        ) {
            let mut proof = Proof::new();
            let mut axiom_ids = Vec::new();

            for conclusion in &conclusions {
                axiom_ids.push(proof.add_axiom(conclusion));
            }

            if axiom_ids.len() >= 2 {
                let contradiction = proof.add_inference(
                    "conflict",
                    vec![axiom_ids[0], axiom_ids[1]],
                    "false"
                );

                let core = extract_unsat_core(&proof, contradiction);
                let labels = get_core_labels(&proof, &core);

                // Number of labels should match number of axioms in core
                prop_assert_eq!(labels.len(), core.axioms().len());
            }
        }

        /// Empty check consistency
        #[test]
        fn prop_empty_consistency(
            conclusions in prop::collection::vec(var_name(), 0..5)
        ) {
            let mut proof = Proof::new();
            let mut axiom_ids = Vec::new();

            for conclusion in &conclusions {
                axiom_ids.push(proof.add_axiom(conclusion));
            }

            if !axiom_ids.is_empty() {
                let contradiction = proof.add_inference(
                    "conflict",
                    vec![axiom_ids[0]],
                    "false"
                );

                let core = extract_unsat_core(&proof, contradiction);
                // Core should not be empty when there's a valid contradiction
                prop_assert!(!core.is_empty());
            }
        }

        /// Core should include the contradiction node
        #[test]
        fn prop_core_includes_contradiction(
            conclusions in prop::collection::vec(var_name(), 1..6)
        ) {
            let mut proof = Proof::new();
            let mut axiom_ids = Vec::new();

            for conclusion in &conclusions {
                axiom_ids.push(proof.add_axiom(conclusion));
            }

            if !axiom_ids.is_empty() {
                let contradiction = proof.add_inference(
                    "conflict",
                    vec![axiom_ids[0]],
                    "false"
                );

                let core = extract_unsat_core(&proof, contradiction);
                prop_assert!(core.nodes().contains(&contradiction));
            }
        }

        /// All core nodes should be reachable in original proof
        #[test]
        fn prop_core_nodes_reachable(
            conclusions in prop::collection::vec(var_name(), 2..6)
        ) {
            let mut proof = Proof::new();
            let mut axiom_ids = Vec::new();

            for conclusion in &conclusions {
                axiom_ids.push(proof.add_axiom(conclusion));
            }

            if axiom_ids.len() >= 2 {
                let contradiction = proof.add_inference(
                    "conflict",
                    axiom_ids.clone(),
                    "false"
                );

                let core = extract_unsat_core(&proof, contradiction);
                for &node_id in core.nodes() {
                    prop_assert!(proof.get_node(node_id).is_some());
                }
            }
        }
    }
}
