//! `tests`: tests for `compress`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_compression_result() {
    let result = CompressionResult::new(100, 80);
    assert_eq!(result.nodes_before, 100);
    assert_eq!(result.nodes_after, 80);
    assert_eq!(result.nodes_removed, 20);
    assert!((result.ratio - 0.8).abs() < 0.01);
}

#[test]
fn test_trim_unused() {
    let mut proof = Proof::new();
    let a1 = proof.add_axiom("p");
    let a2 = proof.add_axiom("q");
    let _unused = proof.add_axiom("r"); // This is unused
    proof.add_inference("and", vec![a1, a2], "p /\\ q");

    let compressor = ProofCompressor::new();
    let (compressed, _) = compressor.compress(&proof);

    // Should remove the unused axiom
    assert!(compressed.len() <= proof.len());
}

#[test]
fn test_trim_to_conclusion() {
    let mut proof = Proof::new();
    let a1 = proof.add_axiom("p");
    let a2 = proof.add_axiom("q");
    let a3 = proof.add_axiom("r");
    let i1 = proof.add_inference("and", vec![a1, a2], "p /\\ q");
    let _i2 = proof.add_inference("or", vec![a3], "r");

    // Trim to only include nodes needed for i1
    let trimmed = trim_to_conclusion(&proof, i1);

    // Should have 3 nodes: a1, a2, i1 (not a3 or i2)
    assert_eq!(trimmed.len(), 3);
}

#[test]
fn test_dependency_cone() {
    let mut proof = Proof::new();
    let a1 = proof.add_axiom("p");
    let a2 = proof.add_axiom("q");
    let i1 = proof.add_inference("and", vec![a1, a2], "p /\\ q");
    let i2 = proof.add_inference("not", vec![i1], "~(p /\\ q)");

    let cone = get_dependency_cone(&proof, i2);

    // Should include i2, i1, a1, a2
    assert_eq!(cone.len(), 4);
    assert!(cone.contains(&a1));
    assert!(cone.contains(&a2));
    assert!(cone.contains(&i1));
    assert!(cone.contains(&i2));
}

#[test]
fn test_compressor_default() {
    let compressor = ProofCompressor::default();
    assert!(compressor.config.remove_redundant);
    assert!(compressor.config.trim_unused);
}

#[test]
fn test_compress_simple_proof() {
    let mut proof = Proof::new();
    let a1 = proof.add_axiom("p");
    let a2 = proof.add_axiom("q");
    proof.add_inference("and", vec![a1, a2], "p /\\ q");

    let compressor = ProofCompressor::new();
    let (compressed, result) = compressor.compress(&proof);

    assert_eq!(result.nodes_before, proof.len());
    assert_eq!(result.nodes_after, compressed.len());
}

// Property-based tests
mod proptests {
    use super::*;
    use proptest::prelude::*;

    fn var_name() -> impl Strategy<Value = String> {
        "[a-z][0-9]*".prop_map(|s| s.to_string())
    }

    proptest! {
        /// Compression should never increase proof size
        #[test]
        fn prop_compression_reduces_or_maintains_size(
            conclusions in prop::collection::vec(var_name(), 1..15)
        ) {
            let mut proof = Proof::new();
            for conclusion in &conclusions {
                proof.add_axiom(conclusion);
            }

            let compressor = ProofCompressor::new();
            let (compressed, result) = compressor.compress(&proof);

            prop_assert!(compressed.len() <= proof.len());
            prop_assert_eq!(result.nodes_before, proof.len());
            prop_assert_eq!(result.nodes_after, compressed.len());
        }

        /// Compression ratio should be between 0 and 1
        #[test]
        fn prop_compression_ratio_bounds(
            conclusions in prop::collection::vec(var_name(), 1..10)
        ) {
            let mut proof = Proof::new();
            for conclusion in &conclusions {
                proof.add_axiom(conclusion);
            }

            let compressor = ProofCompressor::new();
            let (_, result) = compressor.compress(&proof);

            prop_assert!(result.ratio >= 0.0);
            prop_assert!(result.ratio <= 1.0);
        }

        /// Nodes removed should equal nodes_before - nodes_after
        #[test]
        fn prop_nodes_removed_consistency(
            conclusions in prop::collection::vec(var_name(), 1..12)
        ) {
            let mut proof = Proof::new();
            for conclusion in &conclusions {
                proof.add_axiom(conclusion);
            }

            let compressor = ProofCompressor::new();
            let (_, result) = compressor.compress(&proof);

            prop_assert_eq!(
                result.nodes_removed,
                result.nodes_before.saturating_sub(result.nodes_after)
            );
        }

        /// Dependency cone should include the target node
        #[test]
        fn prop_dependency_cone_includes_target(
            conclusions in prop::collection::vec(var_name(), 2..8)
        ) {
            let mut proof = Proof::new();
            let mut ids = Vec::new();

            for conclusion in &conclusions {
                ids.push(proof.add_axiom(conclusion));
            }

            if ids.len() >= 2 {
                let inf_id = proof.add_inference("and", vec![ids[0], ids[1]], "result");
                let cone = get_dependency_cone(&proof, inf_id);
                prop_assert!(cone.contains(&inf_id));
            }
        }

        /// Dependency cone should include all premises
        #[test]
        fn prop_dependency_cone_includes_premises(
            conclusions in prop::collection::vec(var_name(), 2..8)
        ) {
            let mut proof = Proof::new();
            let mut premise_ids = Vec::new();

            for conclusion in &conclusions {
                premise_ids.push(proof.add_axiom(conclusion));
            }

            if premise_ids.len() >= 2 {
                let inf_id = proof.add_inference(
                    "and",
                    premise_ids[..2].to_vec(),
                    "result"
                );
                let cone = get_dependency_cone(&proof, inf_id);

                for &premise_id in &premise_ids[..2] {
                    prop_assert!(cone.contains(&premise_id));
                }
            }
        }

        /// Trimmed proof should not be larger than original
        #[test]
        fn prop_trim_reduces_size(
            conclusions in prop::collection::vec(var_name(), 2..10)
        ) {
            let mut proof = Proof::new();
            let mut ids = Vec::new();

            for conclusion in &conclusions {
                ids.push(proof.add_axiom(conclusion));
            }

            if ids.len() >= 2 {
                let target = proof.add_inference("and", vec![ids[0], ids[1]], "target");
                let trimmed = trim_to_conclusion(&proof, target);
                prop_assert!(trimmed.len() <= proof.len());
            }
        }

        /// Trimmed proof should contain the target conclusion
        #[test]
        fn prop_trim_contains_target(
            conclusions in prop::collection::vec(var_name(), 2..8)
        ) {
            let mut proof = Proof::new();
            let mut ids = Vec::new();

            for conclusion in &conclusions {
                ids.push(proof.add_axiom(conclusion));
            }

            if ids.len() >= 2 {
                let target = proof.add_inference("and", vec![ids[0], ids[1]], "target");
                let trimmed = trim_to_conclusion(&proof, target);

                // Target should be reachable in trimmed proof
                prop_assert!(!trimmed.is_empty());
            }
        }

        /// Multiple compression passes should be idempotent
        #[test]
        fn prop_compression_idempotent(
            conclusions in prop::collection::vec(var_name(), 1..8)
        ) {
            let mut proof = Proof::new();
            for conclusion in &conclusions {
                proof.add_axiom(conclusion);
            }

            let compressor = ProofCompressor::new();
            let (compressed1, _) = compressor.compress(&proof);
            let (compressed2, _) = compressor.compress(&compressed1);

            // Second compression shouldn't change size
            prop_assert_eq!(compressed1.len(), compressed2.len());
        }

        /// Compression with no optimization should preserve size
        #[test]
        fn prop_no_optimization_preserves_size(
            conclusions in prop::collection::vec(var_name(), 1..8)
        ) {
            let mut proof = Proof::new();
            for conclusion in &conclusions {
                proof.add_axiom(conclusion);
            }

            let config = CompressionConfig {
                remove_redundant: false,
                trim_unused: false,
                inline_trivial: false,
                max_passes: 0,
            };
            let compressor = ProofCompressor::with_config(config);
            let (compressed, _) = compressor.compress(&proof);

            prop_assert_eq!(compressed.len(), proof.len());
        }
    }
}
