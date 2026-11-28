//! `tests`: tests for `diff`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_diff_identical_proofs() {
    let mut proof1 = Proof::new();
    proof1.add_axiom("p");
    proof1.add_axiom("q");

    let mut proof2 = Proof::new();
    proof2.add_axiom("p");
    proof2.add_axiom("q");

    let diffs = diff_proofs(&proof1, &proof2);
    // Should have no content differences, only possibly ID differences
    assert!(
        diffs
            .iter()
            .all(|d| matches!(d, ProofDiff::StructuralDifference(_)))
            || diffs.is_empty()
    );
}

#[test]
fn test_diff_different_proofs() {
    let mut proof1 = Proof::new();
    proof1.add_axiom("p");
    proof1.add_axiom("q");

    let mut proof2 = Proof::new();
    proof2.add_axiom("p");
    proof2.add_axiom("r");

    let diffs = diff_proofs(&proof1, &proof2);
    assert!(!diffs.is_empty());
}

#[test]
fn test_similarity_identical() {
    let mut proof1 = Proof::new();
    proof1.add_axiom("p");
    proof1.add_axiom("q");

    let mut proof2 = Proof::new();
    proof2.add_axiom("p");
    proof2.add_axiom("q");

    let sim = compute_similarity(&proof1, &proof2);
    assert_eq!(sim.jaccard_similarity, 1.0);
    assert_eq!(sim.node_overlap, 1.0);
}

#[test]
fn test_similarity_disjoint() {
    let mut proof1 = Proof::new();
    proof1.add_axiom("p");
    proof1.add_axiom("q");

    let mut proof2 = Proof::new();
    proof2.add_axiom("r");
    proof2.add_axiom("s");

    let sim = compute_similarity(&proof1, &proof2);
    assert_eq!(sim.jaccard_similarity, 0.0);
}

#[test]
fn test_similarity_partial_overlap() {
    let mut proof1 = Proof::new();
    proof1.add_axiom("p");
    proof1.add_axiom("q");

    let mut proof2 = Proof::new();
    proof2.add_axiom("p");
    proof2.add_axiom("r");

    let sim = compute_similarity(&proof1, &proof2);
    assert!(sim.jaccard_similarity > 0.0 && sim.jaccard_similarity < 1.0);
}

#[test]
fn test_diff_display() {
    let diff = ProofDiff::OnlyInFirst(ProofNodeId(0), "p".to_string());
    let display = format!("{}", diff);
    assert!(display.contains("p"));
}

#[test]
fn test_similarity_display() {
    let sim = ProofSimilarity {
        jaccard_similarity: 0.75,
        node_overlap: 0.8,
        structural_similarity: 0.9,
    };
    let display = format!("{}", sim);
    assert!(display.contains("75"));
}

mod proptests {
    use super::*;
    use proptest::prelude::*;

    proptest! {
        #[test]
        fn prop_similarity_bounds(size in 1usize..20) {
            let mut proof1 = Proof::new();
            let mut proof2 = Proof::new();

            for i in 0..size {
                proof1.add_axiom(format!("p{}", i));
                proof2.add_axiom(format!("q{}", i));
            }

            let sim = compute_similarity(&proof1, &proof2);

            // All similarity metrics should be between 0 and 1
            prop_assert!(sim.jaccard_similarity >= 0.0 && sim.jaccard_similarity <= 1.0);
            prop_assert!(sim.node_overlap >= 0.0 && sim.node_overlap <= 1.0);
            prop_assert!(sim.structural_similarity >= 0.0 && sim.structural_similarity <= 1.0);
        }

        #[test]
        fn prop_identical_proofs_similarity(size in 1usize..20) {
            let mut proof1 = Proof::new();
            for i in 0..size {
                proof1.add_axiom(format!("p{}", i));
            }

            let mut proof2 = Proof::new();
            for i in 0..size {
                proof2.add_axiom(format!("p{}", i));
            }

            let sim = compute_similarity(&proof1, &proof2);

            // Identical proofs should have perfect similarity
            prop_assert_eq!(sim.jaccard_similarity, 1.0);
            prop_assert_eq!(sim.node_overlap, 1.0);
        }

        #[test]
        fn prop_disjoint_proofs_zero_jaccard(size1 in 1usize..10, size2 in 1usize..10) {
            let mut proof1 = Proof::new();
            for i in 0..size1 {
                proof1.add_axiom(format!("p{}", i));
            }

            let mut proof2 = Proof::new();
            for i in 0..size2 {
                proof2.add_axiom(format!("q{}", i));
            }

            let sim = compute_similarity(&proof1, &proof2);

            // Disjoint proofs should have zero Jaccard similarity
            prop_assert_eq!(sim.jaccard_similarity, 0.0);
        }

        #[test]
        fn prop_diff_empty_proofs(_n in 0usize..1) {
            let proof1 = Proof::new();
            let proof2 = Proof::new();

            let diffs = diff_proofs(&proof1, &proof2);

            // Empty proofs should have no differences
            prop_assert!(diffs.is_empty());
        }

        #[test]
        fn prop_diff_self_is_empty(size in 1usize..20) {
            let mut proof = Proof::new();
            for i in 0..size {
                proof.add_axiom(format!("p{}", i));
            }

            let diffs = diff_proofs(&proof, &proof);

            // A proof compared with itself should only have structural diffs (if any)
            prop_assert!(diffs.iter().all(|d| matches!(d, ProofDiff::StructuralDifference(_))) || diffs.is_empty());
        }

        #[test]
        fn prop_similarity_symmetric(size in 1usize..15) {
            let mut proof1 = Proof::new();
            let mut proof2 = Proof::new();

            for i in 0..size {
                proof1.add_axiom(format!("p{}", i));
                if i % 2 == 0 {
                    proof2.add_axiom(format!("p{}", i));
                } else {
                    proof2.add_axiom(format!("q{}", i));
                }
            }

            let sim1 = compute_similarity(&proof1, &proof2);
            let sim2 = compute_similarity(&proof2, &proof1);

            // Similarity should be symmetric
            prop_assert_eq!(sim1.jaccard_similarity, sim2.jaccard_similarity);
            prop_assert_eq!(sim1.node_overlap, sim2.node_overlap);
        }
    }
}
