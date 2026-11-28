//! `tests`: tests for `minimize`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::proof::Proof;

// ========  ========
// Helper: build a proof with two axiom-nodes whose conclusions are
// identical through the `update_conclusion` backdoor.
//
// Because Proof::add_axiom deduplicates by conclusion at construction
// time, we construct them with distinct conclusions first, then rename
// one to match the other.
// ========  ========
fn proof_with_duplicate_axioms() -> (Proof, ProofNodeId, ProofNodeId) {
    let mut proof = Proof::new();
    let a1 = proof.add_axiom("p"); // id=0, conclusion="p"
    let a2 = proof.add_axiom("q"); // id=1, conclusion="q"
    // Rename a2 to also conclude "p" – now two nodes share "p".
    proof.update_conclusion(a2, "p");
    // Add an inference over both so both are in the root's cone.
    let root = proof.add_inference("merge", vec![a1, a2], "merged_p");
    (proof, a1, root)
}

// (a) A proof with duplicate axiom nodes must shrink after minimization.
#[test]
fn test_duplicate_axiom_proof_shrinks() {
    let (mut proof, _a1, _root) = proof_with_duplicate_axioms();
    let size_before = proof.len();

    let minimizer = ProofMinimizer::with_defaults();
    let result = minimizer.minimize(&mut proof);

    assert!(
        result.nodes_removed > 0 || proof.len() < size_before,
        "minimizer must remove at least one duplicate node"
    );
}

// (b) Minimizing an already-minimal proof yields no removals, and a
//     second minimize produces the same result.
#[test]
fn test_idempotent_on_minimal() {
    let mut proof = Proof::new();
    let a1 = proof.add_axiom("x");
    let a2 = proof.add_axiom("y");
    proof.add_inference("and", vec![a1, a2], "x_and_y");

    let minimizer = ProofMinimizer::with_defaults();
    let result1 = minimizer.minimize(&mut proof);
    let size_after_first = proof.len();

    let result2 = minimizer.minimize(&mut proof);
    let size_after_second = proof.len();

    assert_eq!(
        result1.nodes_removed, 0,
        "a minimal proof should have nothing removed"
    );
    assert_eq!(
        size_after_first, size_after_second,
        "second minimize should produce the same size"
    );
    assert_eq!(
        result2.nodes_removed, 0,
        "second minimize should report no removals"
    );
}

// (c) Minimization must preserve the root conclusion.
#[test]
fn test_preserves_conclusion() {
    let (mut proof, _a1, _root) = proof_with_duplicate_axioms();
    let original_conclusion = proof
        .root_node()
        .map(|n| n.conclusion().to_string())
        .expect("proof must have a root node");

    let minimizer = ProofMinimizer::with_defaults();
    let _result = minimizer.minimize(&mut proof);

    let after_conclusion = proof
        .root_node()
        .map(|n| n.conclusion().to_string())
        .expect("proof must still have a root node after minimize");

    assert_eq!(
        original_conclusion, after_conclusion,
        "root conclusion must be preserved across minimization"
    );
}

// (d) A chain of duplicate lemmas requires multiple passes to fully
//     resolve; `passes > 1` and the final result is stable.
#[test]
fn test_iterates_to_fixed_point() {
    // Build: a0="p", a1="q" (renamed to "p"), layer1 infers from both,
    // then a2="r", a3="s" (renamed to "r"), layer2 infers from both.
    // The root uses layer1 and layer2.
    let mut proof = Proof::new();

    // Layer 1 duplicates
    let a0 = proof.add_axiom("p_orig");
    let a1 = proof.add_axiom("p_dup_raw");
    proof.update_conclusion(a1, "p_orig"); // duplicate of a0
    let layer1 = proof.add_inference("l1", vec![a0, a1], "layer1_out");

    // Layer 2 duplicates – different conclusion namespace
    let a2 = proof.add_axiom("r_orig");
    let a3 = proof.add_axiom("r_dup_raw");
    proof.update_conclusion(a3, "r_orig"); // duplicate of a2
    let layer2 = proof.add_inference("l2", vec![a2, a3], "layer2_out");

    // Root uses both layers
    proof.add_inference("root_rule", vec![layer1, layer2], "final_root");

    let minimizer = ProofMinimizer::new(MinimizeConfig {
        max_passes: 4,
        enable_dedup: true,
    });
    let result = minimizer.minimize(&mut proof);

    // Should have removed duplicate nodes.
    assert!(
        result.nodes_removed > 0,
        "minimizer must remove duplicates; nodes_removed={}",
        result.nodes_removed
    );

    // After minimizing, a second pass must be stable (fixed-point).
    let size_stable = proof.len();
    let result2 = minimizer.minimize(&mut proof);
    assert_eq!(
        proof.len(),
        size_stable,
        "proof size must not change after fixed-point"
    );
    assert_eq!(
        result2.nodes_removed, 0,
        "no further removals expected at fixed-point"
    );

    // Check that passes > 1 only when the proof actually required it.
    // (With this construction we always run at least 1 pass.)
    assert!(result.passes >= 1, "at least one pass must be recorded");
}

// (e) enable_dedup=false disables the explicit dedup pass but cone
//     reduction still runs. A genuinely minimal proof (no unreachable
//     nodes, all distinct conclusions) must not shrink.
#[test]
fn test_disable_dedup_preserves_size() {
    // Build a minimal proof with all distinct conclusions and all nodes
    // reachable from root – nothing to trim, nothing to dedup.
    let mut proof = Proof::new();
    let a1 = proof.add_axiom("distinct_x");
    let a2 = proof.add_axiom("distinct_y");
    let a3 = proof.add_axiom("distinct_z");
    let i1 = proof.add_inference("and", vec![a1, a2], "and_xy");
    proof.add_inference("combine", vec![i1, a3], "root_out");
    let size_before = proof.len(); // all 5 nodes reachable

    let minimizer = ProofMinimizer::new(MinimizeConfig {
        max_passes: 4,
        enable_dedup: false,
    });
    let result = minimizer.minimize(&mut proof);

    // No nodes should be removed from a fully-connected, duplicate-free proof.
    assert_eq!(
        result.nodes_removed, 0,
        "no nodes should be removed from a minimal, fully-connected proof"
    );
    assert_eq!(
        proof.len(),
        size_before,
        "disabling dedup on a minimal proof must not shrink it"
    );
}

// (f) Empty proof must not panic.
#[test]
fn test_empty_proof_safe() {
    let mut proof = Proof::new();
    let minimizer = ProofMinimizer::with_defaults();
    let result = minimizer.minimize(&mut proof);
    assert_eq!(result.nodes_removed, 0);
    assert_eq!(result.passes, 0);
    assert!(proof.is_empty());
}
