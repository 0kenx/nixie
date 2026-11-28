//! `tests`: tests for `proof`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermId;

#[test]
fn test_empty_proof() {
    let proof = Proof::new();
    assert!(proof.is_empty());
    assert_eq!(proof.size(), 0);
}

#[test]
fn test_create_proof_node() {
    let node = ProofNode::new(
        ProofId(0),
        ProofRule::Assume {
            name: Some("H1".to_string()),
        },
        TermId(1),
    );
    assert_eq!(node.id, ProofId(0));
    assert_eq!(node.conclusion, TermId(1));
    assert!(node.premises.is_empty());
}

#[test]
fn test_proof_with_root() {
    let root_node = ProofNode::new(ProofId(0), ProofRule::Contradiction, TermId(99));
    let proof = Proof::with_root(root_node);

    assert!(!proof.is_empty());
    assert_eq!(proof.size(), 1);
    assert_eq!(proof.root(), ProofId(0));
}

#[test]
fn test_add_proof_nodes() {
    let mut proof = Proof::new();

    let node1 = ProofNode::new(
        ProofId(0),
        ProofRule::Assume {
            name: Some("A".to_string()),
        },
        TermId(1),
    );
    let node2 = ProofNode::new(ProofId(1), ProofRule::ModusPonens, TermId(2));

    proof.add_node(node1);
    proof.add_node(node2);
    proof.set_root(ProofId(1));

    assert_eq!(proof.size(), 2);
    assert_eq!(proof.root(), ProofId(1));
}

#[test]
fn test_proof_node_with_premises() {
    let node = ProofNode::with_premises(
        ProofId(2),
        ProofRule::Resolution { pivot: TermId(5) },
        TermId(3),
        vec![ProofId(0), ProofId(1)],
    );

    assert_eq!(node.premises.len(), 2);
    assert_eq!(node.premises[0], ProofId(0));
    assert_eq!(node.premises[1], ProofId(1));
}

#[test]
fn test_proof_metadata() {
    let mut node = ProofNode::new(
        ProofId(0),
        ProofRule::TheoryLemma {
            theory: "LIA".to_string(),
        },
        TermId(1),
    );

    node.add_metadata("source".to_string(), "farkas".to_string());
    node.add_metadata("hint".to_string(), "coefficient_vector".to_string());

    assert_eq!(node.metadata.len(), 2);
    assert_eq!(node.metadata.get("source"), Some(&"farkas".to_string()));
}

#[test]
fn test_validate_structure_valid_proof() {
    let mut proof = Proof::new();

    // Build a simple valid proof tree:
    //       node2 (root)
    //       /    \
    //   node0   node1
    let node0 = ProofNode::new(
        ProofId(0),
        ProofRule::Assume {
            name: Some("H1".to_string()),
        },
        TermId(1),
    );
    let node1 = ProofNode::new(
        ProofId(1),
        ProofRule::Assume {
            name: Some("H2".to_string()),
        },
        TermId(2),
    );
    let node2 = ProofNode::with_premises(
        ProofId(2),
        ProofRule::Resolution { pivot: TermId(3) },
        TermId(4),
        vec![ProofId(0), ProofId(1)],
    );

    proof.add_node(node0);
    proof.add_node(node1);
    proof.add_node(node2);
    proof.set_root(ProofId(2));

    assert!(proof.validate_structure().is_ok());
}

#[test]
fn test_validate_structure_missing_premise() {
    let mut proof = Proof::new();

    // Node references a non-existent premise
    let node = ProofNode::with_premises(
        ProofId(0),
        ProofRule::Resolution { pivot: TermId(1) },
        TermId(2),
        vec![ProofId(99)], // This premise doesn't exist
    );

    proof.add_node(node);
    proof.set_root(ProofId(0));

    assert!(proof.validate_structure().is_err());
}

#[test]
fn test_validate_structure_missing_root() {
    let mut proof = Proof::new();

    let node = ProofNode::new(ProofId(0), ProofRule::Assume { name: None }, TermId(1));

    proof.add_node(node);
    proof.set_root(ProofId(99)); // Non-existent root

    assert!(proof.validate_structure().is_err());
}

#[test]
fn test_validate_structure_cycle() {
    let mut proof = Proof::new();

    // Create a cycle: node0 -> node1 -> node0
    let mut node0 = ProofNode::new(ProofId(0), ProofRule::ModusPonens, TermId(1));
    node0.add_premise(ProofId(1));

    let mut node1 = ProofNode::new(ProofId(1), ProofRule::ModusPonens, TermId(2));
    node1.add_premise(ProofId(0));

    proof.add_node(node0);
    proof.add_node(node1);
    proof.set_root(ProofId(0));

    assert!(proof.validate_structure().is_err());
}

#[test]
fn test_proof_leaves() {
    let mut proof = Proof::new();

    // Build proof tree with leaves at node0 and node1
    let node0 = ProofNode::new(
        ProofId(0),
        ProofRule::Assume {
            name: Some("H1".to_string()),
        },
        TermId(1),
    );
    let node1 = ProofNode::new(
        ProofId(1),
        ProofRule::Assume {
            name: Some("H2".to_string()),
        },
        TermId(2),
    );
    let node2 = ProofNode::with_premises(
        ProofId(2),
        ProofRule::Resolution { pivot: TermId(3) },
        TermId(4),
        vec![ProofId(0), ProofId(1)],
    );

    proof.add_node(node0);
    proof.add_node(node1);
    proof.add_node(node2);
    proof.set_root(ProofId(2));

    let leaves = proof.leaves();
    assert_eq!(leaves.len(), 2);
    assert!(leaves.contains(&ProofId(0)));
    assert!(leaves.contains(&ProofId(1)));
}

#[test]
fn test_proof_height() {
    let mut proof = Proof::new();

    // Build a proof tree of height 2:
    //         node3 (root)
    //            |
    //         node2
    //         /    \
    //     node0   node1
    let node0 = ProofNode::new(
        ProofId(0),
        ProofRule::Assume {
            name: Some("H1".to_string()),
        },
        TermId(1),
    );
    let node1 = ProofNode::new(
        ProofId(1),
        ProofRule::Assume {
            name: Some("H2".to_string()),
        },
        TermId(2),
    );
    let node2 = ProofNode::with_premises(
        ProofId(2),
        ProofRule::Resolution { pivot: TermId(3) },
        TermId(4),
        vec![ProofId(0), ProofId(1)],
    );
    let node3 = ProofNode::with_premises(
        ProofId(3),
        ProofRule::Contradiction,
        TermId(5),
        vec![ProofId(2)],
    );

    proof.add_node(node0);
    proof.add_node(node1);
    proof.add_node(node2);
    proof.add_node(node3);
    proof.set_root(ProofId(3));

    assert_eq!(proof.height(), 2);
}

#[test]
fn test_proof_height_single_node() {
    let proof = Proof::with_root(ProofNode::new(ProofId(0), ProofRule::Tautology, TermId(1)));

    assert_eq!(proof.height(), 0);
}

#[test]
fn test_prune_unreachable() {
    let mut proof = Proof::new();

    // Build a proof with unreachable nodes
    let node0 = ProofNode::new(
        ProofId(0),
        ProofRule::Assume {
            name: Some("H1".to_string()),
        },
        TermId(1),
    );
    let node1 = ProofNode::new(
        ProofId(1),
        ProofRule::Assume {
            name: Some("H2".to_string()),
        },
        TermId(2),
    );
    let node2 = ProofNode::with_premises(
        ProofId(2),
        ProofRule::Resolution { pivot: TermId(3) },
        TermId(4),
        vec![ProofId(0)], // Only uses node0, not node1
    );

    // Add an unreachable node
    let node3 = ProofNode::new(
        ProofId(3),
        ProofRule::Assume {
            name: Some("unused".to_string()),
        },
        TermId(5),
    );

    proof.add_node(node0);
    proof.add_node(node1);
    proof.add_node(node2);
    proof.add_node(node3);
    proof.set_root(ProofId(2));

    assert_eq!(proof.size(), 4);

    // Prune unreachable nodes
    let removed = proof.prune_unreachable();

    // Should remove node1 and node3 (both unreachable)
    assert_eq!(removed, 2);
    assert_eq!(proof.size(), 2);
    assert!(proof.get_node(ProofId(0)).is_some());
    assert!(proof.get_node(ProofId(1)).is_none());
    assert!(proof.get_node(ProofId(2)).is_some());
    assert!(proof.get_node(ProofId(3)).is_none());
}

#[test]
fn test_simplify_redundant_rewrites() {
    let mut proof = Proof::new();

    // Build a proof with redundant rewrite steps
    let node0 = ProofNode::new(
        ProofId(0),
        ProofRule::Assume {
            name: Some("H1".to_string()),
        },
        TermId(1),
    );

    // Redundant rewrite (single premise)
    let node1 =
        ProofNode::with_premises(ProofId(1), ProofRule::Rewrite, TermId(2), vec![ProofId(0)]);

    // Another redundant rewrite
    let node2 = ProofNode::with_premises(
        ProofId(2),
        ProofRule::Substitution,
        TermId(3),
        vec![ProofId(1)],
    );

    // Final resolution
    let node3 = ProofNode::with_premises(
        ProofId(3),
        ProofRule::Contradiction,
        TermId(4),
        vec![ProofId(2)],
    );

    proof.add_node(node0);
    proof.add_node(node1);
    proof.add_node(node2);
    proof.add_node(node3);
    proof.set_root(ProofId(3));

    assert_eq!(proof.size(), 4);

    // Simplify the proof
    let removed = proof.simplify();

    // Should remove the two redundant rewrites
    assert_eq!(removed, 2);
    assert_eq!(proof.size(), 2);

    // node3 should now directly reference node0
    let node3_simplified = proof
        .get_node(ProofId(3))
        .expect("test operation should succeed");
    assert_eq!(node3_simplified.premises, vec![ProofId(0)]);
}

#[test]
fn test_minimize_proof() {
    let mut proof = Proof::new();

    // Build a proof with extra assumptions
    let node0 = ProofNode::new(
        ProofId(0),
        ProofRule::Assume {
            name: Some("used".to_string()),
        },
        TermId(1),
    );

    let node1 = ProofNode::new(
        ProofId(1),
        ProofRule::Assume {
            name: Some("unused".to_string()),
        },
        TermId(2),
    );

    let node2 = ProofNode::with_premises(
        ProofId(2),
        ProofRule::ModusPonens,
        TermId(3),
        vec![ProofId(0)], // Only uses node0
    );

    proof.add_node(node0);
    proof.add_node(node1);
    proof.add_node(node2);
    proof.set_root(ProofId(2));

    assert_eq!(proof.size(), 3);

    // Minimize the proof
    let minimized = proof.minimize();

    // Should only contain node0 and node2
    assert_eq!(minimized.size(), 2);
    assert!(minimized.get_node(ProofId(0)).is_some());
    assert!(minimized.get_node(ProofId(1)).is_none());
    assert!(minimized.get_node(ProofId(2)).is_some());
    assert_eq!(minimized.root(), ProofId(2));
}

#[test]
fn test_proof_statistics() {
    let mut proof = Proof::new();

    // Build a proof with various rule types
    let node0 = ProofNode::new(
        ProofId(0),
        ProofRule::Assume {
            name: Some("H1".to_string()),
        },
        TermId(1),
    );
    let node1 = ProofNode::new(
        ProofId(1),
        ProofRule::Assume {
            name: Some("H2".to_string()),
        },
        TermId(2),
    );
    let node2 = ProofNode::with_premises(
        ProofId(2),
        ProofRule::Resolution { pivot: TermId(3) },
        TermId(4),
        vec![ProofId(0), ProofId(1)],
    );
    let node3 = ProofNode::with_premises(
        ProofId(3),
        ProofRule::TheoryLemma {
            theory: "LIA".to_string(),
        },
        TermId(5),
        vec![ProofId(2)],
    );
    let node4 =
        ProofNode::with_premises(ProofId(4), ProofRule::Rewrite, TermId(6), vec![ProofId(3)]);

    proof.add_node(node0);
    proof.add_node(node1);
    proof.add_node(node2);
    proof.add_node(node3);
    proof.add_node(node4);
    proof.set_root(ProofId(4));

    let stats = proof.statistics();

    assert_eq!(stats.total_nodes, 5);
    assert_eq!(stats.assumptions, 2);
    assert_eq!(stats.resolutions, 1);
    assert_eq!(stats.theory_lemmas, 1);
    assert_eq!(stats.rewrites, 1);
    assert_eq!(stats.height, 3);
}

#[test]
fn test_simplify_preserves_validity() {
    let mut proof = Proof::new();

    // Build a valid proof with redundant steps
    let node0 = ProofNode::new(
        ProofId(0),
        ProofRule::Assume {
            name: Some("H1".to_string()),
        },
        TermId(1),
    );
    let node1 =
        ProofNode::with_premises(ProofId(1), ProofRule::Rewrite, TermId(2), vec![ProofId(0)]);
    let node2 = ProofNode::with_premises(
        ProofId(2),
        ProofRule::Contradiction,
        TermId(3),
        vec![ProofId(1)],
    );

    proof.add_node(node0);
    proof.add_node(node1);
    proof.add_node(node2);
    proof.set_root(ProofId(2));

    // Validate before simplification
    assert!(proof.validate_structure().is_ok());

    // Simplify
    proof.simplify();

    // Validate after simplification
    assert!(proof.validate_structure().is_ok());
}

#[test]
fn test_minimize_empty_proof() {
    let proof = Proof::new();
    let minimized = proof.minimize();
    assert_eq!(minimized.size(), 0);
}
