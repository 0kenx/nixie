//! `tests`: tests for `lazy`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_lazy_node_new() {
    let proof = Proof::new();
    let proof_rc = Rc::new(proof);
    let lazy_node = LazyNode::new(ProofNodeId(0), proof_rc);
    assert_eq!(lazy_node.id, ProofNodeId(0));
    assert!(!lazy_node.is_forced());
}

#[test]
fn test_lazy_proof_new() {
    let proof = Proof::new();
    let lazy_proof = LazyProof::new(proof);
    assert!(lazy_proof.is_empty());
}

#[test]
fn test_get_lazy_node() {
    let mut proof = Proof::new();
    let id = proof.add_axiom("x = x");
    let lazy_proof = LazyProof::new(proof);

    let lazy_node = lazy_proof.get_lazy_node(id);
    assert!(lazy_node.is_some());
}

#[test]
fn test_force_node() {
    let mut proof = Proof::new();
    let id = proof.add_axiom("x = x");
    let lazy_proof = LazyProof::new(proof);

    let node = lazy_proof.force_node(id);
    assert!(node.is_some());
    assert_eq!(
        node.expect("test operation should succeed").conclusion(),
        "x = x"
    );
}

#[test]
fn test_is_axiom_lazy() {
    let mut proof = Proof::new();
    let id = proof.add_axiom("x = x");
    let lazy_proof = LazyProof::new(proof);

    assert!(lazy_proof.is_axiom_lazy(id));
}

#[test]
fn test_lazy_stats() {
    let mut proof = Proof::new();
    let id = proof.add_axiom("x = x");
    let lazy_proof = LazyProof::new(proof);

    // First access - cache miss
    let _ = lazy_proof.get_lazy_node(id);
    let stats = lazy_proof.get_stats();
    assert_eq!(stats.cache_misses, 1);

    // Second access - cache hit
    let _ = lazy_proof.get_lazy_node(id);
    let stats = lazy_proof.get_stats();
    assert_eq!(stats.cache_hits, 1);
}

#[test]
fn test_lazy_stats_hit_rate() {
    let stats = LazyStats {
        cache_hits: 7,
        cache_misses: 3,
        forced_evaluations: 10,
    };
    assert_eq!(stats.hit_rate(), 0.7);
}

#[test]
fn test_clear_cache() {
    let mut proof = Proof::new();
    let id = proof.add_axiom("x = x");
    let lazy_proof = LazyProof::new(proof);

    let _ = lazy_proof.get_lazy_node(id);
    lazy_proof.clear_cache();

    // Should be cache miss after clear
    let _ = lazy_proof.get_lazy_node(id);
    let stats = lazy_proof.get_stats();
    assert_eq!(stats.cache_misses, 2); // One before clear, one after
}

#[test]
fn test_lazy_dependency_resolver() {
    let mut proof = Proof::new();
    let ax1 = proof.add_axiom("x = x");
    let ax2 = proof.add_axiom("y = y");
    let res = proof.add_inference("resolution", vec![ax1, ax2], "x = x or y = y");

    let resolver = LazyDependencyResolver::new(proof);
    let deps = resolver.get_dependencies(res);
    assert_eq!(deps.len(), 3); // ax1, ax2, res
}

#[test]
fn test_depends_on() {
    let mut proof = Proof::new();
    let ax1 = proof.add_axiom("x = x");
    let ax2 = proof.add_axiom("y = y");
    let res = proof.add_inference("resolution", vec![ax1, ax2], "x = x or y = y");

    let resolver = LazyDependencyResolver::new(proof);
    assert!(resolver.depends_on(res, ax1));
    assert!(resolver.depends_on(res, ax2));
    assert!(!resolver.depends_on(ax1, res));
}

#[test]
fn test_get_premises_lazy() {
    let mut proof = Proof::new();
    let ax1 = proof.add_axiom("x = x");
    let ax2 = proof.add_axiom("y = y");
    let res = proof.add_inference("resolution", vec![ax1, ax2], "x = x or y = y");

    let lazy_proof = LazyProof::new(proof);
    let premises = lazy_proof.get_premises_lazy(res);
    assert_eq!(premises.len(), 2);
}
