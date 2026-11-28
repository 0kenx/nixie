//! `tests`: tests for `traversal`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_node_counter() {
    let mut proof = Proof::new();
    let p1 = proof.add_axiom("p");
    let p2 = proof.add_axiom("q");
    let _p3 = proof.add_inference("and", vec![p1, p2], "(and p q)");

    let mut counter = NodeCounter::default();
    traverse(&proof, &mut counter, TraversalOrder::PreOrder);

    assert_eq!(counter.axioms, 2);
    assert_eq!(counter.inferences, 1);
}

#[test]
fn test_conclusion_collector() {
    let mut proof = Proof::new();
    let p1 = proof.add_axiom("p");
    let p2 = proof.add_axiom("q");
    let _p3 = proof.add_inference("and", vec![p1, p2], "(and p q)");

    let mut collector = ConclusionCollector::default();
    traverse(&proof, &mut collector, TraversalOrder::PreOrder);

    assert_eq!(collector.conclusions.len(), 3);
    assert!(collector.conclusions.contains(&"p".to_string()));
    assert!(collector.conclusions.contains(&"q".to_string()));
    assert!(collector.conclusions.contains(&"(and p q)".to_string()));
}

#[test]
fn test_topological_order() {
    let mut proof = Proof::new();
    let p1 = proof.add_axiom("p");
    let p2 = proof.add_axiom("q");
    let p3 = proof.add_inference("and", vec![p1, p2], "(and p q)");

    let order = topological_order(&proof);
    assert_eq!(order.len(), 3);

    // The root (p3) should come last in topological order
    assert_eq!(order[order.len() - 1], p3);
}

#[test]
fn test_find_all_paths() {
    let mut proof = Proof::new();
    let p1 = proof.add_axiom("p");
    let p2 = proof.add_axiom("q");
    let _p3 = proof.add_inference("and", vec![p1, p2], "(and p q)");

    let paths = find_all_paths(&proof);
    assert_eq!(paths.len(), 2); // Two paths: one through p, one through q
}

#[test]
fn test_traversal_orders() {
    let mut proof = Proof::new();
    let p1 = proof.add_axiom("p");
    let p2 = proof.add_axiom("q");
    let _p3 = proof.add_inference("and", vec![p1, p2], "(and p q)");

    // Test all traversal orders don't crash
    let mut counter = NodeCounter::default();
    traverse(&proof, &mut counter, TraversalOrder::PreOrder);
    assert_eq!(counter.axioms, 2);

    let mut counter = NodeCounter::default();
    traverse(&proof, &mut counter, TraversalOrder::PostOrder);
    assert_eq!(counter.axioms, 2);

    let mut counter = NodeCounter::default();
    traverse(&proof, &mut counter, TraversalOrder::BreadthFirst);
    assert_eq!(counter.axioms, 2);
}
