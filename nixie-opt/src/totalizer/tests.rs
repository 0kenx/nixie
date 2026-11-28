//! `tests`: tests for `totalizer`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn var(v: u32) -> Var {
    Var(v)
}

fn pos(v: u32) -> Lit {
    Lit::pos(var(v))
}

#[test]
fn test_totalizer_empty() {
    let tot = Totalizer::new(&[], 10);
    assert_eq!(tot.size(), 0);
}

#[test]
fn test_totalizer_single() {
    let inputs = vec![pos(0)];
    let mut tot = Totalizer::new(&inputs, 10);
    assert_eq!(tot.size(), 1);

    let at_least_1 = tot.ensure_bound(1);
    assert_eq!(at_least_1, Some(pos(0)));

    let at_least_2 = tot.ensure_bound(2);
    assert!(at_least_2.is_none());
}

#[test]
fn test_totalizer_two() {
    let inputs = vec![pos(0), pos(1)];
    let mut tot = Totalizer::new(&inputs, 10);
    assert_eq!(tot.size(), 2);

    let at_least_1 = tot.ensure_bound(1);
    assert!(at_least_1.is_some());

    let at_least_2 = tot.ensure_bound(2);
    assert!(at_least_2.is_some());

    // Should have generated some clauses
    assert!(tot.num_clauses() > 0);
}

#[test]
fn test_totalizer_four() {
    let inputs = vec![pos(0), pos(1), pos(2), pos(3)];
    let mut tot = Totalizer::new(&inputs, 10);
    assert_eq!(tot.size(), 4);

    // Encode all bounds
    for k in 1..=4 {
        let lit = tot.ensure_bound(k);
        assert!(lit.is_some(), "at_least({k}) should have a literal");
    }

    // at_least(5) should be None
    let at_least_5 = tot.ensure_bound(5);
    assert!(at_least_5.is_none());

    // Take clauses
    let clauses = tot.take_clauses();
    assert!(!clauses.is_empty());
}

#[test]
fn test_at_most_one_pairwise() {
    let lits = vec![pos(0), pos(1), pos(2)];
    let clauses = encode_at_most_one_pairwise(&lits);

    // Should have C(3,2) = 3 clauses
    assert_eq!(clauses.len(), 3);

    // Each clause should be binary
    for clause in &clauses {
        assert_eq!(clause.lits.len(), 2);
    }
}

#[test]
fn test_incremental_totalizer() {
    let inputs = vec![pos(0), pos(1), pos(2), pos(3)];
    let mut inc_tot = IncrementalTotalizer::new(&inputs, 10);

    // Initial bound is size (at most 4)
    assert_eq!(inc_tot.current_bound(), 4);

    // Set bound to 2
    let (assumption, clauses) = inc_tot.set_bound(2);
    assert!(assumption.is_some());
    assert!(!clauses.is_empty());
    assert_eq!(inc_tot.current_bound(), 2);

    // Weaken to 3
    let (assumption2, _) = inc_tot.weaken();
    assert!(assumption2.is_some());
    assert_eq!(inc_tot.current_bound(), 3);
}

#[test]
fn test_encode_at_most_k_pairwise() {
    let inputs = vec![pos(0), pos(1), pos(2)];
    let (clauses, _, _) = encode_at_most_k(&inputs, 1, CardinalityEncoding::Pairwise, 10);
    assert_eq!(clauses.len(), 3); // pairwise encoding
}

#[test]
fn test_encode_at_most_k_totalizer() {
    let inputs = vec![pos(0), pos(1), pos(2), pos(3)];
    let (clauses, assumption, _) = encode_at_most_k(&inputs, 2, CardinalityEncoding::Totalizer, 10);
    assert!(!clauses.is_empty());
    assert!(assumption.is_some());
}

#[test]
fn test_sequential_counter() {
    let inputs = vec![pos(0), pos(1), pos(2)];
    let (clauses, assumption, _) = encode_sequential_counter(&inputs, 1, 10);
    assert!(!clauses.is_empty());
    assert!(assumption.is_some());
}

#[test]
fn test_cardinality_network_empty() {
    let network = CardinalityNetwork::new(vec![], 10);
    assert_eq!(network.outputs.len(), 0);
}

#[test]
fn test_cardinality_network_single() {
    let inputs = vec![pos(0)];
    let network = CardinalityNetwork::new(inputs, 10);
    assert_eq!(network.outputs.len(), 1);
    assert_eq!(network.at_least(1), Some(pos(0)));
}

#[test]
fn test_cardinality_network_two() {
    let inputs = vec![pos(0), pos(1)];
    let network = CardinalityNetwork::new(inputs, 10);
    assert_eq!(network.outputs.len(), 2);
    assert!(network.at_least(1).is_some());
    assert!(network.at_least(2).is_some());
    assert!(!network.clauses().is_empty());
}

#[test]
fn test_cardinality_network_four() {
    let inputs = vec![pos(0), pos(1), pos(2), pos(3)];
    let network = CardinalityNetwork::new(inputs, 10);
    assert_eq!(network.outputs.len(), 4);

    // All bounds should be available
    for k in 1..=4 {
        assert!(network.at_least(k).is_some(), "at_least({k}) should exist");
    }

    // at_most tests
    for k in 0..3 {
        assert!(network.at_most(k).is_some(), "at_most({k}) should exist");
    }
}

#[test]
fn test_encode_sorted() {
    let inputs = vec![pos(0), pos(1), pos(2), pos(3)];
    let (clauses, assumption, next) = encode_sorted(&inputs, 2, 10);
    assert!(!clauses.is_empty());
    assert!(assumption.is_some());
    assert!(next > 10);
}

#[test]
fn test_encode_at_most_k_sorted() {
    let inputs = vec![pos(0), pos(1), pos(2)];
    let (clauses, assumption, _) = encode_at_most_k(&inputs, 1, CardinalityEncoding::Sorted, 10);
    assert!(!clauses.is_empty());
    assert!(assumption.is_some());
}

#[test]
fn test_encode_at_most_k_cardinality_network() {
    let inputs = vec![pos(0), pos(1), pos(2), pos(3)];
    let (clauses, assumption, _) =
        encode_at_most_k(&inputs, 2, CardinalityEncoding::CardinalityNetwork, 10);
    assert!(!clauses.is_empty());
    assert!(assumption.is_some());
}
