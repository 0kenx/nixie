//! `tests`: tests for `cardinality_network`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn var(v: u32) -> Var {
    Var(v)
}

fn pos(v: u32) -> Lit {
    Lit::pos(var(v))
}

#[test]
fn test_sorting_network_empty() {
    let mut network = SortingNetwork::new(10, CardinalityNetworkEncoding::Sorting);
    let outputs = network.build_sorting_network(&[]);
    assert!(outputs.is_empty());
}

#[test]
fn test_sorting_network_single() {
    let mut network = SortingNetwork::new(10, CardinalityNetworkEncoding::Sorting);
    let inputs = vec![pos(0)];
    let outputs = network.build_sorting_network(&inputs);
    assert_eq!(outputs.len(), 1);
    assert_eq!(outputs[0], pos(0));
}

#[test]
fn test_sorting_network_two() {
    let mut network = SortingNetwork::new(10, CardinalityNetworkEncoding::Sorting);
    let inputs = vec![pos(0), pos(1)];
    let outputs = network.build_sorting_network(&inputs);
    assert_eq!(outputs.len(), 2);
    // Should have generated comparison clauses
    assert!(network.num_clauses() > 0);
}

#[test]
fn test_sorting_network_four() {
    let mut network = SortingNetwork::new(10, CardinalityNetworkEncoding::Sorting);
    let inputs = vec![pos(0), pos(1), pos(2), pos(3)];
    let outputs = network.build_sorting_network(&inputs);
    assert_eq!(outputs.len(), 4);
    assert!(network.num_clauses() > 0);
}

#[test]
fn test_direct_amo() {
    let mut network = SortingNetwork::new(10, CardinalityNetworkEncoding::Direct);
    let inputs = vec![pos(0), pos(1), pos(2)];
    let outputs = network.build_direct_amo(&inputs);
    assert_eq!(outputs.len(), 1); // One output representing "at least one"
    // Should have C(3,2) = 3 pairwise clauses + definition clauses
    assert!(network.num_clauses() >= 3);
}

#[test]
fn test_cardinality_network() {
    let mut network = SortingNetwork::new(10, CardinalityNetworkEncoding::Cardinality);
    let inputs = vec![pos(0), pos(1), pos(2), pos(3)];
    let outputs = network.build_cardinality_network(&inputs, 2);
    // Should produce outputs for checking at-most-2
    assert!(!outputs.is_empty());
    assert!(network.num_clauses() > 0);
}

#[test]
fn test_encode_at_most_k_direct() {
    let inputs = vec![pos(0), pos(1), pos(2)];
    let (clauses, _, _) =
        encode_at_most_k_cardinality_network(&inputs, 1, CardinalityNetworkEncoding::Direct, 10);
    assert!(clauses.len() >= 3); // At least pairwise clauses
}

#[test]
fn test_encode_at_most_k_sorting() {
    let inputs = vec![pos(0), pos(1), pos(2), pos(3)];
    let (clauses, assumption, _) =
        encode_at_most_k_cardinality_network(&inputs, 2, CardinalityNetworkEncoding::Sorting, 10);
    assert!(!clauses.is_empty());
    assert!(assumption.is_some());
}

#[test]
fn test_power_of_two() {
    assert!(SortingNetwork::is_power_of_two(1));
    assert!(SortingNetwork::is_power_of_two(2));
    assert!(SortingNetwork::is_power_of_two(4));
    assert!(SortingNetwork::is_power_of_two(8));
    assert!(!SortingNetwork::is_power_of_two(3));
    assert!(!SortingNetwork::is_power_of_two(5));
    assert!(!SortingNetwork::is_power_of_two(0));
}

#[test]
fn test_greatest_power_of_two() {
    assert_eq!(SortingNetwork::greatest_power_of_two_less_than(7), 4);
    assert_eq!(SortingNetwork::greatest_power_of_two_less_than(8), 4);
    assert_eq!(SortingNetwork::greatest_power_of_two_less_than(9), 8);
    assert_eq!(SortingNetwork::greatest_power_of_two_less_than(15), 8);
    assert_eq!(SortingNetwork::greatest_power_of_two_less_than(16), 8);
}
