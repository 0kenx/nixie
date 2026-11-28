//! `tests`: tests for `community_partition`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::community::{LouvainDetector, VariableIncidenceGraph};
use crate::literal::{Lit, Var};

fn make_lit(var: usize, sign: bool) -> Lit {
    let v = Var::new(var as u32);
    if sign { Lit::pos(v) } else { Lit::neg(v) }
}

#[test]
fn test_partition_creation() {
    let clauses = vec![
        Clause::original(vec![make_lit(0, false), make_lit(1, false)]),
        Clause::original(vec![make_lit(0, false), make_lit(1, true)]),
        Clause::original(vec![make_lit(2, false), make_lit(3, false)]),
        Clause::original(vec![make_lit(2, true), make_lit(3, false)]),
    ];

    let partition = CommunityPartition::from_clauses(4, &clauses);

    assert!(partition.num_communities() > 0);
    assert_eq!(partition.total_clauses(), 4);
}

#[test]
fn test_get_partition() {
    let clauses = vec![
        Clause::original(vec![make_lit(0, false), make_lit(1, false)]),
        Clause::original(vec![make_lit(2, false), make_lit(3, false)]),
    ];

    let partition = CommunityPartition::from_clauses(4, &clauses);

    for i in 0..partition.num_communities() {
        let part = partition.get_partition(i);
        assert!(part.len() <= 2);
    }
}

#[test]
fn test_primary_community() {
    // Create a simple VIG to get communities
    let test_clauses = vec![
        Clause::original(vec![make_lit(0, false), make_lit(0, true)]),
        Clause::original(vec![make_lit(1, false)]),
    ];

    let vig = VariableIncidenceGraph::from_clauses(2, &test_clauses);
    let detector = LouvainDetector::default();
    let communities = detector.detect(&vig);

    // Now test with a clause where variable 0 appears twice
    let clause = Clause::original(vec![
        make_lit(0, false),
        make_lit(0, true),
        make_lit(1, false),
    ]);

    let primary = CommunityPartition::get_primary_community(&clause, &communities);
    assert!(primary.is_some());
    // The primary community should be var 0's community since it appears twice
    assert_eq!(primary, Some(communities.community(0)));
}

#[test]
fn test_partition_sizes() {
    let clauses = vec![
        Clause::original(vec![make_lit(0, false), make_lit(1, false)]),
        Clause::original(vec![make_lit(2, false), make_lit(3, false)]),
        Clause::original(vec![make_lit(4, false), make_lit(5, false)]),
    ];

    let partition = CommunityPartition::from_clauses(6, &clauses);
    let sizes = partition.partition_sizes();

    assert_eq!(sizes.iter().sum::<usize>(), 3);
}

#[test]
fn test_create_ordering() {
    let clauses = vec![
        Clause::original(vec![make_lit(0, false), make_lit(1, false)]),
        Clause::original(vec![make_lit(2, false), make_lit(3, false)]),
    ];

    let partition = CommunityPartition::from_clauses(4, &clauses);
    let ordering = partition.create_ordering();

    assert_eq!(ordering.ordering().len(), 4);
}

#[test]
fn test_partition_stats() {
    let clauses = vec![
        Clause::original(vec![make_lit(0, false), make_lit(1, false)]),
        Clause::original(vec![make_lit(2, false), make_lit(3, false)]),
        Clause::original(vec![make_lit(4, false), make_lit(5, false)]),
    ];

    let partition = CommunityPartition::from_clauses(6, &clauses);
    let stats = PartitionStats::from_partition(&partition);

    assert_eq!(stats.total_clauses, 3);
    assert!(stats.avg_partition_size > 0.0);
    assert!(stats.modularity >= 0.0);
}

#[test]
fn test_empty_partition() {
    let partition = CommunityPartition::from_clauses(5, &[]);

    assert_eq!(partition.total_clauses(), 0);
    assert_eq!(partition.num_communities(), 5);
}

#[test]
fn test_single_clause_partition() {
    let clauses = vec![Clause::original(vec![
        make_lit(0, false),
        make_lit(1, false),
    ])];

    let partition = CommunityPartition::from_clauses(2, &clauses);

    assert_eq!(partition.total_clauses(), 1);
}

#[test]
fn test_community_lookup() {
    let clauses = vec![
        Clause::original(vec![make_lit(0, false), make_lit(1, false)]),
        Clause::original(vec![make_lit(2, false), make_lit(3, false)]),
    ];

    let partition = CommunityPartition::from_clauses(4, &clauses);

    // All variables should be assigned to some community
    for var in 0..4 {
        let comm = partition.community(var);
        assert!(comm < partition.num_communities());
    }
}
