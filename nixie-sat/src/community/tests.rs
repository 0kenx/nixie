//! `tests`: tests for `community`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::literal::{Lit, Var};

fn make_lit(var: usize, sign: bool) -> Lit {
    let v = Var::new(var as u32);
    if sign { Lit::pos(v) } else { Lit::neg(v) }
}

#[test]
fn test_vig_creation() {
    let clauses = vec![
        Clause::original(vec![make_lit(0, false), make_lit(1, false)]),
        Clause::original(vec![make_lit(1, false), make_lit(2, false)]),
        Clause::original(vec![make_lit(0, false), make_lit(2, false)]),
    ];

    let vig = VariableIncidenceGraph::from_clauses(3, &clauses);

    assert_eq!(vig.num_vars(), 3);
    assert!(vig.degree(0) > 0.0);
    assert!(vig.degree(1) > 0.0);
    assert!(vig.degree(2) > 0.0);
}

#[test]
fn test_vig_edges() {
    let clauses = vec![Clause::original(vec![
        make_lit(0, false),
        make_lit(1, false),
    ])];

    let vig = VariableIncidenceGraph::from_clauses(2, &clauses);

    assert_eq!(vig.neighbors(0).get(&1), Some(&1.0));
    assert_eq!(vig.neighbors(1).get(&0), Some(&1.0));
}

#[test]
fn test_communities_creation() {
    let communities = Communities::new(5);

    assert_eq!(communities.num_communities(), 5);
    assert_eq!(communities.community(0), 0);
    assert_eq!(communities.community(4), 4);
}

#[test]
fn test_communities_renumber() {
    let mut communities = Communities::new(5);
    communities.assign(0, 10);
    communities.assign(1, 10);
    communities.assign(2, 20);
    communities.assign(3, 20);
    communities.assign(4, 30);

    communities.renumber_communities();

    assert_eq!(communities.num_communities(), 3);
    assert_eq!(communities.community(0), communities.community(1));
    assert_eq!(communities.community(2), communities.community(3));
}

#[test]
fn test_louvain_simple() {
    // Create a simple graph: 0-1-2-3, 4-5
    let clauses = vec![
        Clause::original(vec![make_lit(0, false), make_lit(1, false)]),
        Clause::original(vec![make_lit(1, false), make_lit(2, false)]),
        Clause::original(vec![make_lit(2, false), make_lit(3, false)]),
        Clause::original(vec![make_lit(4, false), make_lit(5, false)]),
    ];

    let vig = VariableIncidenceGraph::from_clauses(6, &clauses);
    let detector = LouvainDetector::default();
    let communities = detector.detect(&vig);

    // Should detect 2 communities
    assert!(communities.num_communities() <= 3);

    // 0,1,2,3 should be in one community, 4,5 in another
    let comm_01 = communities.community(0);
    let comm_45 = communities.community(4);
    assert_ne!(comm_01, comm_45);
}

#[test]
fn test_community_ordering() {
    let clauses = vec![
        Clause::original(vec![make_lit(0, false), make_lit(1, false)]),
        Clause::original(vec![make_lit(2, false), make_lit(3, false)]),
    ];

    let vig = VariableIncidenceGraph::from_clauses(4, &clauses);
    let detector = LouvainDetector::default();
    let communities = detector.detect(&vig);
    let ordering = CommunityOrdering::new(communities);

    assert_eq!(ordering.ordering().len(), 4);
}

#[test]
fn test_same_community() {
    let clauses = vec![
        Clause::original(vec![make_lit(0, false), make_lit(1, false)]),
        Clause::original(vec![make_lit(2, false), make_lit(3, false)]),
    ];

    let vig = VariableIncidenceGraph::from_clauses(4, &clauses);
    let detector = LouvainDetector::default();
    let communities = detector.detect(&vig);
    let ordering = CommunityOrdering::new(communities);

    let same = ordering.same_community(0);
    assert!(same.contains(&0));
}

#[test]
fn test_community_stats() {
    let mut communities = Communities::new(10);
    // Assign all variables to two communities
    communities.assign(0, 0);
    communities.assign(1, 0);
    communities.assign(2, 0);
    communities.assign(3, 0);
    communities.assign(4, 0);
    communities.assign(5, 1);
    communities.assign(6, 1);
    communities.assign(7, 1);
    communities.assign(8, 1);
    communities.assign(9, 1);
    communities.renumber_communities();

    let stats = CommunityStats::from_communities(&communities);

    assert_eq!(stats.num_communities, 2);
    assert_eq!(stats.num_vars, 10);
    assert_eq!(stats.avg_community_size, 5.0);
    assert_eq!(stats.min_community_size, 5);
    assert_eq!(stats.max_community_size, 5);
}

#[test]
fn test_modularity_calculation() {
    let clauses = vec![
        Clause::original(vec![make_lit(0, false), make_lit(1, false)]),
        Clause::original(vec![make_lit(2, false), make_lit(3, false)]),
    ];

    let vig = VariableIncidenceGraph::from_clauses(4, &clauses);
    let detector = LouvainDetector::default();
    let communities = detector.detect(&vig);

    // Modularity should be non-negative
    assert!(communities.modularity() >= 0.0);
}
