//! Tests for the inlining's cyclic-predicate scan (issue #222).
use super::cyclic_predicates;
use crate::chc::PredId;
use rustc_hash::{FxHashMap, FxHashSet};

fn pred(i: u8) -> PredId {
    PredId(u32::from(i))
}

fn graph(edges: &[(u8, u8)]) -> FxHashMap<PredId, FxHashSet<PredId>> {
    let mut g: FxHashMap<PredId, FxHashSet<PredId>> = FxHashMap::default();
    for &(a, b) in edges {
        g.entry(pred(a)).or_default().insert(pred(b));
    }
    g
}

/// The reference: a depth-first search from `start`, as the scan once ran it
/// per predicate.
fn reference_cyclic(edges: &FxHashMap<PredId, FxHashSet<PredId>>) -> FxHashSet<PredId> {
    let mut nodes: Vec<PredId> = edges.keys().copied().collect();
    for targets in edges.values() {
        nodes.extend(targets.iter().copied());
    }
    nodes.sort_by_key(|p| p.raw());
    nodes.dedup();
    let mut out = FxHashSet::default();
    for &start in &nodes {
        let mut stack: Vec<PredId> = edges
            .get(&start)
            .map(|s| s.iter().copied().collect())
            .unwrap_or_default();
        let mut visited: FxHashSet<PredId> = FxHashSet::default();
        let mut found = false;
        while let Some(cur) = stack.pop() {
            if cur == start {
                found = true;
                break;
            }
            if !visited.insert(cur) {
                continue;
            }
            if let Some(next) = edges.get(&cur) {
                stack.extend(next.iter().copied());
            }
        }
        if found {
            out.insert(start);
        }
    }
    out
}

/// A directed acyclic chain composes; a back edge anywhere stops the scan
/// from naming the predicates on the cycle – and only those.
#[test]
fn a_chain_has_no_cycle_and_a_back_edge_closes_one() {
    let chain: Vec<(u8, u8)> = (0..200).map(|i| (i, i + 1)).collect();
    let g = graph(&chain);
    assert!(cyclic_predicates(&g).is_empty());

    let mut with_back = chain.clone();
    with_back.push((150, 100));
    let g = graph(&with_back);
    let cyclic = cyclic_predicates(&g);
    for i in 100..=150 {
        assert!(cyclic.contains(&pred(i)), "{i} is on the cycle");
    }
    for i in (0..100).chain(151..=200) {
        assert!(!cyclic.contains(&pred(i)), "{i} is not on the cycle");
    }
    assert_eq!(cyclic, reference_cyclic(&g));
}

/// A self-loop is a cycle of length one; two disjoint cycles are both found.
#[test]
fn self_loops_and_disjoint_cycles() {
    let g = graph(&[(0, 1), (1, 0), (2, 2), (3, 4), (4, 3), (5, 6)]);
    let cyclic = cyclic_predicates(&g);
    assert_eq!(cyclic, [0u8, 1, 2, 3, 4].into_iter().map(pred).collect());
    assert_eq!(cyclic, reference_cyclic(&g));
}

/// Against the reference on pseudo-random graphs.
#[test]
fn random_graphs_agree_with_the_reference_search() {
    let mut state = 0x9E37_79B9_7F4A_7C15u64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for round in 0..300u64 {
        let nodes = 2 + (next() % 40) as u8;
        let edges = next() % (u64::from(nodes) * 3);
        let mut list = Vec::new();
        for _ in 0..edges {
            let a = (next() % u64::from(nodes)) as u8;
            let b = (next() % u64::from(nodes)) as u8;
            list.push((a, b));
        }
        let g = graph(&list);
        let (got, want) = (cyclic_predicates(&g), reference_cyclic(&g));
        assert_eq!(got, want, "round {round}: edges {list:?}");
    }
}
