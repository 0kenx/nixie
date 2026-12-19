//! `tests`: tests for `bellman_ford`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::diff_logic::graph::DiffConstraint;
use nixie_core::ast::TermId;

fn create_test_graph() -> ConstraintGraph {
    let mut graph = ConstraintGraph::new(true);
    let term_x = TermId::from(1u32);
    let term_y = TermId::from(2u32);
    let term_z = TermId::from(3u32);
    let origin = TermId::from(100u32);

    let x = graph.get_or_create_var(term_x);
    let y = graph.get_or_create_var(term_y);
    let z = graph.get_or_create_var(term_z);

    // x - y ≤ 3, y - z ≤ 2, z - x ≤ 1 (cycle 6 ≥ 0).
    graph.add_constraint(DiffConstraint::new_leq(
        x,
        y,
        Rational64::from_integer(3),
        origin,
    ));
    graph.add_constraint(DiffConstraint::new_leq(
        y,
        z,
        Rational64::from_integer(2),
        origin,
    ));
    graph.add_constraint(DiffConstraint::new_leq(
        z,
        x,
        Rational64::from_integer(1),
        origin,
    ));

    let _ = (x, y, z);
    graph
}

#[test]
fn test_bellman_ford_no_cycle() {
    let graph = create_test_graph();
    let mut bf = BellmanFord::new();
    match bf.run(&graph) {
        BellmanFordResult::Distances(dists) => {
            assert_eq!(dists.len(), 3);
            // Multi-source: every distance ≤ 0.
            assert!(
                dists
                    .iter()
                    .flatten()
                    .all(|d| *d <= Rational64::from_integer(0))
            );
        }
        BellmanFordResult::NegativeCycle(_) => {
            panic!("Should not detect negative cycle");
        }
    }
}

#[test]
fn test_bellman_ford_negative_cycle() {
    let mut graph = ConstraintGraph::new(true);
    let term_x = TermId::from(1u32);
    let term_y = TermId::from(2u32);
    let term_z = TermId::from(3u32);
    let origin = TermId::from(100u32);

    let x = graph.get_or_create_var(term_x);
    let y = graph.get_or_create_var(term_y);
    let z = graph.get_or_create_var(term_z);

    // x - y ≤ -1, y - z ≤ -1, z - x ≤ -1 (cycle -3 < 0).
    graph.add_constraint(DiffConstraint::new_leq(
        x,
        y,
        Rational64::from_integer(-1),
        origin,
    ));
    graph.add_constraint(DiffConstraint::new_leq(
        y,
        z,
        Rational64::from_integer(-1),
        origin,
    ));
    graph.add_constraint(DiffConstraint::new_leq(
        z,
        x,
        Rational64::from_integer(-1),
        origin,
    ));

    let mut bf = BellmanFord::new();
    match bf.run(&graph) {
        BellmanFordResult::Distances(_) => {
            panic!("Should detect negative cycle");
        }
        BellmanFordResult::NegativeCycle(cycle) => {
            assert!(!cycle.edges.is_empty());
            assert!(cycle.total_weight < Rational64::from_integer(0));
        }
    }
}

#[test]
fn test_spfa_no_cycle() {
    let graph = create_test_graph();
    let mut spfa = Spfa::new();
    match spfa.run(&graph) {
        BellmanFordResult::Distances(dists) => {
            assert_eq!(dists.len(), 3);
        }
        BellmanFordResult::NegativeCycle(_) => {
            panic!("Should not detect negative cycle");
        }
    }
}

#[test]
fn test_spfa_negative_cycle() {
    let mut graph = ConstraintGraph::new(true);
    let term_x = TermId::from(1u32);
    let term_y = TermId::from(2u32);
    let origin = TermId::from(100u32);

    let x = graph.get_or_create_var(term_x);
    let y = graph.get_or_create_var(term_y);

    // x - y ≤ -1, y - x ≤ -1 (cycle -2 < 0).
    graph.add_constraint(DiffConstraint::new_leq(
        x,
        y,
        Rational64::from_integer(-1),
        origin,
    ));
    graph.add_constraint(DiffConstraint::new_leq(
        y,
        x,
        Rational64::from_integer(-1),
        origin,
    ));

    let mut spfa = Spfa::new();
    match spfa.run(&graph) {
        BellmanFordResult::Distances(_) => {
            panic!("Should detect negative cycle");
        }
        BellmanFordResult::NegativeCycle(cycle) => {
            assert!(!cycle.edges.is_empty());
        }
    }
}

#[test]
fn seeded_spfa_updates_distances() {
    // (The former `seed_from` API was removed: relaxing from the new
    // edge's source over cached multi-source distances can be absorbed
    // by a shorter distance from another source and miss a genuinely
    // new negative cycle – the false-SAT regression covered by
    // `incremental_check_absorption_still_detects_cycle` in solver.rs.
    // The multi-source closure itself stays covered above.)
    let mut graph = ConstraintGraph::new(true);
    let tx = TermId::from(1u32);
    let ty = TermId::from(2u32);
    let origin = TermId::from(9u32);
    let x = graph.get_or_create_var(tx);
    let y = graph.get_or_create_var(ty);
    graph.add_constraint(DiffConstraint::new_leq(
        x,
        y,
        Rational64::from_integer(3),
        origin,
    ));
    let mut spfa = Spfa::new();
    match spfa.run(&graph) {
        BellmanFordResult::Distances(d) => {
            assert_eq!(d[y.id() as usize], Some(Rational64::from_integer(0)));
        }
        _ => panic!("consistent"),
    }
}

#[test]
fn an_integer_relaxation_is_the_general_sum() {
    // Both sides through every branch of `Ratio::reduce`: the zero and the
    // one it special-cases, either sign, and both extremes.  Sums that
    // overflow are left out: the point is the value, not the panic.
    let values = [
        0i64,
        1,
        -1,
        2,
        -2,
        3,
        7,
        -7,
        100,
        -100,
        4_096,
        -65_535,
        i64::MAX,
        i64::MAX - 1,
        i64::MIN,
        i64::MIN + 1,
    ];
    for a in &values {
        for b in &values {
            let (a, b) = (*a, *b);
            let Some(sum) = a.checked_add(b) else {
                continue;
            };
            let (a, b) = (Rational64::from_integer(a), Rational64::from_integer(b));
            assert_eq!(extend_distance(&a, &b), a + b);
            assert_eq!(extend_distance(&a, &b), Rational64::from_integer(sum));
            assert_eq!(*extend_distance(&a, &b).denom(), 1);
        }
    }
}

#[test]
fn a_real_relaxation_keeps_the_general_sum() {
    let cases = [
        ((1, 2), (1, 3), (5, 6)),
        ((-1, 2), (1, 6), (-1, 3)),
        ((1, 4), (3, 4), (1, 1)),
        ((1, 2), (1, 2), (1, 1)),
        ((-5, 3), (5, 3), (0, 1)),
        ((7, 3), (-1, 6), (13, 6)),
    ];
    for ((an, ad), (bn, bd), (cn, cd)) in cases {
        let (a, b) = (Rational64::new(an, ad), Rational64::new(bn, bd));
        assert_eq!(extend_distance(&a, &b), a + b);
        assert_eq!(extend_distance(&a, &b), Rational64::new(cn, cd));
    }
    // One fractional operand is enough to take the general path.
    assert_eq!(
        extend_distance(&Rational64::from_integer(2), &Rational64::new(1, 2)),
        Rational64::new(5, 2)
    );
    assert_eq!(
        extend_distance(&Rational64::new(1, 2), &Rational64::from_integer(-3)),
        Rational64::new(-5, 2)
    );
}

#[test]
fn spfa_distances_relax_through_two_hops() {
    // y - z ≤ -2 (z → y), x - y ≤ -3 (y → x), x - z ≤ 10 (z → x), all
    // from the all-zero start: d(z) = 0, d(y) = -2, and d(x) = -5 by way of
    // y, the two hops beating the direct -0 + 10.  The two-hop distance is
    // what a relaxation of a relaxation produces.
    let mut graph = ConstraintGraph::new(true);
    let (tx, ty, tz) = (TermId::from(1u32), TermId::from(2u32), TermId::from(3u32));
    let origin = TermId::from(100u32);
    let (x, y, z) = (
        graph.get_or_create_var(tx),
        graph.get_or_create_var(ty),
        graph.get_or_create_var(tz),
    );
    graph.add_constraint(DiffConstraint::new_leq(
        y,
        z,
        Rational64::from_integer(-2),
        origin,
    ));
    graph.add_constraint(DiffConstraint::new_leq(
        x,
        y,
        Rational64::from_integer(-3),
        origin,
    ));
    graph.add_constraint(DiffConstraint::new_leq(
        x,
        z,
        Rational64::from_integer(10),
        origin,
    ));
    let mut spfa = Spfa::new();
    match spfa.run(&graph) {
        BellmanFordResult::Distances(d) => {
            assert_eq!(d[x.id() as usize], Some(Rational64::from_integer(-5)));
            assert_eq!(d[y.id() as usize], Some(Rational64::from_integer(-2)));
            assert_eq!(d[z.id() as usize], Some(Rational64::from_integer(0)));
        }
        BellmanFordResult::NegativeCycle(_) => panic!("z → y → x is the only way round"),
    }
}

/// A small linear congruential generator: the search below must give the same
/// graphs on every run, and the crate takes no random number dependency.
struct Lcg(u64);

impl Lcg {
    fn next_u32(&mut self) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (self.0 >> 33) as u32
    }

    fn below(&mut self, n: u32) -> u32 {
        self.next_u32() % n
    }

    /// A weight in `-span..=span`.
    fn weight(&mut self, span: i64) -> i64 {
        i64::from(self.below(u32::try_from(2 * span + 1).expect("a small span"))) - span
    }
}

/// The weight of a constraint of an integer graph, as the edge carries it.
fn edge_weight(c: &DiffConstraint) -> i64 {
    *c.effective_bound(true).numer()
}

/// Exact Bellman–Ford over the constraints (`x - y ≤ w` is the edge `y → x`):
/// the oracle for whether a graph holds a negative cycle.
fn has_negative_cycle(graph: &ConstraintGraph) -> bool {
    let n = graph.num_vars() as usize;
    let mut dist = vec![0i64; n];
    for _ in 0..n {
        let mut changed = false;
        for c in graph.constraints() {
            let (x, y) = (c.x.id() as usize, c.y.id() as usize);
            let w = edge_weight(c);
            if dist[y] + w < dist[x] {
                dist[x] = dist[y] + w;
                changed = true;
            }
        }
        if !changed {
            return false;
        }
    }
    for c in graph.constraints() {
        if dist[c.y.id() as usize] + edge_weight(c) < dist[c.x.id() as usize] {
            return true;
        }
    }
    false
}

/// Every walk the engine reports is a closed walk of negative weight, none is
/// reported on a consistent graph, none is missed on an inconsistent one, and
/// the distances it returns satisfy every constraint – over random graphs
/// with parallel and strict edges, through the relaxations of
/// `extend_distance`.  The one-edge fallback of `extract_negative_cycle` is
/// only sound while the detector never fires without a cycle; 2,000 rounds in
/// five families on the dev box found no such firing, and this keeps looking.
#[test]
fn a_reported_cycle_is_a_closed_negative_walk() {
    let mut rng = Lcg(0x9E37_79B9_7F4A_7C15);
    for round in 0..20_000u32 {
        let n = 2 + rng.below(8);
        let m = 1 + rng.below(3 * n);
        let mut graph = ConstraintGraph::new(true);
        let vars: Vec<DiffVar> = (0..n)
            .map(|i| graph.get_or_create_var(TermId::from(i)))
            .collect();
        for k in 0..m {
            let (x, y) = (vars[rng.below(n) as usize], vars[rng.below(n) as usize]);
            let bound = Rational64::from_integer(rng.weight(9));
            let origin = TermId::from(1_000 + k);
            let constraint = if rng.below(4) == 0 {
                DiffConstraint::new_lt(x, y, bound, origin)
            } else {
                DiffConstraint::new_leq(x, y, bound, origin)
            };
            graph.add_constraint(constraint);
        }

        let inconsistent = has_negative_cycle(&graph);
        let mut spfa = Spfa::new();
        match spfa.run(&graph) {
            BellmanFordResult::Distances(dists) => {
                assert!(
                    !inconsistent,
                    "round {round}: a negative cycle went unreported"
                );
                for c in graph.constraints() {
                    let (Some(dx), Some(dy)) = (dists[c.x.id() as usize], dists[c.y.id() as usize])
                    else {
                        panic!("round {round}: a node of the graph has no distance");
                    };
                    assert!(
                        dx <= dy + Rational64::from_integer(edge_weight(c)),
                        "round {round}: the distances violate {c:?}"
                    );
                }
            }
            BellmanFordResult::NegativeCycle(cycle) => {
                assert!(
                    inconsistent,
                    "round {round}: a cycle reported on a consistent graph: {:?}",
                    cycle.edges
                );
                let first = graph
                    .get_constraint(cycle.edges[0])
                    .expect("a live constraint");
                // The walk lists each edge by the node it enters, so edge i
                // leaves the node edge i + 1 enters, and the last returns to
                // the first.
                let mut enters = first.x;
                for &idx in &cycle.edges {
                    let c = graph.get_constraint(idx).expect("a live constraint");
                    assert_eq!(c.x, enters, "round {round}: the walk is not closed");
                    enters = c.y;
                }
                assert_eq!(enters, first.x, "round {round}: the walk does not return");
                assert!(
                    *cycle.total_weight.numer() < 0,
                    "round {round}: the walk does not weigh less than zero"
                );
            }
        }
    }
}
