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
    // The seeded run's own closure is `a_seeded_run_explains_its_cycle_from_its_own_forest`
    // below; here the multi-source labels it starts from are pinned on one
    // edge: both endpoints at 0, the edge too loose to lower either.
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

/// Exact Bellman–Ford over edges `(x, y, w)`, the constraint `x - y ≤ w`
/// being the edge `y → x` on `n` nodes: the oracle for whether they hold a
/// negative cycle.
fn negative_cycle_in(n: usize, edges: &[(usize, usize, i64)]) -> bool {
    let mut dist = vec![0i64; n];
    for _ in 0..n {
        let mut changed = false;
        for &(x, y, w) in edges {
            if dist[y] + w < dist[x] {
                dist[x] = dist[y] + w;
                changed = true;
            }
        }
        if !changed {
            return false;
        }
    }
    edges.iter().any(|&(x, y, w)| dist[y] + w < dist[x])
}

/// Whether a graph holds a negative cycle, by the oracle.
fn has_negative_cycle(graph: &ConstraintGraph) -> bool {
    let edges: Vec<_> = graph
        .constraints()
        .iter()
        .map(|c| (c.x.id() as usize, c.y.id() as usize, edge_weight(c)))
        .collect();
    negative_cycle_in(graph.num_vars() as usize, &edges)
}

/// The labels satisfy every constraint of the graph: a feasible potential.
fn labels_are_feasible(graph: &ConstraintGraph, distances: &[Option<Rational64>]) -> bool {
    graph.constraints().iter().all(|c| {
        let (Some(dx), Some(dy)) = (distances[c.x.id() as usize], distances[c.y.id() as usize])
        else {
            return false;
        };
        dx <= dy + Rational64::from_integer(edge_weight(c))
    })
}

/// A random integer graph with parallel and strict edges: 2 to 9 nodes, up
/// to `3n − 1` constraints of weight in −9..=9, one origin each.
fn random_graph(rng: &mut Lcg) -> ConstraintGraph {
    let n = 2 + rng.below(8);
    let mut graph = ConstraintGraph::new(true);
    let vars: Vec<DiffVar> = (0..n)
        .map(|i| graph.get_or_create_var(TermId::from(i)))
        .collect();
    let m = rng.below(3 * n);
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
    graph
}

/// The walk `edges` – each edge listed by the node it enters, so edge i
/// leaves the node edge i + 1 enters, and the last returns to the first – is
/// closed, weighs less than zero, and `weight` is its weight.
fn assert_closed_negative_walk(
    graph: &ConstraintGraph,
    edges: &[usize],
    weight: &Rational64,
    round: u32,
) {
    let [first, ..] = edges else {
        panic!("round {round}: a cycle with no edge");
    };
    let first = graph.get_constraint(*first).expect("a live constraint");
    let mut enters = first.x;
    let mut total = Rational64::from_integer(0);
    for &idx in edges {
        let c = graph.get_constraint(idx).expect("a live constraint");
        assert_eq!(c.x, enters, "round {round}: the walk is not closed");
        total += c.effective_bound(true);
        enters = c.y;
    }
    assert_eq!(enters, first.x, "round {round}: the walk does not return");
    assert!(
        *total.numer() < 0,
        "round {round}: the walk does not weigh less than zero"
    );
    assert_eq!(
        total, *weight,
        "round {round}: the reported weight is not the walk's"
    );
}

/// Every walk the engines report is a closed walk of negative weight, none is
/// reported on a consistent graph, none is missed on an inconsistent one, and
/// the distances they return satisfy every constraint – over random graphs
/// with parallel and strict edges, through the relaxations of
/// `extend_distance`, on both engines.  The engines weigh every walk before
/// they return it; this keeps weighing it.  And a consistent graph never
/// reaches the repair: the repair is a detection's fallback, not a second
/// pass over every consistent graph.
#[test]
fn a_reported_cycle_is_a_closed_negative_walk() {
    let mut rng = Lcg(0x9E37_79B9_7F4A_7C15);
    let mut reported = 0;
    for round in 0..20_000u32 {
        let graph = random_graph(&mut rng);
        let inconsistent = has_negative_cycle(&graph);
        let (mut spfa, mut bf) = (Spfa::new(), BellmanFord::new());

        for (name, result, repairs) in [
            ("SPFA", spfa.run(&graph), &spfa.repairs),
            ("Bellman–Ford", bf.run(&graph), &bf.repairs),
        ] {
            if !inconsistent {
                assert_eq!(
                    *repairs, 0,
                    "round {round}: {name}: a consistent graph reached the repair"
                );
            }
            match result {
                BellmanFordResult::Distances(dists) => {
                    assert!(
                        !inconsistent,
                        "round {round}: {name}: a negative cycle went unreported"
                    );
                    for c in graph.constraints() {
                        let (Some(dx), Some(dy)) =
                            (dists[c.x.id() as usize], dists[c.y.id() as usize])
                        else {
                            panic!("round {round}: {name}: a node of the graph has no distance");
                        };
                        assert!(
                            dx <= dy + Rational64::from_integer(edge_weight(c)),
                            "round {round}: {name}: the distances violate {c:?}"
                        );
                    }
                }
                BellmanFordResult::NegativeCycle(cycle) => {
                    assert!(
                        inconsistent,
                        "round {round}: {name}: a cycle reported on a consistent graph: {:?}",
                        cycle.edges
                    );
                    assert_closed_negative_walk(&graph, &cycle.edges, &cycle.total_weight, round);
                    reported += 1;
                }
            }
        }
    }
    assert!(reported > 0, "the search never reached a cycle");
}

/// The seeded path of the incremental engine, the one every added edge of a
/// search takes: a graph without a negative cycle, the multi-source labels a
/// full run leaves on it, one more edge, and a seeded run from that edge's
/// source.  The run flags a node exactly when the edge closed a cycle, the
/// labels it leaves are a potential when it flags none, and the forest it
/// built closes a negative walk above the node it flags – every time, which
/// is what lets the engine explain from that forest and skip the full run.
#[test]
fn a_seeded_run_explains_its_cycle_from_its_own_forest() {
    let mut rng = Lcg(0xD1B5_4A32_D192_ED03);
    let (mut cycles, mut absorbed) = (0, 0);
    for round in 0..40_000u32 {
        let mut graph = random_graph(&mut rng);
        if has_negative_cycle(&graph) {
            continue;
        }
        let mut spfa = Spfa::new();
        let BellmanFordResult::Distances(mut distances) = spfa.run(&graph) else {
            panic!("round {round}: a consistent graph reported a cycle");
        };
        // The new edge: `x − y ≤ w` over two nodes of the graph.
        let n = graph.num_vars();
        let (x, y) = (DiffVar::new(rng.below(n)), DiffVar::new(rng.below(n)));
        let bound = Rational64::from_integer(rng.weight(9));
        let strict = rng.below(4) == 0;
        let origin = TermId::from(7);
        graph.add_constraint(if strict {
            DiffConstraint::new_lt(x, y, bound, origin)
        } else {
            DiffConstraint::new_leq(x, y, bound, origin)
        });
        let inconsistent = has_negative_cycle(&graph);

        let flagged = spfa.seed_from(&graph, &mut distances, y);
        if !inconsistent {
            assert!(
                flagged.is_none(),
                "round {round}: a seeded run flagged a node on a consistent graph"
            );
            assert!(
                labels_are_feasible(&graph, &distances),
                "round {round}: the labels a seeded run leaves are no potential"
            );
            absorbed += 1;
            continue;
        }
        let flagged = flagged.unwrap_or_else(|| {
            panic!("round {round}: a cycle through the new edge went unflagged")
        });
        let cycle = spfa
            .parent_cycle(&graph, flagged)
            .unwrap_or_else(|| panic!("round {round}: the seeded forest closed no negative walk"));
        assert_closed_negative_walk(&graph, &cycle.edges, &cycle.total_weight, round);
        // The new edge is on the walk: a cycle the edge closed passes through it.
        assert!(
            cycle.edges.contains(
                &graph
                    .num_constraints()
                    .checked_sub(1)
                    .expect("one edge added")
            ),
            "round {round}: the walk does not run through the new edge"
        );
        cycles += 1;
    }
    assert!(
        cycles > 0 && absorbed > 0,
        "the search never took one of the two outcomes"
    );
}

/// The full run's two ways to a cycle.  The SPFA core of the multi-source
/// run flags a node exactly when the graph holds a negative cycle; the forest
/// it built closes a negative walk above that node or it does not, and when
/// it does not the repair does – `|V|` more rounds over every edge, then the
/// loop of the edge that still relaxes.  Both walks are weighed, and the
/// repair alone is weighed from labels that are no potential at all.
#[test]
fn a_full_run_explains_from_its_forest_or_the_repair_does() {
    let mut rng = Lcg(0x2545_F491_4F6C_DD1D);
    let (mut from_forest, mut from_repair) = (0, 0);
    for round in 0..20_000u32 {
        let graph = random_graph(&mut rng);
        let inconsistent = has_negative_cycle(&graph);
        let n = graph.num_vars() as usize;
        let mut spfa = Spfa::new();
        // The state `Spfa::run` seeds: every node at 0, every node queued.
        spfa.distances = vec![Some(Rational64::from_integer(0)); n];
        spfa.parent_edge = vec![None; n];
        spfa.in_queue = vec![false; n];
        spfa.count = vec![0; n];
        spfa.queue.clear();
        for i in 0..n {
            spfa.queue.push_back(DiffVar::new(i as u32));
            spfa.in_queue[i] = true;
            spfa.count[i] = 1;
        }
        let Some(flagged) = spfa.spfa_loop(&graph, n) else {
            assert!(
                !inconsistent,
                "round {round}: a negative cycle went unflagged"
            );
            assert!(
                labels_are_feasible(&graph, &spfa.distances),
                "round {round}: the labels of a finished run are no potential"
            );
            continue;
        };
        assert!(
            inconsistent,
            "round {round}: a node flagged on a consistent graph"
        );
        if let Some(cycle) = spfa.parent_cycle(&graph, flagged) {
            assert_closed_negative_walk(&graph, &cycle.edges, &cycle.total_weight, round);
            from_forest += 1;
            continue;
        }
        let cycle = repair_cycle(&mut spfa.distances, &mut spfa.parent_edge, &graph)
            .unwrap_or_else(|| {
                panic!("round {round}: the repair closed no loop on a graph that holds a cycle")
            });
        assert_closed_negative_walk(&graph, &cycle.edges, &cycle.total_weight, round);
        from_repair += 1;
    }
    assert!(
        from_forest > 0,
        "no full run ever explained from its forest"
    );
    // Whether the search met a full run whose forest could not explain is
    // read, not assumed: over 20,000 random graphs it never did, and the
    // repair is covered on its own, from labels that are no potential, in
    // `the_repair_closes_a_loop_whatever_the_labels`.
    let _ = from_repair;
}

/// The repair closes a negative walk from labels that are no potential and
/// no run behind them – random labels, no parent edges – on every graph that
/// holds a negative cycle, and reports none on a consistent graph, where the
/// labels it leaves are a feasible potential.
#[test]
fn the_repair_closes_a_loop_whatever_the_labels() {
    let mut rng = Lcg(0x9E37_79B9_7F4A_7C15 ^ 0xD1B5_4A32);
    let (mut repaired, mut consistent) = (0, 0);
    for round in 0..20_000u32 {
        let graph = random_graph(&mut rng);
        let n = graph.num_vars() as usize;
        let mut distances: Vec<Option<Rational64>> = (0..n)
            .map(|_| Some(Rational64::from_integer(rng.weight(9))))
            .collect();
        let mut parent_edge = vec![None; n];
        match repair_cycle(&mut distances, &mut parent_edge, &graph) {
            Some(cycle) => {
                assert!(
                    has_negative_cycle(&graph),
                    "round {round}: the repair closed a walk on a consistent graph"
                );
                assert_closed_negative_walk(&graph, &cycle.edges, &cycle.total_weight, round);
                repaired += 1;
            }
            None => {
                assert!(
                    !has_negative_cycle(&graph),
                    "round {round}: a negative cycle the repair left unexplained"
                );
                assert!(
                    labels_are_feasible(&graph, &distances),
                    "round {round}: the repair left labels that are no potential"
                );
                consistent += 1;
            }
        }
    }
    assert!(
        repaired > 0 && consistent > 0,
        "the search never took one of the two outcomes"
    );
}

// ======== the incremental solver, from the outside ========

use crate::diff_logic::DiffLogicResult;
use crate::diff_logic::DiffLogicSolver;

/// One constraint the solver was fed, as the walk needs it: its origin, the
/// two variables, and the weight of its edge over the integers.
type Fed = (TermId, TermId, TermId, i64);

/// The constraints fed so far hold a negative cycle: the oracle over the log.
fn fed_inconsistent(fed: &[Fed]) -> bool {
    negative_cycle_in(
        6,
        &fed.iter()
            .map(|&(_, x, y, w)| (x.raw() as usize, y.raw() as usize, w))
            .collect::<Vec<_>>(),
    )
}

/// The conflict names a closed walk of live constraints of negative weight.
fn assert_conflict_is_a_closed_negative_walk(
    fed: &[Fed],
    conflict: &[TermId],
    round: u32,
    step: u32,
) {
    assert!(
        !conflict.is_empty(),
        "round {round} step {step}: a conflict that names no constraint"
    );
    let by_origin = |o: &TermId| {
        fed.iter()
            .find(|f| f.0 == *o)
            .unwrap_or_else(|| panic!("round {round} step {step}: the conflict names a constraint that is not live: {conflict:?}"))
    };
    let first = by_origin(&conflict[0]);
    let mut enters = first.1;
    let mut total = 0i64;
    for o in conflict {
        let c = by_origin(o);
        assert_eq!(
            c.1, enters,
            "round {round} step {step}: the walk is not closed: {conflict:?}"
        );
        total += c.3;
        enters = c.2;
    }
    assert_eq!(
        enters, first.1,
        "round {round} step {step}: the walk does not return: {conflict:?}"
    );
    assert!(
        total < 0,
        "round {round} step {step}: the walk does not weigh less than zero: {conflict:?}"
    );
}

/// The incremental solver as a search drives it – `add_leq_check` and
/// `add_lt_check` under pushes and pops, every added edge through the seeded
/// path, a stale label set after every pop and conflict through a full run –
/// conflicts exactly when the live constraints hold a negative cycle, and
/// every conflict it returns names a closed walk of live constraints of
/// negative weight: the self-conflict of a negative self-loop included, which
/// is a walk of one edge.  A conflict is answered as the search answers it,
/// with a backtrack to the mark below, so the solver's graph and the log stay
/// the same set: an immediate self-conflict never enters the graph, and a
/// conflict the seeded run or a full run found goes with its level.
#[test]
fn every_conflict_of_the_incremental_solver_is_a_closed_negative_walk() {
    let mut rng = Lcg(0x94D0_49BB_1331_4EBF);
    let (mut conflicts, mut through_a_full_run) = (0, 0);
    let mut backtracked = 0;
    for round in 0..3_000u32 {
        let n = 2 + rng.below(5);
        let vars: Vec<TermId> = (0..n).map(TermId::from).collect();
        let mut s = DiffLogicSolver::new(true);
        // The live set is consistent at every mark, and at the end unless the round died at level 0.
        let mut fed: Vec<Fed> = Vec::new();
        let mut marks: Vec<usize> = Vec::new();
        let mut dead = false;
        let steps = 1 + rng.below(40);
        for step in 0..steps {
            match rng.below(8) {
                0 | 1 => {
                    s.push();
                    marks.push(fed.len());
                }
                2 => {
                    if let Some(mark) = marks.pop() {
                        s.pop(1);
                        fed.truncate(mark);
                    }
                }
                _ => {
                    let (x, y) = (vars[rng.below(n) as usize], vars[rng.below(n) as usize]);
                    let strict = rng.below(4) == 0;
                    let w = rng.weight(9);
                    let origin = TermId::from(1_000 + step);
                    let checks_before = s.stats().checks;
                    let result = if strict {
                        s.add_lt_check(x, y, Rational64::from_integer(w), origin)
                    } else {
                        s.add_leq_check(x, y, Rational64::from_integer(w), origin)
                    };
                    let mut trial = fed.clone();
                    trial.push((origin, x, y, if strict { w - 1 } else { w }));
                    let inconsistent = fed_inconsistent(&trial);
                    match result {
                        DiffLogicResult::Conflict(conflict) => {
                            assert!(
                                inconsistent,
                                "round {round} step {step}: a conflict on a consistent set: {conflict:?}"
                            );
                            assert_conflict_is_a_closed_negative_walk(
                                &trial, &conflict, round, step,
                            );
                            conflicts += 1;
                            through_a_full_run += usize::from(s.stats().checks > checks_before);
                            match marks.pop() {
                                Some(mark) => {
                                    s.pop(1);
                                    fed.truncate(mark);
                                    backtracked += 1;
                                }
                                None => {
                                    dead = true;
                                    break;
                                }
                            }
                        }
                        DiffLogicResult::Ok => {
                            assert!(
                                !inconsistent,
                                "round {round} step {step}: an inconsistent set went unnoticed: {trial:?}"
                            );
                            fed = trial;
                        }
                        DiffLogicResult::Propagation { .. } => {
                            panic!("round {round} step {step}: a propagation from a check")
                        }
                    }
                }
            }
        }
        if dead {
            continue;
        }
        // A full run on the surviving set, as the final check does it: consistent, and it says so.
        match s.check() {
            DiffLogicResult::Conflict(conflict) => panic!(
                "round {round}: a conflict on a consistent set at the final check: {conflict:?} / {fed:?}"
            ),
            DiffLogicResult::Ok => {}
            DiffLogicResult::Propagation { .. } => {
                panic!("round {round}: a propagation from a check")
            }
        }
    }
    assert!(
        conflicts > 0 && through_a_full_run > 0 && backtracked > 0,
        "the search never took one of the three outcomes"
    );
}
