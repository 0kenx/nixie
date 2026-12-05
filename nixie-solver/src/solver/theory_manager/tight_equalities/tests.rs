use super::*;

fn term(i: usize) -> TermId {
    TermId::new(i as u32)
}

/// `x_i − x_{i+1} ≤ 0` for `i < n`, closing the cycle with `close`.
fn cycle_edges(n: usize, close: bool) -> Vec<TightEdge> {
    let mut edges = Vec::new();
    for i in 0..n - 1 {
        edges.push(TightEdge {
            x: term(i),
            y: term(i + 1),
            bound: Rational64::from_integer(0),
            reason: term(1000 + i),
        });
    }
    if close {
        edges.push(TightEdge {
            x: term(n - 1),
            y: term(0),
            bound: Rational64::from_integer(0),
            reason: term(1000 + n - 1),
        });
    }
    edges
}

#[test]
fn a_tight_cycle_proves_every_pair_equal_with_two_paths() {
    let edges = cycle_edges(6, true);
    let mut g = TightGraph::build(&edges, |_| Some(Rational64::from_integer(0)));
    assert_eq!(g.node_count(), 6);
    assert_eq!(g.edge_count(), 6);
    for i in 0..6 {
        for j in 0..6 {
            let reason = g
                .equal_reason(term(i), term(j))
                .unwrap_or_else(|| panic!("{i} = {j} is proved by the cycle"));
            // x →* root →* y: a path each way, never more edges than the
            // cycle holds.
            assert!(reason.len() <= 6, "{i} = {j}: {:?}", reason);
            // Every atom in the explanation is one of the cycle's.
            assert!(
                reason
                    .iter()
                    .all(|r| (1000..1006).contains(&(r.raw() as usize)))
            );
        }
    }
}

#[test]
fn the_explanation_names_the_cycle_s_own_atoms_both_ways() {
    // Replay: every atom of the explanation stands for one of the cycle's
    // inequalities, and the route back from 5 to 2 runs through the
    // closing edge – so the explanation gives x₂ ≤ … ≤ x₅ and x₅ ≤ … ≤ x₂.
    let edges = cycle_edges(8, true);
    let mut g = TightGraph::build(&edges, |_| Some(Rational64::from_integer(0)));
    let reason = g.equal_reason(term(2), term(5)).unwrap();
    for r in &reason {
        let edge = edges
            .iter()
            .find(|e| e.reason == *r)
            .expect("an atom of the cycle");
        assert_eq!(edge.bound, Rational64::from_integer(0));
    }
    assert!(
        reason.contains(&term(1007)),
        "the route from the root runs through the closing edge"
    );
    // Sorted and deduplicated.
    assert!(reason.windows(2).all(|w| w[0] < w[1]));
    // Replay against the original inequalities: the atoms alone must give
    // a path 2 → 5 and a path 5 → 2 (x₅ − x₂ ≤ 0 and x₂ − x₅ ≤ 0).
    let mut reach: Vec<(bool, bool)> = vec![(false, false); 8];
    reach[2] = (true, false);
    reach[5] = (reach[5].0, true);
    loop {
        let mut changed = false;
        for r in &reason {
            let e = edges.iter().find(|e| e.reason == *r).unwrap();
            let (x, y) = (e.x.raw() as usize, e.y.raw() as usize);
            // y → x: x − y ≤ 0
            if reach[y].0 && !reach[x].0 {
                reach[x].0 = true;
                changed = true;
            }
            // x → y: y − x ≤ 0
            if reach[x].1 && !reach[y].1 {
                reach[y].1 = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    assert!(reach[5].0, "the atoms give x₂ ≤ x₅ along a path");
    assert!(reach[2].1, "the atoms give x₅ ≤ x₂ along a path");
}

#[test]
fn a_one_way_chain_proves_nothing_even_at_equal_potentials() {
    // x_0 ≤ x_1 ≤ … ≤ x_5 at the all-zero point: every edge is tight, no
    // vertex reaches another back – the model's equality is accidental.
    let edges = cycle_edges(6, false);
    let mut g = TightGraph::build(&edges, |_| Some(Rational64::from_integer(0)));
    assert_eq!(g.edge_count(), 5, "every edge is tight");
    for i in 0..6 {
        for j in 0..6 {
            assert_eq!(
                g.equal_reason(term(i), term(j)),
                if i == j { Some(Vec::new()) } else { None },
                "{i}, {j}"
            );
        }
    }
}

#[test]
fn a_tight_cycle_with_a_nonzero_offset_is_a_fixed_difference_not_an_equality() {
    // x_0 − x_1 ≤ 1 and x_1 − x_0 ≤ −1: tight at p(0) = 1, p(1) = 0, one
    // component, and x_0 − x_1 = 1 is forced – not an equality.
    let edges = [
        TightEdge {
            x: term(0),
            y: term(1),
            bound: Rational64::from_integer(1),
            reason: term(10),
        },
        TightEdge {
            x: term(1),
            y: term(0),
            bound: Rational64::from_integer(-1),
            reason: term(11),
        },
    ];
    let point = |t: TermId| Some(Rational64::from_integer(1 - i64::from(t.raw())));
    let mut g = TightGraph::build(&edges, point);
    assert_eq!(g.edge_count(), 2, "both edges are tight at the point");
    assert_eq!(g.equal_reason(term(0), term(1)), None);
    assert_eq!(g.equal_reason(term(1), term(0)), None);
}

#[test]
fn equal_potentials_in_disconnected_components_justify_no_merge() {
    // Two separate tight cycles at the same potential: a member of one is
    // never proved equal to a member of the other.
    let mut edges = cycle_edges(3, true);
    for e in cycle_edges(3, true) {
        edges.push(TightEdge {
            x: term(e.x.raw() as usize + 10),
            y: term(e.y.raw() as usize + 10),
            bound: e.bound,
            reason: term(e.reason.raw() as usize + 10),
        });
    }
    let mut g = TightGraph::build(&edges, |_| Some(Rational64::from_integer(0)));
    assert!(g.equal_reason(term(0), term(1)).is_some());
    assert!(g.equal_reason(term(10), term(12)).is_some());
    for i in 0..3 {
        for j in 10..13 {
            assert_eq!(g.equal_reason(term(i), term(j)), None, "{i}, {j}");
        }
    }
}

#[test]
fn an_edge_that_is_not_tight_at_the_point_is_not_in_the_graph() {
    // The cycle of `x_i − x_{i+1} ≤ 0` at p(i) = i: every edge has slack.
    let edges = cycle_edges(3, true);
    let point = |t: TermId| Some(Rational64::from_integer(i64::from(t.raw())));
    let mut g = TightGraph::build(&edges, point);
    assert_eq!(g.edge_count(), 0);
    assert_eq!(g.equal_reason(term(0), term(1)), None);
}

#[test]
fn a_term_without_a_value_or_off_the_graph_proves_nothing() {
    let edges = cycle_edges(3, true);
    let mut g = TightGraph::build(&edges, |t| {
        (t.raw() < 2).then(|| Rational64::from_integer(0))
    });
    assert_eq!(g.equal_reason(term(7), term(0)), None, "off the graph");
    // x_2 has no value: its edges are dropped, and the remaining edge
    // 0 → 1 is one-way.
    assert_eq!(g.equal_reason(term(0), term(2)), None);
    assert_eq!(g.equal_reason(term(0), term(1)), None);
}

#[test]
fn a_long_cycle_is_linear_in_its_edges() {
    // Two thousand edges, every pair queried along the root's trees: the
    // explanation of the farthest pair is two paths of a thousand edges.
    let n = 2000;
    let edges = cycle_edges(n, true);
    let mut g = TightGraph::build(&edges, |_| Some(Rational64::from_integer(0)));
    let reason = g.equal_reason(term(0), term(n / 2)).unwrap();
    // The first query's `x` is the root: nothing to climb on the way there,
    // half the cycle coming down.
    assert_eq!(reason.len(), n / 2);
    let reason = g.equal_reason(term(n / 4), term(3 * n / 4)).unwrap();
    assert_eq!(reason.len(), n / 2, "a quarter up, a quarter down");
}
