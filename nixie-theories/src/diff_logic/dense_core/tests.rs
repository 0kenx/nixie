//! `tests`: tests for `dense_core`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn nodes(core: &mut DenseDlCore, count: usize) -> Vec<u32> {
    (0..count).map(|_| core.intern_node()).collect()
}

#[test]
fn intern_node_lays_out_matrix() {
    let mut c = DenseDlCore::new();
    let v = nodes(&mut c, 5);
    assert_eq!(c.num_nodes(), 5);
    // Diagonal 0 with SELF_EDGE; everything else unreachable.
    for (i, &x) in v.iter().enumerate() {
        for (j, &y) in v.iter().enumerate() {
            assert_eq!(c.distance(x, y), if i == j { Some(0) } else { None });
        }
    }
}

#[test]
fn intern_node_across_relayout() {
    // 17 nodes crosses the 4→8→16 capacity doublings.
    let mut c = DenseDlCore::new();
    let v = nodes(&mut c, 17);
    assert_eq!(c.num_nodes(), 17);
    for (i, &x) in v.iter().enumerate() {
        for (j, &y) in v.iter().enumerate() {
            assert_eq!(c.distance(x, y), if i == j { Some(0) } else { None });
        }
    }
    // A path over the relaid-out matrix still closes correctly.
    assert_eq!(c.assert_edge(0, 5, 3, 1, true), DlAssert::Ok);
    assert_eq!(c.assert_edge(5, 16, 2, 2, true), DlAssert::Ok);
    assert_eq!(c.distance(0, 16), Some(5));
}

#[test]
fn closure_two_edge_path() {
    // b−a ≤ 3, c−b ≤ 2  ⟹  c−a ≤ 5.
    let mut c = DenseDlCore::new();
    let v = nodes(&mut c, 3);
    let (a, b, cc) = (v[0], v[1], v[2]);
    assert_eq!(c.assert_edge(a, b, 3, 10, true), DlAssert::Ok);
    assert_eq!(c.assert_edge(b, cc, 2, 11, true), DlAssert::Ok);
    assert_eq!(c.distance(a, cc), Some(5));
    // Antecedents of (a,c) name both edges' atoms.  (The accessor was
    // renamed to `antecedents_scratch` and now borrows internal scratch
    // storage, so copy the slice out before sorting.)
    let mut ants = c.antecedents_scratch(a, cc).to_vec();
    ants.sort_unstable();
    assert_eq!(ants, vec![(10, true), (11, true)]);
}

#[test]
fn negative_cycle_conflict() {
    // x−y ≤ −1, y−z ≤ −1, z−x ≤ −1: cycle sum −3 < 0.
    let mut c = DenseDlCore::new();
    let v = nodes(&mut c, 3);
    let (x, y, z) = (v[0], v[1], v[2]);
    assert_eq!(c.assert_edge(y, x, -1, 1, true), DlAssert::Ok);
    assert_eq!(c.assert_edge(z, y, -1, 2, true), DlAssert::Ok);
    match c.assert_edge(x, z, -1, 3, true) {
        DlAssert::Conflict(reason) => {
            let mut keys: Vec<u32> = reason.iter().map(|r| r.0).collect();
            keys.sort_unstable();
            assert_eq!(keys, vec![1, 2, 3]);
        }
        r => panic!("expected conflict, got {r:?}"),
    }
    // After the conflict nothing was written; the state is as before.
    assert_eq!(c.distance(x, z), None);
}

#[test]
fn immediate_self_conflict() {
    // x − x ≤ −1 asserted directly: reverse distance is the diagonal 0,
    // −0 > −1 holds → conflict naming the atom itself.
    let mut c = DenseDlCore::new();
    let v = nodes(&mut c, 1);
    let x = v[0];
    assert_eq!(
        c.assert_edge(x, x, -1, 7, true),
        DlAssert::Conflict(vec![(7, true)])
    );
    // x − x ≤ 0 is fine (does not improve the diagonal).
    assert_eq!(c.assert_edge(x, x, 0, 8, true), DlAssert::Ok);
}

#[test]
fn propagation_entails_true_and_false() {
    // Chain a→b(3)→cc(2): the closure derives d(a,cc) = 5, entailing the
    // watching atom `cc − a ≤ 5` TRUE with both edges as its reason.
    let mut c = DenseDlCore::new();
    let v = nodes(&mut c, 3);
    let (a, b, cc) = (v[0], v[1], v[2]);
    c.intern_atom(100, a, cc, 5, false); // cc − a ≤ 5
    c.intern_atom(101, b, a, 0, false); // a − b ≤ 0
    assert_eq!(c.assert_edge(a, b, 3, 10, true), DlAssert::Ok);
    // The single edge does not yet reach cc: no propagation.
    assert!(c.take_propagations().is_empty());
    assert_eq!(c.assert_edge(b, cc, 2, 11, true), DlAssert::Ok);
    let props = c.take_propagations();
    // d(a,cc) = 5 ≤ 5 → atom 100 true, reason names both edges.
    assert!(props.iter().any(|p| p.key == 100 && p.pol), "{props:?}");
    let p100 = props
        .iter()
        .find(|p| p.key == 100)
        .unwrap_or(&props[0])
        .clone();
    let mut reason = p100.reason.clone();
    reason.sort_unstable();
    assert_eq!(reason, vec![(10, true), (11, true)]);

    // Now assert a→b(−1): a − b ≤ −1, so −d(a,b) = 1 > 0 and the
    // watching atom `a − b ≤ 0` is entailed FALSE.
    assert_eq!(c.assert_edge(a, b, -1, 12, true), DlAssert::Ok);
    let props = c.take_propagations();
    assert!(props.iter().any(|p| p.key == 101 && !p.pol), "{props:?}");
}

#[test]
fn push_pop_restores_cells() {
    let mut c = DenseDlCore::new();
    let v = nodes(&mut c, 2);
    let (a, b) = (v[0], v[1]);
    assert_eq!(c.assert_edge(a, b, 3, 1, true), DlAssert::Ok);
    assert_eq!(c.distance(a, b), Some(3));
    c.push();
    assert_eq!(c.assert_edge(a, b, 1, 2, true), DlAssert::Ok);
    assert_eq!(c.distance(a, b), Some(1));
    c.pop();
    assert_eq!(c.distance(a, b), Some(3));
    // Re-assert the tighter edge after the pop: accepted again.
    assert_eq!(c.assert_edge(a, b, 1, 2, true), DlAssert::Ok);
    assert_eq!(c.distance(a, b), Some(1));
}

#[test]
fn pop_clears_pending_propagations() {
    let mut c = DenseDlCore::new();
    let v = nodes(&mut c, 3);
    let (a, b, cc) = (v[0], v[1], v[2]);
    c.intern_atom(100, a, cc, 5, false);
    c.push();
    assert_eq!(c.assert_edge(a, b, 3, 10, true), DlAssert::Ok);
    assert_eq!(c.assert_edge(b, cc, 2, 11, true), DlAssert::Ok);
    assert!(!c.take_propagations().is_empty());
    c.pop();
    // Edges gone; re-asserting at base scope is accepted and the queue
    // starts empty.
    assert_eq!(c.assert_edge(a, b, 3, 10, true), DlAssert::Ok);
}

#[test]
fn model_values_satisfy_edges() {
    // A chain a→b(3)→c(2), plus b→a(0).  value() must satisfy every
    // asserted edge: value(dst) − value(src) ≤ w.
    let mut c = DenseDlCore::new();
    let v = nodes(&mut c, 3);
    let (a, b, cc) = (v[0], v[1], v[2]);
    c.assert_edge(a, b, 3, 1, true);
    c.assert_edge(b, cc, 2, 2, true);
    c.assert_edge(b, a, 0, 3, true);
    let (va, vb, vc) = (c.value(a), c.value(b), c.value(cc));
    assert!(vb - va <= 3, "vb−va = {} ≤ 3", vb - va);
    assert!(vc - vb <= 2);
    assert!(va - vb <= 0);
}

#[test]
fn equality_atom_propagates_only_when_both_directions() {
    // a − b ≤ 0 asserted; the eq atom `a = b` must NOT propagate yet
    // (the reverse bound b − a ≤ 0 is missing).
    let mut c = DenseDlCore::new();
    let v = nodes(&mut c, 2);
    let (a, b) = (v[0], v[1]);
    c.intern_atom(50, b, a, 0, true); // a = b, watch reads a − b ≤ 0
    assert_eq!(c.assert_edge(b, a, 0, 10, true), DlAssert::Ok);
    assert!(c.take_propagations().is_empty());
    // Reverse direction closes the equality: d(a,b) = 0 ≤ 0 too, so the
    // improved cell fires the watch with both bounds in reach.
    assert_eq!(c.assert_edge(a, b, 0, 11, true), DlAssert::Ok);
    let props = c.take_propagations();
    assert!(props.iter().any(|p| p.key == 50 && p.pol), "{props:?}");
}

#[test]
fn zero_weight_cycle_is_consistent() {
    let mut c = DenseDlCore::new();
    let v = nodes(&mut c, 2);
    let (a, b) = (v[0], v[1]);
    assert_eq!(c.assert_edge(a, b, 0, 1, true), DlAssert::Ok);
    assert_eq!(c.assert_edge(b, a, 0, 2, true), DlAssert::Ok);
    assert_eq!(c.distance(a, b), Some(0));
    assert!(c.is_consistent());
}

/// Randomised differential test against a Floyd–Warshall reference:
/// after every assert the closure must equal the reference closure, and
/// conflicts must coincide.
#[test]
fn differential_against_floyd_warshall() {
    let mut seed = 0x5eed_1234_u64;
    let mut rng = || {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        seed
    };
    const INF: i64 = i64::MAX / 2;
    for trial in 0..60 {
        let n = 3 + (rng() % 5) as usize;
        let mut core = DenseDlCore::new();
        let v: Vec<u32> = (0..n).map(|_| core.intern_node()).collect();
        // Reference closure.
        let mut d = vec![vec![INF; n]; n];
        for (i, row) in d.iter_mut().enumerate() {
            row[i] = 0;
        }
        for step in 0..40 {
            let si = (rng() % n as u64) as usize;
            let ti = (rng() % n as u64) as usize;
            let w = (rng() % 21) as i64 - 10;
            let (s, t) = (v[si], v[ti]);
            // Reference: add edge si→ti, recompute closure exactly.
            let mut d2 = d.clone();
            for y in 0..n {
                for x in 0..n {
                    // Skip unreachable endpoints: INF-saturated sums can
                    // land below INF and masquerade as real distances.
                    if d[y][si] >= INF || d[ti][x] >= INF {
                        continue;
                    }
                    let via = d[y][si].saturating_add(w).saturating_add(d[ti][x]);
                    if via < d2[y][x] {
                        d2[y][x] = via;
                    }
                }
            }
            // Detect negative diagonal (cycle) the same way the core
            // must: the assert conflicts.
            let conflict = (0..n).any(|i| d2[i][i] < 0);
            let outcome = core.assert_edge(s, t, w, step as u32, true);
            if conflict {
                assert!(
                    matches!(outcome, DlAssert::Conflict(_)),
                    "trial {trial} step {step}: expected conflict (w={w} {si}->{ti})"
                );
                break;
            }
            assert_eq!(outcome, DlAssert::Ok);
            d = d2;
            for y in 0..n {
                for x in 0..n {
                    let got = core.distance(v[y], v[x]);
                    let want = d[y][x] < INF;
                    assert_eq!(
                        got,
                        want.then_some(d[y][x]),
                        "trial {trial} step {step}: d({y},{x})"
                    );
                }
            }
        }
    }
}
