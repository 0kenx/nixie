//! `tests`: tests for `proof`, kept in a file of their own so the
//! production module holds no test code (issue #64).

#![allow(
    clippy::unwrap_used,
    reason = "test code: a failed expectation is the failure being reported"
)]
use super::*;
use nixie_core::ast::TermManager;

/// Pack a membership bitmap for a test witness (mirrors the
/// propagator's emission-side packer).
fn proof_test_bits(vertices: usize, members: &[u32]) -> Arc<[u64]> {
    let mut bits = vec![0u64; vertices.div_ceil(64)];
    for &v in members {
        bits[v as usize / 64] |= 1 << (v % 64);
    }
    bits.into()
}

/// Triangle 0→1→2→0 plus chord 0→2; reach (0,2), (0,0); acyclic.
fn triangle(tm: &mut TermManager) -> (GraphStatement, Vec<TermId>, Vec<TermId>, TermId) {
    let edges = ["e01", "e12", "e20", "e02"]
        .iter()
        .map(|n| tm.mk_var(n, tm.sorts.bool_sort))
        .collect::<Vec<_>>();
    let negations: Vec<TermId> = edges.iter().map(|&a| tm.mk_not(a)).collect();
    let reach01 = tm.mk_var("r01", tm.sorts.bool_sort);
    let reach00 = tm.mk_var("r00", tm.sorts.bool_sort);
    let acyclic = tm.mk_var("acy", tm.sorts.bool_sort);
    let edge_list: Arc<[(u32, u32, TermId, TermId)]> = [
        (0, 1, edges[0], negations[0]),
        (1, 2, edges[1], negations[1]),
        (2, 0, edges[2], negations[2]),
        (0, 2, edges[3], negations[3]),
    ]
    .into();
    let reach_list: Arc<[(u32, u32, TermId, TermId)]> = [
        (0, 2, reach01, tm.mk_not(reach01)),
        (0, 0, reach00, tm.mk_not(reach00)),
    ]
    .into();
    let statement = GraphStatement::new(
        3,
        edge_list,
        reach_list,
        Some((acyclic, tm.mk_not(acyclic))),
        tm.mk_bool(false),
    );
    (statement, edges, vec![reach01, reach00], acyclic)
}

#[test]
fn path_lemmas_check_exactly() {
    let mut tm = TermManager::new();
    let (statement, edges, reach, _) = triangle(&mut tm);
    // Premises make 0→1 and 1→2 present: reach(0,2) follows.
    assert!(
        statement
            .check_lemma(reach[0], &[edges[0], edges[1]])
            .is_ok()
    );
    // Missing the second edge: not justified.
    assert!(statement.check_lemma(reach[0], &[edges[0]]).is_err());
    // A foreign premise is harmless weakening.
    let foreign = tm.mk_var("zzz", tm.sorts.bool_sort);
    assert!(
        statement
            .check_lemma(reach[0], &[edges[0], edges[1], foreign])
            .is_ok()
    );
    // The direct chord alone also suffices.
    assert!(statement.check_lemma(reach[0], &[edges[3]]).is_ok());
}

#[test]
fn cut_lemmas_check_exactly() {
    let mut tm = TermManager::new();
    let (statement, edges, reach, _) = triangle(&mut tm);
    let not_reach02 = tm.mk_not(reach[0]);
    // Refuting 0→1 and 0→2 cuts every path from 0 to 2.
    assert!(
        statement
            .check_lemma(not_reach02, &[tm.mk_not(edges[0]), tm.mk_not(edges[3])])
            .is_ok()
    );
    // Refuting only 0→1 leaves the chord: the cut is crossed.
    assert!(
        statement
            .check_lemma(not_reach02, &[tm.mk_not(edges[0])])
            .is_err()
    );
    // No premises at all: 0 reaches 2 through the chord.
    assert!(statement.check_lemma(not_reach02, &[]).is_err());
}

#[test]
fn self_pair_cycle_lemmas_check_exactly() {
    let mut tm = TermManager::new();
    let (statement, edges, reach, _) = triangle(&mut tm);
    // reach(0,0): the full cycle 0→1→2→0 must be present.
    assert!(
        statement
            .check_lemma(reach[1], &[edges[0], edges[1], edges[2]])
            .is_ok()
    );
    // Dropping any cycle edge breaks it.
    assert!(
        statement
            .check_lemma(reach[1], &[edges[0], edges[1]])
            .is_err()
    );
    // ¬reach(0,0) holds when the cycle is cut (0→1 refuted and the
    // 0→2→... route back needs 2→0; refuting both out-edges of 0
    // cuts every cycle through 0).
    let not_r00 = tm.mk_not(reach[1]);
    assert!(
        statement
            .check_lemma(not_r00, &[tm.mk_not(edges[0]), tm.mk_not(edges[3])])
            .is_ok()
    );
    // ...but not when the cycle is alive.
    assert!(statement.check_lemma(not_r00, &[]).is_err());
}

#[test]
fn acyclicity_lemmas_check_exactly() {
    let mut tm = TermManager::new();
    let (statement, edges, _, acyclic) = triangle(&mut tm);
    // ¬acyclic: the premise edges contain the directed cycle.
    assert!(
        statement
            .check_lemma(tm.mk_not(acyclic), &[edges[0], edges[1], edges[2]])
            .is_ok()
    );
    // Premise edges without a cycle do not justify ¬acyclic.
    assert!(
        statement
            .check_lemma(tm.mk_not(acyclic), &[edges[0], edges[1]])
            .is_err()
    );
    // acyclic: every edge refuted leaves the empty (acyclic) graph.
    assert!(
        statement
            .check_lemma(
                acyclic,
                &[
                    tm.mk_not(edges[0]),
                    tm.mk_not(edges[1]),
                    tm.mk_not(edges[2]),
                    tm.mk_not(edges[3])
                ]
            )
            .is_ok()
    );
    // One live cycle edge keeps a cycle (the self-loop-free triangle
    // minus all-but-one edges is acyclic, so refute all but e20:
    // that single edge alone cannot cycle) – actually any single edge
    // is acyclic; refute three, keep e12.
    assert!(
        statement
            .check_lemma(
                acyclic,
                &[
                    tm.mk_not(edges[0]),
                    tm.mk_not(edges[2]),
                    tm.mk_not(edges[3])
                ]
            )
            .is_ok()
    );
    // Keeping the full cycle refutes acyclicity's conclusion.
    assert!(
        statement
            .check_lemma(acyclic, &[tm.mk_not(edges[3])])
            .is_err()
    );
}

#[test]
fn conflict_lemmas_recurse_through_the_graph_literal() {
    let mut tm = TermManager::new();
    let (statement, edges, reach, _) = triangle(&mut tm);
    let false_term = tm.mk_bool(false);
    // Guards force reach(0,2) while the premises also claim ¬reach(0,2):
    // contradictory, so the conflict lemma checks.
    assert!(
        statement
            .check_lemma(false_term, &[edges[0], edges[1], tm.mk_not(reach[0])])
            .is_ok()
    );
    // Without the graph literal there is nothing to contradict.
    assert!(
        statement
            .check_lemma(false_term, &[edges[0], edges[1]])
            .is_err()
    );
    // A consistent set must not check.
    assert!(
        statement
            .check_lemma(false_term, &[edges[0], tm.mk_not(reach[0])])
            .is_err()
    );
}

#[test]
fn foreign_conclusions_and_statements_rejected() {
    let mut tm = TermManager::new();
    let (statement, edges, _, _) = triangle(&mut tm);
    let foreign = tm.mk_var("zzz", tm.sorts.bool_sort);
    assert!(statement.check_lemma(foreign, &[]).is_err());
    assert!(statement.check_lemma(tm.mk_bool(true), &edges).is_err());
    // Identity: a rebuilt-but-different statement cannot authenticate.
    // The rule is irrelevant for the identity check; carry a valid one.
    let certificate = GraphCertificate::new(
        statement.clone(),
        GraphRule::TopoOrder {
            order: vec![0, 1, 2],
        },
    );
    let mut tm2 = TermManager::new();
    let (other, other_edges, _, _) = triangle(&mut tm2);
    let _ = other_edges;
    assert!(!certificate.is_for(&other));
    assert!(certificate.check(&other, foreign, &[]).is_err());
    assert!(certificate.is_for(&statement));
}

/// Witness-level checks: valid paths/cuts/cycles verify; broken walks,
/// non-separating or crossed cut sets, wrong endpoints and missing
/// premises are rejected. (The recompute-based `check_lemma` tests
/// above remain the semantic oracle; these pin the hot-path checker.)
#[test]
fn witness_rules_check_exactly() {
    let mut tm = TermManager::new();
    let (statement, edges, reach, acyclic) = triangle(&mut tm);
    // Edge indices: e01=0, e12=1, e20=2, e02=3.
    // Valid path 0->2 via the chord.
    let cert = GraphCertificate::new(
        statement.clone(),
        GraphRule::Path {
            from: 0,
            to: 2,
            edges: vec![3],
        },
    );
    assert!(cert.check(&statement, reach[0], &[edges[3]]).is_ok());
    // Same walk, missing premise.
    assert!(cert.check(&statement, reach[0], &[]).is_err());
    // Broken walk (edge does not start at 0).
    let cert = GraphCertificate::new(
        statement.clone(),
        GraphRule::Path {
            from: 0,
            to: 2,
            edges: vec![1],
        },
    );
    assert!(cert.check(&statement, reach[0], &[edges[1]]).is_err());
    // Wrong endpoint pair.
    let cert = GraphCertificate::new(
        statement.clone(),
        GraphRule::Path {
            from: 1,
            to: 2,
            edges: vec![1],
        },
    );
    assert!(cert.check(&statement, reach[0], &[edges[1]]).is_err());
    // Valid self-pair cycle witness 0->1->2->0.
    let cert = GraphCertificate::new(
        statement.clone(),
        GraphRule::Path {
            from: 0,
            to: 0,
            edges: vec![0, 1, 2],
        },
    );
    assert!(
        cert.check(&statement, reach[1], &[edges[0], edges[1], edges[2]])
            .is_ok()
    );

    // Cut: S = {1,2} separates 1 from 0 when e12(1) and e20(2) are
    // refuted... use the complement form: ¬reach(0,2) with closed={1}
    // requires every crossing edge refuted: crossings are e01 (0->1)
    // and e12 (1->2).
    let cert = GraphCertificate::new(
        statement.clone(),
        GraphRule::Cut {
            from: 0,
            to: 2,
            closed: proof_test_bits(2, &[0, 1]),
        },
    );
    let not_reach02 = tm.mk_not(reach[0]);
    // e12 and e02 refuted: nothing leaves {0,1} toward 2.
    assert!(
        cert.check(
            &statement,
            not_reach02,
            &[tm.mk_not(edges[1]), tm.mk_not(edges[3])],
        )
        .is_ok()
    );
    // Unrefuted chord crosses the set.
    assert!(
        cert.check(&statement, not_reach02, &[tm.mk_not(edges[1])])
            .is_err()
    );
    // A set containing the target does not separate.
    let cert = GraphCertificate::new(
        statement.clone(),
        GraphRule::Cut {
            from: 0,
            to: 2,
            closed: proof_test_bits(3, &[0, 1, 2]),
        },
    );
    assert!(
        cert.check(
            &statement,
            not_reach02,
            &[tm.mk_not(edges[1]), tm.mk_not(edges[3])],
        )
        .is_err()
    );

    // Cycle witness for ¬acyclic: the directed triangle.
    let cert = GraphCertificate::new(
        statement.clone(),
        GraphRule::Cycle {
            edges: vec![0, 1, 2],
        },
    );
    let not_acy = tm.mk_not(acyclic);
    assert!(
        cert.check(&statement, not_acy, &[edges[0], edges[1], edges[2]])
            .is_ok()
    );
    assert!(
        cert.check(&statement, not_acy, &[edges[0], edges[1]])
            .is_err()
    );
    // TopoOrder for acyclic: order 0,1,2 with every non-refuted edge
    // ascending; refuting the cycle edges e20 (2->0) and e12 (1->2)
    // leaves e01 (0->1) and e02 (0->2), both ascending 0<1, 0<2.
    let cert = GraphCertificate::new(
        statement.clone(),
        GraphRule::TopoOrder {
            order: vec![0, 1, 2],
        },
    );
    assert!(
        cert.check(
            &statement,
            acyclic,
            &[tm.mk_not(edges[1]), tm.mk_not(edges[2])],
        )
        .is_ok()
    );
    // Without refuting e20 (2->0): it descends the order -> reject.
    assert!(
        cert.check(&statement, acyclic, &[tm.mk_not(edges[1])])
            .is_err()
    );
    // A non-permutation witness is rejected.
    let cert = GraphCertificate::new(
        statement.clone(),
        GraphRule::TopoOrder { order: vec![0, 1] },
    );
    assert!(
        cert.check(
            &statement,
            acyclic,
            &[tm.mk_not(edges[1]), tm.mk_not(edges[2])]
        )
        .is_err()
    );

    // Conflict recursion: premises contain the offending literal.
    let false_term = tm.mk_bool(false);
    let cert = GraphCertificate::new(
        statement.clone(),
        GraphRule::Path {
            from: 0,
            to: 2,
            edges: vec![0, 1],
        },
    );
    // Guards force reach(0,2) while the premises claim ¬reach(0,2).
    assert!(
        cert.check(
            &statement,
            false_term,
            &[edges[0], edges[1], tm.mk_not(reach[0])],
        )
        .is_ok()
    );
    // Without a graph literal among the premises: rejected.
    assert!(
        cert.check(&statement, false_term, &[edges[0], edges[1]])
            .is_err()
    );
}

#[test]
fn model_checking_matches_closures() {
    let mut tm = TermManager::new();
    let (statement, edges, reach, acyclic) = triangle(&mut tm);
    // All edges present: 0 reaches 2 and itself; cyclic.
    let all = [true, true, true, true];
    let value = |t: TermId, vals: &[bool; 4]| -> Option<bool> {
        edges
            .iter()
            .position(|&e| e == t)
            .map(|i| vals[i])
            .or(match () {
                _ if t == reach[0] => Some(vals[0] && vals[1] || vals[3]),
                _ if t == reach[1] => Some(vals[0] && vals[1] && vals[2]),
                _ if t == acyclic => Some(!(vals[0] && vals[1] && vals[2])),
                _ => None,
            })
    };
    assert!(statement.check_model(&|t| value(t, &all)).is_ok());
    // A wrong reach value fails.
    let mut wrong = |t: TermId| -> Option<bool> {
        match () {
            _ if t == reach[0] => Some(false),
            _ => value(t, &all),
        }
    };
    let _ = &mut wrong;
    assert!(statement.check_model(&wrong).is_err());
    // An unknown edge value fails closed.
    let unknown = |t: TermId| -> Option<bool> {
        match () {
            _ if t == edges[3] => None,
            _ => value(t, &all),
        }
    };
    assert!(statement.check_model(&unknown).is_err());
    // Chord only: acyclic, 0 reaches 2 but not itself.
    let chord = [false, false, false, true];
    assert!(statement.check_model(&|t| value(t, &chord)).is_ok());
}

/// The retired `check_model`, kept as the oracle for the adjacency
/// form: one `Vec<bool>` closure per reach atom, each scanning the whole
/// edge list for every vertex it reaches.
fn scan_check_model(
    vertices: usize,
    edges: &[(u32, u32, TermId, TermId)],
    reach: &[(u32, u32, TermId, TermId)],
    acyclic: Option<(TermId, TermId)>,
    value: &dyn Fn(TermId) -> Option<bool>,
) -> Result<(), GraphProofError> {
    let scan_closure = |source: u32, keep: &dyn Fn(usize) -> bool| -> Vec<bool> {
        let mut seen = vec![false; vertices];
        let mut queue = Vec::new();
        for (i, &(from, to, _, _)) in edges.iter().enumerate() {
            if from == source && keep(i) && (to as usize) < vertices {
                seen[to as usize] = true;
                queue.push(to);
            }
        }
        let mut head = 0;
        while let Some(&v) = queue.get(head) {
            head += 1;
            for (i, &(from, to, _, _)) in edges.iter().enumerate() {
                if from == v && keep(i) && (to as usize) < vertices && !seen[to as usize] {
                    seen[to as usize] = true;
                    queue.push(to);
                }
            }
        }
        seen
    };
    let edge_values: Vec<bool> = edges
        .iter()
        .map(|&(_, _, atom, _)| value(atom))
        .collect::<Option<_>>()
        .ok_or(GraphProofError("edge atom has no model value"))?;
    for &(from, to, atom, _) in reach.iter() {
        let Some(expected) = value(atom) else {
            return Err(GraphProofError("reach atom has no model value"));
        };
        let closure = scan_closure(from, &|i| edge_values[i]);
        if closure[to as usize] != expected {
            return Err(GraphProofError(
                "reach atom disagrees with the closure oracle",
            ));
        }
    }
    if let Some((atom, _)) = acyclic {
        let Some(expected) = value(atom) else {
            return Err(GraphProofError("acyclic atom has no model value"));
        };
        let mut indegree = vec![0usize; vertices];
        let mut outgoing: Vec<Vec<u32>> = vec![Vec::new(); vertices];
        for (i, &(from, to, _, _)) in edges.iter().enumerate() {
            if edge_values[i] {
                outgoing[from as usize].push(to);
                indegree[to as usize] += 1;
            }
        }
        let mut queue: Vec<usize> = (0..vertices).filter(|&v| indegree[v] == 0).collect();
        let mut removed = 0usize;
        let mut head = 0;
        while let Some(&v) = queue.get(head) {
            head += 1;
            removed += 1;
            for &w in &outgoing[v] {
                indegree[w as usize] -= 1;
                if indegree[w as usize] == 0 {
                    queue.push(w as usize);
                }
            }
        }
        if (removed == vertices) != expected {
            return Err(GraphProofError(
                "acyclic atom disagrees with the cycle oracle",
            ));
        }
    }
    Ok(())
}

/// A graph with parallel edges (`e01`, `e01b`), a two-vertex cycle
/// (`e01`, `e10`), a self-loop (`e11`) and a second self-loop on the
/// third vertex: 7 edges, 5 reach atoms and the acyclicity atom, whose
/// 8,192 assignments are each a model for both checkers to judge.
fn parallel_cycle_loop(
    tm: &mut TermManager,
) -> (
    GraphStatement,
    Vec<TermId>,
    Vec<TermId>,
    TermId,
    Vec<TermId>,
) {
    let edges = ["e01", "e01b", "e10", "e11", "e20", "e02", "e22"]
        .iter()
        .map(|n| tm.mk_var(n, tm.sorts.bool_sort))
        .collect::<Vec<_>>();
    let negations: Vec<TermId> = edges.iter().map(|&a| tm.mk_not(a)).collect();
    let reach = ["r00", "r01", "r12", "r21", "r22"]
        .iter()
        .map(|n| tm.mk_var(n, tm.sorts.bool_sort))
        .collect::<Vec<_>>();
    let acyclic = tm.mk_var("acy", tm.sorts.bool_sort);
    let edge_list: Arc<[(u32, u32, TermId, TermId)]> = [
        (0, 1, edges[0], negations[0]),
        (0, 1, edges[1], negations[1]),
        (1, 0, edges[2], negations[2]),
        (1, 1, edges[3], negations[3]),
        (2, 0, edges[4], negations[4]),
        (0, 2, edges[5], negations[5]),
        (2, 2, edges[6], negations[6]),
    ]
    .into();
    let reach_list: Arc<[(u32, u32, TermId, TermId)]> = [
        (0, 0, reach[0], tm.mk_not(reach[0])),
        (0, 1, reach[1], tm.mk_not(reach[1])),
        (1, 2, reach[2], tm.mk_not(reach[2])),
        (2, 1, reach[3], tm.mk_not(reach[3])),
        (2, 2, reach[4], tm.mk_not(reach[4])),
    ]
    .into();
    let statement = GraphStatement::new(
        3,
        edge_list,
        reach_list,
        Some((acyclic, tm.mk_not(acyclic))),
        tm.mk_bool(false),
    );
    (statement, edges, reach, acyclic, negations)
}

/// The adjacency form of `check_model` judges every assignment of a
/// graph with parallel edges, a cycle and self-loops exactly as the
/// per-atom scan did: same verdict, and the same first failing atom.
#[test]
fn adjacency_model_check_agrees_with_the_scan_on_every_assignment() {
    let mut tm = TermManager::new();
    let (statement, edges, reach, acyclic, _) = parallel_cycle_loop(&mut tm);
    let atoms: Vec<TermId> = edges.iter().copied().chain(reach.iter().copied()).collect();
    let total = atoms.len() + 1;
    assert_eq!(1 << total, 8_192);
    let mut accepted = 0usize;
    for assignment in 0..1u32 << total {
        let value = |t: TermId| -> Option<bool> {
            if let Some(i) = atoms.iter().position(|&a| a == t) {
                Some(assignment >> i & 1 == 1)
            } else if t == acyclic {
                Some(assignment >> atoms.len() & 1 == 1)
            } else {
                None
            }
        };
        let scanned = scan_check_model(
            3,
            statement.edges(),
            statement.reach_atoms(),
            Some((acyclic, tm.mk_not(acyclic))),
            &value,
        );
        let indexed = statement.check_model(&value);
        assert_eq!(scanned, indexed, "assignment {assignment}");
        accepted += usize::from(indexed.is_ok());
    }
    assert_eq!(1 << total, 8_192);
    // Both verdicts are reached by the enumeration: a satisfying
    // assignment (every edge false, every atom false, acyclic) is in
    // it, and so is the all-true one (a loop makes `acyclic` false).
    assert!(accepted > 0);
}

/// An unknown value still fails closed, and in declaration order.
#[test]
fn adjacency_model_check_fails_closed_on_an_unknown_atom() {
    let mut tm = TermManager::new();
    let (statement, edges, reach, acyclic, _) = parallel_cycle_loop(&mut tm);
    let consistent = |t: TermId| -> Option<bool> {
        match () {
            _ if t == edges[0] => Some(true),
            _ if edges.contains(&t) => Some(false),
            _ if t == reach[1] => Some(true),
            _ if reach.contains(&t) => Some(false),
            _ if t == acyclic => Some(true),
            _ => None,
        }
    };
    assert_eq!(statement.check_model(&consistent), Ok(()));
    let unknown_edge =
        |t: TermId| -> Option<bool> { if t == edges[3] { None } else { consistent(t) } };
    assert_eq!(
        statement.check_model(&unknown_edge),
        Err(GraphProofError("edge atom has no model value"))
    );
    let unknown_reach =
        |t: TermId| -> Option<bool> { if t == reach[3] { None } else { consistent(t) } };
    assert_eq!(
        statement.check_model(&unknown_reach),
        Err(GraphProofError("reach atom has no model value"))
    );
    // A wrong value on the first atom is reported before a missing
    // one on the second, as the scan did (atoms in declaration order).
    let wrong_then_unknown = |t: TermId| -> Option<bool> {
        match () {
            _ if t == reach[0] => Some(true),
            _ if t == reach[1] => None,
            _ => consistent(t),
        }
    };
    assert_eq!(
        statement.check_model(&wrong_then_unknown),
        Err(GraphProofError(
            "reach atom disagrees with the closure oracle"
        ))
    );
}

/// The certificate check resolves its conclusion through the literal
/// index: a one-edge path witness verifies for the pair it names, is
/// rejected for another pair's atom (a certificate paired with the
/// wrong conclusion), and a literal declared twice resolves to its
/// first declaration. Statement equality still reads the declaration.
#[test]
fn certificate_check_resolves_conclusions_through_the_literal_index() {
    let mut tm = TermManager::new();
    let mut edges = Vec::new();
    let mut negations = Vec::new();
    let mut edge_list = Vec::new();
    let mut reach = Vec::new();
    let mut reach_list = Vec::new();
    // A chain 0 → 1 → … → n over n edges, one reach atom per edge.
    let n = 64u32;
    for i in 0..n {
        let atom = tm.mk_var(&format!("e{i}"), tm.sorts.bool_sort);
        edges.push(atom);
        negations.push(tm.mk_not(atom));
        edge_list.push((i, i + 1, atom, tm.mk_not(atom)));
        let r = tm.mk_var(&format!("r{i}"), tm.sorts.bool_sort);
        reach.push(r);
        reach_list.push((i, i + 1, r, tm.mk_not(r)));
    }
    // The same pair declared a second time, under another atom: the
    // first row wins, as `find` did.
    let r0_again = tm.mk_var("r0_again", tm.sorts.bool_sort);
    reach_list.push((0, 1, r0_again, tm.mk_not(r0_again)));
    let statement = GraphStatement::new(
        n as usize + 1,
        edge_list.into(),
        reach_list.into(),
        None,
        tm.mk_bool(false),
    );
    assert_eq!(statement.reach_pair_of(reach[0]), Ok((0, 1, reach[0])));
    assert_eq!(statement.reach_pair_of(r0_again), Ok((0, 1, r0_again)));
    assert_eq!(
        statement.reach_pair_of_negation(tm.mk_not(reach[7])),
        Ok((7, 8, tm.mk_not(reach[7])))
    );
    assert_eq!(
        statement.reach_pair_of(tm.mk_bool(true)),
        Err(GraphProofError("conclusion is not a reach atom"))
    );
    assert!(statement.is_graph_literal(tm.mk_not(reach[9])));
    assert!(!statement.is_graph_literal(tm.mk_bool(true)));
    assert_eq!(statement.negation_of(reach[3]), Some(tm.mk_not(reach[3])));
    assert_eq!(statement.negation_of(tm.mk_not(reach[3])), Some(reach[3]));
    assert_eq!(
        statement.classify(tm.mk_not(reach[3])),
        PremiseKind::GraphLiteral
    );
    assert_eq!(statement.classify(tm.mk_bool(true)), PremiseKind::Foreign);

    // One one-edge certificate per edge: each verifies against its own
    // conclusion, and the last one is rejected against another pair's.
    for (i, &r) in reach.iter().enumerate() {
        let cert = GraphCertificate::new(
            statement.clone(),
            GraphRule::Path {
                from: i as u32,
                to: i as u32 + 1,
                edges: vec![i as u32],
            },
        );
        assert_eq!(cert.check(&statement, r, &[edges[i]]), Ok(()));
        assert!(cert.check(&statement, tm.mk_not(r), &[edges[i]]).is_err());
    }
    let last = GraphCertificate::new(
        statement.clone(),
        GraphRule::Path {
            from: n - 1,
            to: n,
            edges: vec![n - 1],
        },
    );
    assert_eq!(
        last.check(&statement, reach[0], &[edges[n as usize - 1]]),
        Err(GraphProofError("path witness endpoints mismatch"))
    );
    // A conflict certificate recurses through the literal index too.
    let first = GraphCertificate::new(
        statement.clone(),
        GraphRule::Path {
            from: 0,
            to: 1,
            edges: vec![0],
        },
    );
    let false_term = tm.mk_bool(false);
    assert_eq!(
        first.check(&statement, false_term, &[edges[0], tm.mk_not(reach[0])]),
        Ok(())
    );
    assert_eq!(
        first.check(&statement, false_term, &[edges[0]]),
        Err(GraphProofError("conflict premise cites no graph literal"))
    );

    // Equality reads the declaration, not the derived structures.
    let mut tm2 = TermManager::new();
    let (other, _, _, _, _) = parallel_cycle_loop(&mut tm2);
    let cloned = statement.clone();
    assert_eq!(statement, cloned);
    assert_ne!(statement, other);
}

// ========  ========
// The cut cache (`CutCache`): the crossing edges of a cut geometry are
// computed once and read afterwards; the soundness of the verification
// rests on a hit being the same edges and the same closed set.
// ========  ========

/// A statement over the edges given, with one reach pair `(from, to)`:
/// `(statement, edge atoms, the reach pair's negation)`.
fn line_statement(
    tm: &mut TermManager,
    edges: &[(u32, u32)],
    from: u32,
    to: u32,
    tag: &str,
) -> (GraphStatement, Vec<TermId>, TermId) {
    let atoms: Vec<TermId> = edges
        .iter()
        .enumerate()
        .map(|(i, _)| tm.mk_var(&format!("{tag}e{i}"), tm.sorts.bool_sort))
        .collect();
    let edge_list = edges
        .iter()
        .zip(&atoms)
        .map(|(&(a, b), &atom)| (a, b, atom, tm.mk_not(atom)))
        .collect::<Arc<[(u32, u32, TermId, TermId)]>>();
    let reach = tm.mk_var(&format!("{tag}r"), tm.sorts.bool_sort);
    let reach_list = vec![(from, to, reach, tm.mk_not(reach))].into();
    let statement = GraphStatement::new(
        edges
            .iter()
            .map(|&(a, b)| (a.max(b) + 1) as usize)
            .max()
            .unwrap_or(1),
        edge_list,
        reach_list,
        None,
        tm.mk_bool(false),
    );
    (statement, atoms, tm.mk_not(reach))
}

/// The negations of the listed edge atoms.
fn refuted(tm: &mut TermManager, edges: &[TermId], which: &[usize]) -> Vec<TermId> {
    which.iter().map(|&i| tm.mk_not(edges[i])).collect()
}

/// The triangle's cut, checked twice through one cache: the first check
/// computes the crossing edges, the second reads them; a removed crossing
/// premise still fails on the second, and the cache holds one geometry.
#[test]
fn a_cached_cut_still_requires_every_crossing_premise() {
    let mut tm = TermManager::new();
    let (statement, edges, reach, _) = triangle(&mut tm);
    // Edge indices: e01=0, e12=1, e20=2, e02=3.
    let not_reach02 = tm.mk_not(reach[0]);
    let cert = GraphCertificate::new(
        statement.clone(),
        GraphRule::Cut {
            from: 0,
            to: 2,
            closed: proof_test_bits(3, &[0, 1]),
        },
    );
    let mut cache = CutCache::with_cap(8);
    // Crossings of {0,1}: e12 (1→2) and e02 (0→2), both to be refuted.
    let both = refuted(&mut tm, &edges, &[1, 3]);
    assert!(
        cert.check_cached(&statement, not_reach02, &[], Some(&mut cache))
            .is_err()
    );
    assert!(
        cert.check_cached(&statement, not_reach02, &both, Some(&mut cache))
            .is_ok()
    );
    assert_eq!(cache.len(), 1);
    // The hit: the same crossing edges, and a missing premise is seen.
    let one = refuted(&mut tm, &edges, &[1]);
    assert!(
        cert.check_cached(&statement, not_reach02, &one, Some(&mut cache))
            .is_err()
    );
    assert!(
        cert.check_cached(&statement, not_reach02, &both, Some(&mut cache))
            .is_ok()
    );
    assert_eq!(cache.len(), 1, "a reuse adds no entry");
}

/// A changed endpoint is refused before the cache is consulted; a
/// certificate over another statement never hits the first's geometry,
/// even with the same closed set; and another closed set is another
/// geometry.
#[test]
fn the_cache_is_keyed_on_the_statement_and_the_closed_set() {
    let mut tm = TermManager::new();
    let (a, a_edges, not_reach_a) = line_statement(&mut tm, &[(0, 1), (1, 2), (0, 2)], 0, 2, "a");
    let (b, b_edges, not_reach_b) = line_statement(&mut tm, &[(0, 2), (1, 2), (0, 1)], 0, 2, "b");
    let mut cache = CutCache::with_cap(8);
    let bits = proof_test_bits(3, &[0, 1]);
    let cert_a = GraphCertificate::new(
        a.clone(),
        GraphRule::Cut {
            from: 0,
            to: 2,
            closed: bits.clone(),
        },
    );
    // Crossings of {0,1} in a: a1 (1→2) and a2 (0→2).
    let a_refuted = refuted(&mut tm, &a_edges, &[1, 2]);
    assert!(
        cert_a
            .check_cached(&a, not_reach_a, &a_refuted, Some(&mut cache))
            .is_ok()
    );
    assert_eq!(cache.len(), 1);
    // The same bitmap content over b: crossings b0 (0→2) and b1 (1→2);
    // b's premises decide them, and a's premises are foreign to b.
    let cert_b = GraphCertificate::new(
        b.clone(),
        GraphRule::Cut {
            from: 0,
            to: 2,
            closed: bits.clone(),
        },
    );
    assert!(
        cert_b
            .check_cached(&b, not_reach_b, &a_refuted, Some(&mut cache))
            .is_err()
    );
    let b_refuted = refuted(&mut tm, &b_edges, &[0, 1]);
    assert!(
        cert_b
            .check_cached(&b, not_reach_b, &b_refuted, Some(&mut cache))
            .is_ok()
    );
    assert_eq!(cache.len(), 2);
    // A changed endpoint: the separation test precedes the cache.
    let cert_wrong = GraphCertificate::new(
        a.clone(),
        GraphRule::Cut {
            from: 1,
            to: 2,
            closed: bits.clone(),
        },
    );
    assert!(
        cert_wrong
            .check_cached(&a, not_reach_a, &a_refuted, Some(&mut cache))
            .is_err()
    );
    // Another closed set for the same pair ({0}): crossings a0 (0→1) and
    // a2 (0→2) – a different geometry, checked on its own terms.
    let cert_other = GraphCertificate::new(
        a.clone(),
        GraphRule::Cut {
            from: 0,
            to: 2,
            closed: proof_test_bits(3, &[0]),
        },
    );
    assert!(
        cert_other
            .check_cached(&a, not_reach_a, &a_refuted, Some(&mut cache))
            .is_err()
    );
    let other_refuted = refuted(&mut tm, &a_edges, &[0, 2]);
    assert!(
        cert_other
            .check_cached(&a, not_reach_a, &other_refuted, Some(&mut cache))
            .is_ok()
    );
    assert_eq!(cache.len(), 3);
}

/// `NoCycleThrough` keys its vertex: the same closed set with another
/// vertex names another region (`closed ∪ {v}`), with other leaving edges.
#[test]
fn a_no_cycle_witness_is_cached_with_its_vertex() {
    let mut tm = TermManager::new();
    // Edges e0 1→2, e1 2→1, e2 0→1; self-pair reach atoms for 0 and for 1.
    let atoms: Vec<TermId> = (0..3)
        .map(|i| tm.mk_var(&format!("n{i}"), tm.sorts.bool_sort))
        .collect();
    let edge_list = [(1, 2), (2, 1), (0, 1)]
        .iter()
        .zip(&atoms)
        .map(|(&(a, b), &atom)| (a, b, atom, tm.mk_not(atom)))
        .collect::<Arc<[(u32, u32, TermId, TermId)]>>();
    let reach0 = tm.mk_var("r00", tm.sorts.bool_sort);
    let reach1 = tm.mk_var("r11", tm.sorts.bool_sort);
    let reach_list = vec![
        (1, 1, reach1, tm.mk_not(reach1)),
        (0, 0, reach0, tm.mk_not(reach0)),
    ]
    .into();
    let statement = GraphStatement::new(3, edge_list, reach_list, None, tm.mk_bool(false));
    let not_self1 = tm.mk_not(reach1);
    let not_self0 = tm.mk_not(reach0);
    let mut cache = CutCache::with_cap(8);
    // closed = {2}, v = 1: region {1,2}; leaving e1 (2→1, the one-step
    // return into v) and e2 (0→1, entering the region).
    let cert_v1 = GraphCertificate::new(
        statement.clone(),
        GraphRule::NoCycleThrough {
            v: 1,
            closed: proof_test_bits(3, &[2]),
        },
    );
    assert!(
        cert_v1
            .check_cached(&statement, not_self1, &[], Some(&mut cache))
            .is_err()
    );
    let v1_refuted = refuted(&mut tm, &atoms, &[1, 2]);
    assert!(
        cert_v1
            .check_cached(&statement, not_self1, &v1_refuted, Some(&mut cache))
            .is_ok()
    );
    assert_eq!(cache.len(), 1);
    // closed = {2}, v = 0: region {0,2}; leaving e1 (2→1) and e2 (0→1)
    // – the same edges, a different key: the entry for v = 1 must not
    // answer before v = 0's own scan, and the two coexist.
    let cert_v0 = GraphCertificate::new(
        statement.clone(),
        GraphRule::NoCycleThrough {
            v: 0,
            closed: proof_test_bits(3, &[2]),
        },
    );
    assert!(
        cert_v0
            .check_cached(&statement, not_self0, &[], Some(&mut cache))
            .is_err()
    );
    assert!(
        cert_v0
            .check_cached(&statement, not_self0, &v1_refuted, Some(&mut cache))
            .is_ok()
    );
    assert_eq!(cache.len(), 2);
    // closed = {1}, v = 0: region {0,1}: leaving e0 (1→2) only.
    let cert_w0 = GraphCertificate::new(
        statement.clone(),
        GraphRule::NoCycleThrough {
            v: 0,
            closed: proof_test_bits(3, &[1]),
        },
    );
    assert!(
        cert_w0
            .check_cached(&statement, not_self0, &[], Some(&mut cache))
            .is_err()
    );
    let w0_refuted = refuted(&mut tm, &atoms, &[0]);
    assert!(
        cert_w0
            .check_cached(&statement, not_self0, &w0_refuted, Some(&mut cache))
            .is_ok()
    );
    assert_eq!(
        cache.len(),
        3,
        "v = 1 and v = 0 on one closed set, v = 0 on another"
    );
}

/// Guards and their negations as edge aliases: one edge's atom may be
/// another's negation; the crossing test reads each cited edge's own
/// negation, cached or not.
#[test]
fn guard_aliases_are_classified_per_edge_through_the_cache() {
    let mut tm = TermManager::new();
    let g = tm.mk_var("g", tm.sorts.bool_sort);
    let not_g = tm.mk_not(g);
    // Two crossing edges of {0}: 0→1 with negation `g`, 0→2 with negation `¬g`.
    let edge_list = vec![(0, 1, not_g, g), (0, 2, g, not_g)].into();
    let reach = tm.mk_var("r", tm.sorts.bool_sort);
    let reach_list = vec![(0, 1, reach, tm.mk_not(reach))].into();
    let statement = GraphStatement::new(3, edge_list, reach_list, None, tm.mk_bool(false));
    let not_reach = tm.mk_not(reach);
    let mut cache = CutCache::with_cap(8);
    let cert = GraphCertificate::new(
        statement.clone(),
        GraphRule::Cut {
            from: 0,
            to: 1,
            closed: proof_test_bits(3, &[0]),
        },
    );
    // Both crossing edges' negations must be premises: `g` and `¬g`.
    assert!(
        cert.check_cached(&statement, not_reach, &[g], Some(&mut cache))
            .is_err()
    );
    assert!(
        cert.check_cached(&statement, not_reach, &[g, not_g], Some(&mut cache))
            .is_ok()
    );
    assert!(
        cert.check_cached(&statement, not_reach, &[not_g], Some(&mut cache))
            .is_err()
    );
}

/// The cap: past it the cache clears, and the next geometry is computed
/// again – correctly.
#[test]
fn the_cache_clears_past_its_cap() {
    let mut tm = TermManager::new();
    // Edges: e0 0→1, e1 0→2, e2 1→2; reach (0,2).
    let (s, e, not_reach) = line_statement(&mut tm, &[(0, 1), (0, 2), (1, 2)], 0, 2, "c");
    let mut cache = CutCache::with_cap(1);
    let cut = |closed: Arc<[u64]>| {
        GraphCertificate::new(
            s.clone(),
            GraphRule::Cut {
                from: 0,
                to: 2,
                closed,
            },
        )
    };
    // {0,1}: crossings e1 (0→2) and e2 (1→2).
    let both = refuted(&mut tm, &e, &[1, 2]);
    assert!(
        cut(proof_test_bits(3, &[0, 1]))
            .check_cached(&s, not_reach, &both, Some(&mut cache))
            .is_ok()
    );
    // {0}: crossings e1 (0→2) and e2? (1→2: tail 1 outside) no – e0 is
    // 0→1, inside? head 1 outside {0}: yes, a crossing.  So e0 and e1.
    let zero = refuted(&mut tm, &e, &[0, 1]);
    assert!(
        cut(proof_test_bits(3, &[0]))
            .check_cached(&s, not_reach, &zero, Some(&mut cache))
            .is_ok()
    );
    assert_eq!(cache.len(), 1, "the cap evicted the first geometry");
    // The first geometry again: recomputed, and still exact.
    let one = refuted(&mut tm, &e, &[1]);
    assert!(
        cut(proof_test_bits(3, &[0, 1]))
            .check_cached(&s, not_reach, &one, Some(&mut cache))
            .is_err()
    );
    assert!(
        cut(proof_test_bits(3, &[0, 1]))
            .check_cached(&s, not_reach, &both, Some(&mut cache))
            .is_ok()
    );
    cache.clear();
    assert_eq!(cache.len(), 0);
}
