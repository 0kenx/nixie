//! `tests`: tests for `transred`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Build a solver with `n` vars and the given DIMACS clauses.
fn solver_with(n: usize, clauses: &[&[i32]]) -> Solver {
    let mut s = Solver::new();
    for _ in 0..n {
        s.new_var();
    }
    for c in clauses {
        s.add_clause_dimacs(c);
    }
    s
}

/// `a→b→c` plus a direct `a→c`, all original: the direct edge is
/// transitively redundant via an original-only path and must be
/// retired; the chain edges must survive.
#[test]
fn transitive_original_edge_retired_via_original_path() {
    let mut s = solver_with(3, &[&[-1, 2], &[-2, 3], &[-1, 3]]);
    let (removed, failed) = s.transred_round();
    assert_eq!(failed, 0);
    assert_eq!(removed, 1, "exactly the direct a→c edge is transitive");
    // (¬a∨c) retired; (¬a∨b) and (¬b∨c) live.
    let live: Vec<Vec<i32>> = s
        .clauses
        .iter_ids()
        .filter_map(|id| s.clauses.get(id))
        .filter(|c| !c.deleted)
        .map(|c| c.lits.iter().map(|l| l.to_dimacs()).collect())
        .collect();
    assert!(
        live.contains(&vec![-1, 2]),
        "chain edge a→b survives: {live:?}"
    );
    assert!(
        live.contains(&vec![-2, 3]),
        "chain edge b→c survives: {live:?}"
    );
    assert!(!live.contains(&vec![-1, 3]), "direct a→c retired: {live:?}");
}

/// Original `a→c` whose only alternative path runs through LEARNED
/// binaries (`a→d`, `d→c`): must NOT be retired (a learned
/// justification is transient; deleting the original on it
/// under-constrains the formula – the inprocessing-rules restriction).
#[test]
fn original_not_retired_via_learned_path() {
    let mut s = solver_with(4, &[&[-1, 3]]);
    // Learned binaries a→d and d→c, wired like `learn_clause` does.
    let d1 = s
        .clauses
        .add_learned([Lit::from_dimacs(-1), Lit::from_dimacs(4)]);
    s.binary_graph
        .add(Lit::from_dimacs(1), Lit::from_dimacs(4), d1);
    s.binary_graph
        .add(Lit::from_dimacs(-4), Lit::from_dimacs(-1), d1);
    let d2 = s
        .clauses
        .add_learned([Lit::from_dimacs(-4), Lit::from_dimacs(3)]);
    s.binary_graph
        .add(Lit::from_dimacs(4), Lit::from_dimacs(3), d2);
    s.binary_graph
        .add(Lit::from_dimacs(-3), Lit::from_dimacs(-4), d2);
    let (removed, failed) = s.transred_round();
    assert_eq!(failed, 0);
    assert_eq!(
        removed, 0,
        "an original edge is not transitive through learned clauses"
    );
    let live = s
        .clauses
        .iter_ids()
        .filter_map(|id| s.clauses.get(id))
        .filter(|c| !c.deleted && !c.learned)
        .count();
    assert_eq!(live, 1, "the original (¬a∨c) survives");
}

/// Failed-literal detection: from the probe literal, reaching both `x`
/// and `¬x` (via distinct edges, neither being the candidate's own)
/// fails it and forces its negation. The instance is built so the
/// direction heuristic (start from the smaller out-degree frontier)
/// provably picks `¬a`: out(¬a) = out(¬b) = 3 and the tie keeps the
/// forward search.
#[test]
fn failed_literal_from_reachable_complement_pair() {
    let mut s = solver_with(
        6,
        // BIG edges (clause (¬s∨d) = s→d, keyed by s):
        //   a→b, a→x, a→¬x   (a reaches a complement pair)
        //   ¬b→p, ¬b→q, ¬b→y (balances out-degree so the direction
        //                     heuristic keeps the forward search from a)
        // 1=a, 2=b, 3=x, 4=p, 5=q, 6=y.
        &[&[-1, 2], &[-1, 3], &[-1, -3], &[2, 4], &[2, 5], &[2, 6]],
    );
    let (removed, failed) = s.transred_round();
    assert_eq!(removed, 0);
    assert_eq!(failed, 1, "a reaches both x and ¬x: a is failed");
    assert_eq!(
        s.trail.lit_value(Lit::from_dimacs(-1)),
        crate::literal::LBool::True,
        "¬a forced true as a level-0 unit (negation of the failed a)"
    );
}
