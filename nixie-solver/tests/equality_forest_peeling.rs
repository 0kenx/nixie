//! The pure-equality chordalization peels forests before min-fill
//! (issue #109): a vertex of degree zero or one lies on no cycle, so its
//! elimination tests no neighbour pair and places no chord.

use nixie_core::ast::TermManager;
use nixie_solver::{
    Solver, SolverResult, equality_chordalization_counts, reset_equality_chordalization_counts,
};

/// Build and solve a graph of equalities and disequalities over `n`
/// uninterpreted constants: `edges` are `(a, b, equal)`.
fn solve(n: usize, edges: &[(usize, usize, bool)]) -> (SolverResult, (u64, u64)) {
    let mut tm = TermManager::new();
    let spur = tm.intern_str("U");
    let sort = tm
        .sorts
        .intern(nixie_core::sort::SortKind::Uninterpreted(spur));
    let terms: Vec<_> = (0..n).map(|i| tm.mk_var(&format!("v{i}"), sort)).collect();
    let mut solver = Solver::new();
    for &(a, b, equal) in edges {
        let eq = tm.mk_eq(terms[a], terms[b]);
        let atom = if equal { eq } else { tm.mk_not(eq) };
        solver.assert(atom, &mut tm);
    }
    reset_equality_chordalization_counts();
    let result = solver.check(&mut tm);
    (result, equality_chordalization_counts())
}

/// The issue's families: a star of `n` edges and a path of `n` edges are
/// forests, decided `sat` with zero neighbour-pair tests and zero chords –
/// where the min-fill loop scored every surviving vertex at every
/// elimination and tested every pair of the star's centre for `n`
/// eliminations (`n³` pair tests at `n` edges).
#[test]
fn a_forest_tests_no_pair_and_places_no_chord() {
    for n in [16usize, 256, 1_024] {
        let star: Vec<_> = (1..=n).map(|i| (0, i, true)).collect();
        let path: Vec<_> = (0..n).map(|i| (i, i + 1, true)).collect();
        for (name, edges) in [("star", &star), ("path", &path)] {
            let (result, (pairs, chords)) = solve(n + 1, edges);
            assert_eq!(result, SolverResult::Sat, "{name}, n = {n}");
            assert_eq!(
                (pairs, chords),
                (0, 0),
                "{name}, n = {n}: a forest needs no pair test and no chord"
            );
        }
    }
}

/// A cycle-with-tails graph: the tails are peeled, and the cycle keeps the
/// chord min-fill places on it alone – one chord for a four-cycle, however
/// long the tails; and the transitivity through the cycle decides the
/// issue's unsat control (every edge but the last asserted equal, the last
/// disequal).
#[test]
fn tails_are_peeled_and_the_cycle_keeps_its_chord() {
    // v0-v1-v2-v3-v0 with tails v3-v4-…-v11 and v1-v12-…-v20.
    let mut edges: Vec<_> = (0..4).map(|i| (i, (i + 1) % 4, true)).collect();
    for i in 4..12 {
        edges.push((i - 1, i, true));
    }
    for i in 13..21 {
        edges.push((i - 1, i, true));
    }
    edges.push((1, 12, true));
    let (result, (pairs, chords)) = solve(21, &edges);
    assert_eq!(result, SolverResult::Sat);
    assert_eq!(chords, 1, "one chord for the four-cycle");
    // The min-fill scoring on the 2-core only: each elimination tests the
    // pairs of every surviving core vertex – far fewer than the 21 tails
    // would have scored.
    assert!(pairs <= 4 * 6, "{pairs} pair tests with the tails peeled");
    // The unsat control: all cycle edges equal but the last, which is
    // asserted disequal – the transitivity through the cycle refutes it.
    let control = [(0, 1, true), (1, 2, true), (2, 3, true), (3, 0, false)];
    let (result, _) = solve(4, &control);
    assert_eq!(result, SolverResult::Unsat);
}

/// Boolean combinations with negative edge polarities and disconnected
/// components decide as the full search does: the clause set is unchanged
/// by the peeling (fill-zero eliminations add no edge), so the verdicts
/// are the former ones.
#[test]
fn boolean_combinations_and_components_decide_as_before() {
    // A diamond with one edge false and one true: v0 = v1, v0 = v2,
    // v1 ≠ v2 is unsat; with v1 ≠ v3 in another component: still unsat.
    assert_eq!(
        solve(3, &[(0, 1, true), (0, 2, true), (1, 2, false)]).0,
        SolverResult::Unsat
    );
    assert_eq!(
        solve(
            4,
            &[(0, 1, true), (0, 2, true), (1, 2, false), (1, 3, false)]
        )
        .0,
        SolverResult::Unsat
    );
    // Two components, each satisfiable: sat; a model separates them.
    assert_eq!(
        solve(
            6,
            &[(0, 1, true), (0, 2, false), (3, 4, true), (3, 5, false)]
        )
        .0,
        SolverResult::Sat
    );
    // A tree with a disequality at the root: sat (the leaves split).
    assert_eq!(
        solve(
            5,
            &[(0, 1, true), (0, 2, false), (0, 3, true), (0, 4, false)]
        )
        .0,
        SolverResult::Sat
    );
    // A path whose ends are asserted disequal: unsat through the chain.
    assert_eq!(
        solve(
            5,
            &[
                (0, 1, true),
                (1, 2, true),
                (2, 3, true),
                (3, 4, true),
                (0, 4, false)
            ]
        )
        .0,
        SolverResult::Unsat
    );
}
