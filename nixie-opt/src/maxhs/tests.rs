//! `tests`: tests for `maxhs`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_maxhs_solver_new() {
    let solver = MaxHsSolver::new();
    assert_eq!(solver.stats().sat_calls, 0);
    assert_eq!(*solver.best_cost(), Weight::Infinite);
}

#[test]
fn test_maxhs_simple() {
    let mut solver = MaxHsSolver::new();

    // Add soft clauses
    solver.add_soft(SoftId(0), [Lit::from_dimacs(1)], Weight::from(1));
    solver.add_soft(SoftId(1), [Lit::from_dimacs(-1)], Weight::from(1));

    let result = solver.solve();
    if let Err(ref e) = result {
        tracing::debug!("MaxHS error: {:?}", e);
    }
    assert!(result.is_ok(), "Solve failed: {:?}", result);

    // Should have cost 1 (one clause must be violated)
    assert_eq!(*solver.best_cost(), Weight::from(1));
}

/// `OPT-MAXHS-BESTCOST-INF` regression: when every soft clause is
/// jointly satisfiable on the very first SAT check, `best_cost` must
/// report the true optimum cost of 0, not the `Weight::Infinite`
/// initial placeholder.
#[test]
fn test_maxhs_immediately_satisfiable_reports_cost_zero() {
    let mut solver = MaxHsSolver::new();

    // Hard: x0 \/ x1 (trivially satisfiable alongside the softs below).
    solver.add_hard([Lit::from_dimacs(1), Lit::from_dimacs(2)]);

    // Soft clauses that can all be satisfied simultaneously (x0=true,
    // x1=true satisfies both).
    solver.add_soft(SoftId(0), [Lit::from_dimacs(1)], Weight::from(1));
    solver.add_soft(SoftId(1), [Lit::from_dimacs(2)], Weight::from(1));

    let result = solver.solve();
    assert!(
        matches!(result, Ok(MaxSatResult::Optimal)),
        "expected Optimal: {result:?}"
    );
    assert_eq!(
        *solver.best_cost(),
        Weight::zero(),
        "every soft clause is jointly satisfiable, so the true optimum \
             cost is 0, not Infinite"
    );
}

#[test]
fn test_maxhs_config() {
    let config = MaxHsConfig {
        max_iterations: 5000,
        use_cores: false,
        preprocess: false,
    };

    let solver = MaxHsSolver::with_config(config);
    assert_eq!(solver.config.max_iterations, 5000);
    assert!(!solver.config.use_cores);
}

// ========  ========
// Regression tests for the `sweep-backend-misc` triage sweep.
// ========  ========

/// `compute_hitting_set` used to greedily hit each MCS with its own
/// locally-cheapest member, ignoring cross-MCS synergy -- a
/// textbook-suboptimal heuristic for weighted hitting set. Three
/// MCSes `{a,z}`, `{b,z}`, `{c,z}` (a/b/c weight 1 each, z weight 2)
/// have a shared element `z` that alone hits all three for cost 2,
/// but the old greedy algorithm picked the "locally cheapest" `a`,
/// `b`, `c` for each MCS in turn (never reconsidering once `z` was
/// passed over), landing on cost 3 while still reporting
/// `MaxSatResult::Optimal`.
#[test]
fn test_compute_hitting_set_finds_true_minimum_not_greedy_suboptimal() {
    let mut solver = MaxHsSolver::new();
    solver.add_soft(SoftId(0), [Lit::from_dimacs(1)], Weight::from(1)); // a
    solver.add_soft(SoftId(1), [Lit::from_dimacs(2)], Weight::from(1)); // b
    solver.add_soft(SoftId(2), [Lit::from_dimacs(3)], Weight::from(1)); // c
    solver.add_soft(SoftId(3), [Lit::from_dimacs(4)], Weight::from(2)); // z

    solver.mcses.push(Mcs {
        clauses: [SoftId(0), SoftId(3)].into_iter().collect(),
    });
    solver.mcses.push(Mcs {
        clauses: [SoftId(1), SoftId(3)].into_iter().collect(),
    });
    solver.mcses.push(Mcs {
        clauses: [SoftId(2), SoftId(3)].into_iter().collect(),
    });

    let hitting_set = solver
        .compute_hitting_set()
        .expect("exact solve should not error")
        .expect("exact solve should certify an optimum");

    let cost: Weight = hitting_set
        .iter()
        .filter_map(|id| solver.soft_map.get(id))
        .filter_map(|&idx| solver.soft_clauses.get(idx))
        .map(|c| &c.weight)
        .fold(Weight::zero(), |acc, w| acc.add(w));

    assert_eq!(
        hitting_set,
        [SoftId(3)].into_iter().collect::<FxHashSet<_>>(),
        "the true minimum hitting set is just {{z}}"
    );
    assert_eq!(
        cost,
        Weight::from(2),
        "optimal hitting-set cost is 2 (just z), not the greedy 3 (a+b+c)"
    );
}

/// `update_soft_values` used to have the `Lit::sign()` polarity
/// backwards (`sign()` is true for *positive* literals, not
/// negative), so a soft clause built from a single negative unit
/// literal had its satisfaction reported inverted. This is exactly
/// the shape `compute_hitting_set`'s internal `¬sel_s` soft clauses
/// use, so this exercises the full `MaxHsSolver::solve` path (not
/// just the isolated hitting-set computation) to confirm the fix
/// holds end-to-end.
#[test]
fn test_maxhs_negative_literal_soft_clause_reports_correct_cost() {
    let mut solver = MaxHsSolver::new();
    // Hard: at least one of x0, x1, x2 must be true.
    solver.add_hard([
        Lit::from_dimacs(1),
        Lit::from_dimacs(2),
        Lit::from_dimacs(3),
    ]);
    // Soft: all three should be false (negative unit literals).
    solver.add_soft(SoftId(0), [Lit::from_dimacs(-1)], Weight::from(1));
    solver.add_soft(SoftId(1), [Lit::from_dimacs(-2)], Weight::from(1));
    solver.add_soft(SoftId(2), [Lit::from_dimacs(-3)], Weight::from(1));

    let result = solver.solve();
    assert!(result.is_ok(), "solve should not error: {result:?}");
    assert_eq!(
        *solver.best_cost(),
        Weight::from(1),
        "exactly one of the three negative-literal soft clauses must \
             be violated at the optimum"
    );
}
