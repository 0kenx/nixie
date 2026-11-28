//! `tests`: tests for `pmres`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn lit(v: u32, neg: bool) -> Lit {
    if neg {
        Lit::neg(Var(v))
    } else {
        Lit::pos(Var(v))
    }
}

#[test]
fn unsupported_weights_are_errors_not_false_optima() {
    for weight in [Weight::Int((-1).into()), Weight::Infinite] {
        let mut solver = PmresSolver::new();
        solver.add_soft_weighted(0, [Lit::from_dimacs(1)], weight);
        assert!(matches!(solver.solve(), Err(MaxSatError::SolverError(_))));
        assert!(solver.best_model().is_none());
    }
}

#[test]
fn test_pmres_empty() {
    let mut solver = PmresSolver::new();
    solver.add_hard([lit(0, false)]);
    let result = solver.solve();
    assert!(matches!(result, Ok(MaxSatResult::Optimal)));
    assert_eq!(solver.cost(), Weight::zero());
}

#[test]
fn test_pmres_simple() {
    let mut solver = PmresSolver::new();

    // Hard: x0
    solver.add_hard([lit(0, false)]);

    // Soft: ~x0 (cannot be satisfied)
    solver.add_soft_weighted(0, [lit(0, true)], Weight::one());

    // Soft: x1 (can be satisfied)
    solver.add_soft_weighted(1, [lit(1, false)], Weight::one());

    let result = solver.solve();
    assert!(matches!(result, Ok(MaxSatResult::Optimal)));
    // Cost should be 1 (one soft clause unsatisfied)
    assert_eq!(solver.cost(), Weight::one());
}

#[test]
fn test_pmres_weighted() {
    let mut solver = PmresSolver::new();

    // Hard: x0 \/ x1
    solver.add_hard([lit(0, false), lit(1, false)]);

    // Soft: ~x0 with weight 5
    solver.add_soft_weighted(0, [lit(0, true)], Weight::from(5));

    // Soft: ~x1 with weight 1
    solver.add_soft_weighted(1, [lit(1, true)], Weight::from(1));

    let result = solver.solve();
    assert!(matches!(result, Ok(MaxSatResult::Optimal)));
    // Should violate lower weight constraint
    assert!(solver.cost() >= Weight::one());
}

#[test]
fn test_pmres_all_satisfiable() {
    let mut solver = PmresSolver::new();

    // Soft: x0
    solver.add_soft_weighted(0, [lit(0, false)], Weight::one());

    // Soft: x1
    solver.add_soft_weighted(1, [lit(1, false)], Weight::one());

    let result = solver.solve();
    assert!(matches!(result, Ok(MaxSatResult::Optimal)));
    // All can be satisfied
    assert_eq!(solver.cost(), Weight::zero());
}

#[test]
fn test_pmres_unsatisfiable_hard() {
    let mut solver = PmresSolver::new();

    // Hard: x0 and ~x0 (contradiction)
    solver.add_hard([lit(0, false)]);
    solver.add_hard([lit(0, true)]);

    solver.add_soft_weighted(0, [lit(1, false)], Weight::one());

    let result = solver.solve();
    assert!(matches!(result, Err(MaxSatError::Unsatisfiable)));
}

#[test]
fn test_pmres_stratified() {
    let config = PmresConfig {
        stratified: true,
        ..Default::default()
    };
    let mut solver = PmresSolver::with_config(config);

    // Hard: at most one of x0, x1, x2
    solver.add_hard([lit(0, true), lit(1, true)]);
    solver.add_hard([lit(0, true), lit(2, true)]);
    solver.add_hard([lit(1, true), lit(2, true)]);

    // Soft constraints with different weights
    solver.add_soft_weighted(0, [lit(0, false)], Weight::from(5));
    solver.add_soft_weighted(1, [lit(1, false)], Weight::from(3));
    solver.add_soft_weighted(2, [lit(2, false)], Weight::from(1));

    let result = solver.solve();
    assert!(matches!(result, Ok(MaxSatResult::Optimal)));
    // At least 2 soft clauses must be violated
    assert!(solver.cost() >= Weight::from(3)); // 3+1 or 5 or similar
}
#[test]
fn repeated_weighted_relaxation_preserves_prior_blocking_literals() {
    // At most one of three desired variables can be true. Exhaustively
    // check the cost and returned witness for every positive weight triple.
    for stratified in [false, true] {
        for a in 1u64..=3 {
            for b in 1u64..=3 {
                for c in 1u64..=3 {
                    let weights = [a, b, c];
                    let mut solver = PmresSolver::with_config(PmresConfig {
                        stratified,
                        max_iterations: 64,
                        ..Default::default()
                    });
                    for i in 0..3 {
                        for j in (i + 1)..3 {
                            solver.add_hard([lit(i, true), lit(j, true)]);
                        }
                        solver.add_soft_weighted(
                            i,
                            [lit(i, false)],
                            Weight::from(weights[i as usize]),
                        );
                    }
                    assert!(
                        matches!(solver.solve(), Ok(MaxSatResult::Optimal)),
                        "{stratified} {weights:?}"
                    );
                    let best = solver.best_model().expect("optimal witness");
                    let truths: Vec<_> = best.iter().take(3).map(|v| *v == LBool::True).collect();
                    assert_eq!(truths.len(), 3);
                    assert!(truths.iter().filter(|&&v| v).count() <= 1);
                    let cost: u64 = weights
                        .iter()
                        .zip(&truths)
                        .filter_map(|(&w, &holds)| (!holds).then_some(w))
                        .sum();
                    let expected = a + b + c - a.max(b).max(c);
                    assert_eq!(cost, expected, "{stratified} {weights:?}");
                    assert_eq!(solver.cost(), Weight::from(expected));
                }
            }
        }
    }
}
#[test]
fn exhausted_stratified_search_is_unknown_and_invalidates_old_models() {
    let mut solver = PmresSolver::with_config(PmresConfig {
        max_iterations: 0,
        ..Default::default()
    });
    solver.add_soft_weighted(0, [lit(0, false)], Weight::one());
    solver.add_soft_weighted(1, [lit(1, false)], Weight::from(2));
    assert!(matches!(solver.solve(), Ok(MaxSatResult::Unknown)));
    assert!(solver.best_model().is_none());
    solver.config.max_iterations = 64;
    assert!(matches!(solver.solve(), Ok(MaxSatResult::Optimal)));
    assert!(solver.best_model().is_some());
    solver.add_hard([lit(0, true)]);
    assert!(solver.best_model().is_none());
    solver.config.max_iterations = 0;
    assert!(matches!(solver.solve(), Ok(MaxSatResult::Unknown)));
    assert!(solver.best_model().is_none());
    assert!(solver.upper_bound().is_infinite());
}

#[test]
fn candidate_optimum_must_match_the_original_hard_clauses_and_cost() {
    let mut search = SatSolver::new();
    search.new_var();
    search.add_clause([lit(0, false)]);
    assert_eq!(search.solve(), SolverResult::Sat);
    let mut solver = PmresSolver::new();
    solver.add_hard([lit(0, true)]);
    assert_eq!(
        solver.accept_optimum(&search, &[], Weight::zero()),
        MaxSatResult::Unknown
    );
    solver.hard_clauses.clear();
    let soft = [SoftClause::new(SoftId(0), [lit(0, true)], Weight::from(3))];
    assert_eq!(
        solver.accept_optimum(&search, &soft, Weight::one()),
        MaxSatResult::Unknown
    );
    assert_eq!(
        solver.accept_optimum(&search, &soft, Weight::from(3)),
        MaxSatResult::Optimal
    );
}
