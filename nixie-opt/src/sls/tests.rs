//! `tests`: tests for `sls`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::maxsat::SoftId;
use nixie_sat::Lit;

#[test]
fn test_sls_solver_new() {
    let solver = SlsSolver::new();
    assert_eq!(solver.stats().iterations, 0);
    assert_eq!(*solver.best_cost(), Weight::Infinite);
}

#[test]
fn test_sls_simple() {
    let mut solver = SlsSolver::new();

    // Add soft clauses
    solver.add_soft(SoftClause::new(
        SoftId(0),
        [Lit::from_dimacs(1)],
        Weight::from(1),
    ));
    solver.add_soft(SoftClause::new(
        SoftId(1),
        [Lit::from_dimacs(-1)],
        Weight::from(1),
    ));

    let result = solver.solve();
    assert!(result.is_ok());

    // Should find a solution with cost 1 (one clause must be violated)
    assert_eq!(*solver.best_cost(), Weight::from(1));
}

#[test]
fn test_sls_config() {
    let config = SlsConfig {
        max_iterations: 5000,
        max_flips: 50000,
        noise: 0.3,
        random_walk_prob: 0.1,
        tabu_tenure: 15,
        random_seed: 123,
    };

    let solver = SlsSolver::with_config(config);
    assert_eq!(solver.config.max_iterations, 5000);
    assert_eq!(solver.config.noise, 0.3);
}
#[test]
fn contradictory_hard_clauses_never_publish_a_random_model() {
    let mut solver = SlsSolver::with_config(SlsConfig {
        max_iterations: 10,
        ..Default::default()
    });
    solver.add_hard(vec![1]);
    solver.add_hard(vec![-1]);
    assert_eq!(solver.solve().expect("search"), SlsResult::Unknown);
    assert!(solver.best_assignment().is_none());
    assert!(solver.best_cost().is_infinite());
    assert!(solver.stats().best_cost.is_none());
}

#[test]
fn initial_infeasible_cost_cannot_block_a_more_expensive_valid_model() {
    for seed in 0..16 {
        let mut solver = SlsSolver::with_config(SlsConfig {
            random_seed: seed,
            max_iterations: 2,
            ..Default::default()
        });
        solver.add_hard(vec![1]);
        solver.add_soft(SoftClause::new(
            crate::SoftId(0),
            [nixie_sat::Lit::from_dimacs(-1)],
            Weight::from(3),
        ));
        assert_eq!(solver.solve().expect("search"), SlsResult::Satisfiable);
        assert!(solver.best_assignment().expect("valid model").get(1));
        assert_eq!(*solver.best_cost(), Weight::from(3));
        solver.add_hard(vec![-1]);
        assert!(solver.best_assignment().is_none());
        assert_eq!(solver.solve().expect("search"), SlsResult::Unknown);
    }
}

#[test]
fn invalid_literals_are_reported_before_allocating_assignments() {
    for raw in [0, i32::MIN] {
        let mut solver = SlsSolver::new();
        solver.add_hard(vec![raw]);
        assert!(matches!(solver.solve(), Err(SlsError::InvalidLiteral)));
        assert!(solver.best_assignment().is_none());
    }
}

#[test]
fn empty_clauses_and_invalid_probabilities_do_not_panic() {
    let mut solver = SlsSolver::new();
    solver.add_soft(SoftClause::new(SoftId(0), [], Weight::from(2)));
    assert_eq!(
        solver.solve().expect("constant objective"),
        SlsResult::Satisfiable
    );
    assert_eq!(*solver.best_cost(), Weight::from(2));
    solver.add_hard(vec![]);
    assert_eq!(
        solver.solve().expect("empty hard clause"),
        SlsResult::Unknown
    );
    assert!(solver.best_assignment().is_none());
    for probability in [f64::NAN, f64::INFINITY, -0.1, 1.1] {
        let mut solver = SlsSolver::with_config(SlsConfig {
            noise: probability,
            ..Default::default()
        });
        assert!(matches!(solver.solve(), Err(SlsError::InvalidConfig)));
    }
}
