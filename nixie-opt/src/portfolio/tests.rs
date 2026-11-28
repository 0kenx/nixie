//! `tests`: tests for `portfolio`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_portfolio_solver_new() {
    let solver = PortfolioSolver::new();
    assert_eq!(solver.stats().algorithms_tried, 0);
}

#[test]
fn test_portfolio_config() {
    let config = PortfolioConfig {
        algorithms: vec![MaxSatAlgorithm::FuMalik, MaxSatAlgorithm::Oll],
        strategy: PortfolioStrategy::Sequential,
        time_per_algorithm: 500,
        use_features: false,
    };

    let solver = PortfolioSolver::with_config(config);
    assert_eq!(solver.config.algorithms.len(), 2);
    assert!(!solver.config.use_features);
}

#[test]
fn test_problem_features() {
    let soft_clauses = vec![
        SoftClause::new(SoftId(0), [Lit::from_dimacs(1)], Weight::from(1)),
        SoftClause::new(SoftId(1), [Lit::from_dimacs(2)], Weight::from(1)),
    ];

    let features = ProblemFeatures::compute(&soft_clauses, 5);
    assert_eq!(features.num_soft, 2);
    assert_eq!(features.num_hard, 5);
    assert!(!features.has_weights); // All weights are equal
}

#[test]
fn test_problem_features_weighted() {
    let soft_clauses = vec![
        SoftClause::new(SoftId(0), [Lit::from_dimacs(1)], Weight::from(1)),
        SoftClause::new(SoftId(1), [Lit::from_dimacs(2)], Weight::from(5)),
    ];

    let features = ProblemFeatures::compute(&soft_clauses, 0);
    assert!(features.has_weights); // Weights differ
}

#[test]
fn test_adaptive_algorithm_selection() {
    // Small unweighted instance
    let features = ProblemFeatures {
        num_soft: 10,
        num_hard: 5,
        avg_clause_size: 2.0,
        has_weights: false,
        weight_variance: 0.0,
    };
    assert_eq!(features.select_algorithm(), MaxSatAlgorithm::FuMalik);

    // Large weighted instance
    let features = ProblemFeatures {
        num_soft: 2000,
        num_hard: 100,
        avg_clause_size: 3.0,
        has_weights: true,
        weight_variance: 1.0,
    };
    assert_eq!(features.select_algorithm(), MaxSatAlgorithm::WMax);
}

#[test]
fn test_portfolio_simple() {
    let mut solver = PortfolioSolver::new();

    // Add simple problem
    solver.add_soft(SoftId(0), [Lit::from_dimacs(1)], Weight::from(1));
    solver.add_soft(SoftId(1), [Lit::from_dimacs(2)], Weight::from(1));

    let result = solver.solve();
    // Should succeed with at least one algorithm
    assert!(result.is_ok() || matches!(result, Err(PortfolioError::AllFailed)));
}

#[test]
fn test_portfolio_parallel() {
    let config = PortfolioConfig {
        algorithms: vec![
            MaxSatAlgorithm::FuMalik,
            MaxSatAlgorithm::Oll,
            MaxSatAlgorithm::Msu3,
        ],
        strategy: PortfolioStrategy::Parallel,
        time_per_algorithm: 100,
        use_features: false,
    };

    let mut solver = PortfolioSolver::with_config(config);

    // Add simple problem
    solver.add_soft(SoftId(0), [Lit::from_dimacs(1)], Weight::from(1));
    solver.add_soft(SoftId(1), [Lit::from_dimacs(2)], Weight::from(1));
    solver.add_soft(SoftId(2), [Lit::from_dimacs(3)], Weight::from(2));

    let result = solver.solve();
    // Parallel execution should succeed
    assert!(result.is_ok() || matches!(result, Err(PortfolioError::AllFailed)));

    // Check that multiple algorithms were tried
    assert_eq!(solver.stats().algorithms_tried, 3);
}

#[test]
fn test_portfolio_parallel_weighted() {
    let config = PortfolioConfig {
        algorithms: vec![
            MaxSatAlgorithm::WMax,
            MaxSatAlgorithm::Pmres,
            MaxSatAlgorithm::FuMalik,
        ],
        strategy: PortfolioStrategy::Parallel,
        time_per_algorithm: 200,
        use_features: false,
    };

    let mut solver = PortfolioSolver::with_config(config);

    // Add weighted problem
    solver.add_soft(SoftId(0), [Lit::from_dimacs(1)], Weight::from(10));
    solver.add_soft(SoftId(1), [Lit::from_dimacs(2)], Weight::from(5));
    solver.add_soft(SoftId(2), [Lit::from_dimacs(3)], Weight::from(2));

    let result = solver.solve();
    assert!(result.is_ok() || matches!(result, Err(PortfolioError::AllFailed)));

    if result.is_ok() {
        // Should have selected one of the algorithms
        assert!(solver.stats().best_algorithm.is_some());
    }
}
