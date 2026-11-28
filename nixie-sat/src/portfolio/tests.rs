//! `tests`: tests for `portfolio`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_portfolio_config() {
    let config = PortfolioConfig::focused(0);
    assert_eq!(config.id, 0);
    assert!(config.name.contains("Focused"));
}

#[test]
fn test_portfolio_solver_creation() {
    let mut portfolio = PortfolioSolver::new(4);
    portfolio.generate_default_portfolio();
    assert_eq!(portfolio.configs().len(), 4);
}

#[test]
fn test_portfolio_default() {
    let portfolio = PortfolioSolver::default();
    assert!(!portfolio.configs().is_empty());
}

#[test]
fn test_portfolio_stats() {
    let mut stats = PortfolioStats::new();
    assert_eq!(stats.total_solves, 0);

    stats.record(None); // Timeout
    assert_eq!(stats.timeouts, 1);
}

#[test]
fn test_simple_sat_parallel() {
    let mut portfolio = PortfolioSolver::new(2);
    portfolio.generate_default_portfolio();
    portfolio.set_timeout(Duration::from_secs(5));

    // Simple SAT formula: (x0 ∨ x1)
    let clauses = vec![vec![Lit::pos(Var(0)), Lit::pos(Var(1))]];

    let result = portfolio.solve(clauses, 2);
    assert!(result.is_some());

    if let Some(r) = result {
        assert!(matches!(r.result, SolverResult::Sat));
    }
}
