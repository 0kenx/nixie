//! `tests`: tests for `portfolio`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_portfolio_config_default() {
    let config = PortfolioConfig::default();
    assert!(config.num_solvers > 0);
    assert!(config.enable_sharing);
}

#[test]
fn test_solver_variants() {
    let variants = PortfolioSolver::default_variants(4);
    assert_eq!(variants.len(), 4);
    assert_eq!(variants[0], SolverVariant::Default);
}

#[test]
fn test_portfolio_solver_creation() {
    let solver = PortfolioSolver::default_config();
    assert_eq!(solver.stats().runs, 0);
}
