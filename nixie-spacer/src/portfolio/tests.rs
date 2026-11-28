//! `tests`: tests for `portfolio`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::chc::{ChcSystem, PredicateApp};

#[test]
fn test_strategy_creation() {
    let aggressive = Strategy::aggressive();
    assert_eq!(aggressive.name, "aggressive");
    assert!(aggressive.time_budget.is_some());

    let conservative = Strategy::conservative();
    assert_eq!(conservative.name, "conservative");
    assert!(conservative.config.use_inductive_gen);
}

#[test]
fn test_portfolio_creation() {
    let portfolio = PortfolioSolver::new();
    assert_eq!(portfolio.strategy_count(), 3);

    let empty = PortfolioSolver::empty();
    assert_eq!(empty.strategy_count(), 0);
}

#[test]
fn test_portfolio_add_strategy() {
    let mut portfolio = PortfolioSolver::empty();
    portfolio.add_strategy(Strategy::balanced());
    assert_eq!(portfolio.strategy_count(), 1);
}

#[test]
#[ignore = "Requires complete arithmetic theory integration"]
fn test_portfolio_simple_safe() {
    let mut terms = TermManager::new();
    let mut system = ChcSystem::new();

    // Simple safe system: x = 0 => Inv(x), Inv(x) /\ x < 0 => false
    let inv = system.declare_predicate("Inv", [terms.sorts.int_sort]);
    let x = terms.mk_var("x", terms.sorts.int_sort);
    let zero = terms.mk_int(0);
    let init_constraint = terms.mk_eq(x, zero);

    system.add_init_rule(
        [("x".to_string(), terms.sorts.int_sort)],
        init_constraint,
        inv,
        [x],
    );

    let neg_constraint = terms.mk_lt(x, zero);
    system.add_query(
        [("x".to_string(), terms.sorts.int_sort)],
        [PredicateApp::new(inv, [x])],
        neg_constraint,
    );

    let portfolio = PortfolioSolver::new();
    let result = portfolio.solve_sequential(&mut terms, &system);

    assert!(result.is_ok());
    let portfolio_result = result.expect("test operation should succeed");
    assert_eq!(portfolio_result.result, SpacerResult::Safe);
    assert!(portfolio_result.strategies_tried > 0);
}

#[test]
fn test_portfolio_with_timeout() {
    let portfolio = PortfolioSolver::new().with_global_timeout(Duration::from_secs(30));

    assert!(portfolio.global_timeout.is_some());
    assert_eq!(
        portfolio.global_timeout.expect("timing operation failed"),
        Duration::from_secs(30)
    );
}
