//! `tests`: tests for `portfolio`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_portfolio_creation() {
    let portfolio = Portfolio::default_config();
    assert_eq!(portfolio.config.num_parallel, 4);
}

#[test]
fn test_portfolio_select_tactics() {
    let portfolio = Portfolio::default_config();
    let features = FormulaFeatures::default();

    let tactics = portfolio.select_tactics(&features);
    assert_eq!(tactics.len(), 4);
}
