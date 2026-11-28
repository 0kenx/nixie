//! `tests`: tests for `rc2_enhanced`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn lit(var: u32, positive: bool) -> Lit {
    let v = Var::new(var);
    if positive { Lit::pos(v) } else { Lit::neg(v) }
}

#[test]
fn test_enhanced_rc2_config_default() {
    let config = EnhancedRc2Config::default();
    assert_eq!(config.stratification, StratificationStrategy::Binary);
    assert!(config.enable_core_trimming);
    assert!(config.enable_disjoint_cores);
}

#[test]
fn test_stratification_strategy() {
    assert_eq!(
        StratificationStrategy::default(),
        StratificationStrategy::Binary
    );
}

#[test]
fn test_enhanced_rc2_creation() {
    let solver = EnhancedRc2Solver::new();
    assert_eq!(solver.stats().cores_found, 0);
    assert_eq!(solver.cost(), &Weight::zero());
}

#[test]
fn test_add_hard_clause() {
    let mut solver = EnhancedRc2Solver::new();
    solver.add_hard([lit(0, true), lit(1, false)]);

    assert!(solver.next_var >= 2);
}

#[test]
fn test_add_soft_clause() {
    let mut solver = EnhancedRc2Solver::new();
    solver.add_soft([lit(0, true)], Weight::one());

    assert_eq!(solver.soft_clauses.len(), 1);
    assert_eq!(solver.next_soft_id, 1);
}
