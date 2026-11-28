//! `tests`: tests for `pmres_enhanced`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn lit(var: u32, positive: bool) -> Lit {
    let v = Var::new(var);
    if positive { Lit::pos(v) } else { Lit::neg(v) }
}

#[test]
fn test_pmres_config_default() {
    let config = PmresConfig::default();
    assert!(config.enable_proof_refinement);
    assert!(config.enable_subformula_extraction);
}

#[test]
fn test_pmres_creation() {
    let solver = PmresSolver::new();
    assert_eq!(solver.stats().cores_analyzed, 0);
    assert_eq!(solver.cost(), &Weight::zero());
}

#[test]
fn test_proof_trace_creation() {
    let trace = ProofTrace::new();
    assert_eq!(trace.depth(), 0);
    assert_eq!(trace.num_steps(), 0);
}

#[test]
fn test_proof_trace_add_step() {
    let mut trace = ProofTrace::new();

    trace.add_step(0, 1, Var::new(0), vec![lit(1, true)]);
    trace.add_step(2, 3, Var::new(1), vec![lit(2, false)]);

    assert_eq!(trace.num_steps(), 2);
    assert_eq!(trace.depth(), 2);
}

#[test]
fn test_pmres_add_clauses() {
    let mut solver = PmresSolver::new();

    solver.add_hard([lit(0, true), lit(1, true)]);
    solver.add_soft([lit(2, false)], Weight::one());

    assert_eq!(solver.soft_clauses.len(), 1);
    assert!(solver.next_var >= 3);
}
