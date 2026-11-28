//! `tests`: tests for `sat_integration`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_proof_recording_solver_creation() {
    let solver = ProofRecordingSolver::new();
    assert!(solver.get_proof().is_none());
}

#[test]
fn test_enable_proof() {
    let mut solver = ProofRecordingSolver::new();
    solver.enable_proof();
    assert!(solver.get_proof().is_some());
}

#[test]
fn test_disable_proof() {
    let mut solver = ProofRecordingSolver::new();
    solver.enable_proof();
    solver.disable_proof();
    assert!(solver.get_proof().is_none());
}

#[test]
fn test_take_proof() {
    let mut solver = ProofRecordingSolver::new();
    solver.enable_proof();

    let proof = solver.take_proof();
    assert!(proof.is_some());
    assert!(solver.get_proof().is_none());
}
