//! `malformed_core_regression`: tests for `model_builder`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn out_of_scope_core_indices_invalidate_the_artifact() {
    let mut solver = Solver::new();
    solver.outcome.produce_unsat_cores = true;
    let mut core = UnsatCore::new();
    core.indices.push(u32::MAX);
    solver.outcome.unsat_core = Some(core);
    let mut manager = TermManager::new();
    assert!(solver.minimize_unsat_core(&mut manager).is_none());
    assert!(solver.get_unsat_core().is_none());
}
