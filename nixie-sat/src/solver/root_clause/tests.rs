//! `tests`: tests for `root_clause`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn restored_pure_clauses_survive_the_scope_that_reintroduced_them() {
    let mut solver = Solver::new();
    solver.ensure_vars(3);
    solver.add_clause_dimacs(&[1, 2]);
    solver.add_clause_dimacs(&[1, 3]);
    solver.inprocess();
    assert!(
        solver
            .recon
            .pure_literal_reconstruction
            .contains(&Lit::from_dimacs(1))
    );
    solver.push();
    solver.add_clause_dimacs(&[-1]);
    assert_eq!(solver.solve(), SolverResult::Sat);
    solver.pop();
    // Reconstruction obligations were permanently voided. Their restored
    // clauses must be permanent too, not lost along with the first -x.
    solver.add_clause_dimacs(&[-1]);
    solver.add_clause_dimacs(&[-2]);
    assert_eq!(solver.solve(), SolverResult::Unsat);
}

#[test]
fn restoration_finishes_after_a_scoped_conflict() {
    let mut solver = Solver::new();
    solver.ensure_vars(3);
    // State after pure elimination at base: both clauses were retired by x.
    solver
        .recon
        .pure_literal_reconstruction
        .push(Lit::from_dimacs(1));
    solver.recon.pure_deleted_clauses.push((
        Lit::from_dimacs(1),
        vec![
            smallvec::smallvec![Lit::from_dimacs(1), Lit::from_dimacs(2)],
            smallvec::smallvec![Lit::from_dimacs(1), Lit::from_dimacs(3)],
        ],
    ));
    solver.push();
    solver.add_clause_dimacs(&[-2]);
    solver.add_clause_dimacs(&[-3]);
    // A pre-existing scoped conflict must not abort restoration halfway.
    solver.add_clause([]);
    solver.add_clause_dimacs(&[-1]);
    assert_eq!(solver.solve(), SolverResult::Unsat);
    solver.pop();
    // Check both obligations separately after removing the temporary facts.
    for other in [-2, -3] {
        solver.push();
        solver.add_clause_dimacs(&[-1]);
        solver.add_clause_dimacs(&[other]);
        assert_eq!(solver.solve(), SolverResult::Unsat);
        solver.pop();
    }
    assert_eq!(solver.solve(), SolverResult::Sat);
}

#[test]
fn restoration_closure_uses_a_heap_worklist() {
    let mut solver = Solver::new();
    const N: usize = 2_000;
    solver.ensure_vars(N);
    for i in 0..N - 1 {
        let x = Lit::pos(Var::new(i as u32));
        let next = Lit::neg(Var::new(i as u32 + 1));
        solver.recon.pure_literal_reconstruction.push(x);
        solver
            .recon
            .pure_deleted_clauses
            .push((x, vec![smallvec::smallvec![x, next]]));
    }
    solver.push();
    solver.add_clause_at_root([Lit::neg(Var::new(0))]);
    solver.pop();
    solver.add_clause([Lit::pos(Var::new(N as u32 - 1))]);
    assert_eq!(solver.solve(), SolverResult::Unsat);
    assert!(solver.recon.pure_deleted_clauses.is_empty());
}
