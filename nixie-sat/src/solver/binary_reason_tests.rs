//! The contract the 2026-09-10 experiment broke, pinned.
//!
//! `Reason::Binary(Lit)` – storing a binary implication's other literal as
//! the reason instead of its clause – made conflict analysis drop
//! antecedents and learn over-strong clauses: satisfiable instances answered
//! `unsat`.  It was reverted before any commit and left no test behind
//! (`agent/memory/studies/2026-09-10-binary-reason-false-unsat.md`).  This
//! is that test: the reason of a literal a binary clause propagates is that
//! clause, so an analysis can always load the clause the trail cites
//! (issue #253).

use super::*;

#[test]
fn a_binary_implication_cites_its_clause_as_the_reason() {
    let mut solver = Solver::new();
    for _ in 0..2 {
        solver.new_var();
    }
    // `(p ∨ ¬q)` and the unit `q`: the binary alone is unit on `p`.
    solver.add_clause_dimacs(&[1, -2]);
    solver.add_clause_dimacs(&[2]);
    assert_eq!(solver.solve(), SolverResult::Sat);

    let p = Var::new(0);
    assert_eq!(solver.trail.lit_value(Lit::pos(p)), LBool::True);
    let Reason::Propagation(cid) = solver.trail.reason(p) else {
        panic!("p was propagated by a clause, so its reason is that clause");
    };
    let clause = solver
        .clauses
        .get(cid)
        .expect("the reason clause is stored");
    let mut lits: Vec<Lit> = clause.lits.to_vec();
    lits.sort_by_key(|l| l.code());
    assert_eq!(lits, vec![Lit::pos(p), Lit::neg(Var::new(1))]);
}

/// The other direction of the same implication: `¬p` propagates `q` from
/// `(p ∨ ¬q)`, and cites the same clause.
#[test]
fn the_contraposed_implication_cites_the_same_clause() {
    let mut solver = Solver::new();
    for _ in 0..2 {
        solver.new_var();
    }
    solver.add_clause_dimacs(&[1, -2]);
    solver.add_clause_dimacs(&[-1]);
    assert_eq!(solver.solve(), SolverResult::Sat);

    let Reason::Propagation(cid) = solver.trail.reason(Var::new(1)) else {
        panic!("q was propagated by a clause, so its reason is that clause");
    };
    let clause = solver
        .clauses
        .get(cid)
        .expect("the reason clause is stored");
    assert_eq!(clause.lits.len(), 2);
    assert!(clause.lits.contains(&Lit::neg(Var::new(1))));
}
