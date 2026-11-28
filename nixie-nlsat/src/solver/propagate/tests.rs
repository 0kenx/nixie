//! `tests`: tests for `propagate`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::types::AtomKind;
use nixie_math::polynomial::Polynomial;
use num_rational::BigRational;

// Regression test for the item: `theory_propagate` previously called
// `self.assignment.assign(lit, Justification::Theory)` without a
// matching `self.propagation_queue.push(lit)` (unlike every other
// assignment path in this solver, e.g. `Self::propagate`'s own unit
// propagation). That meant a clause watching the theory-derived literal
// was never re-examined by BCP, so a consequence that should have
// followed immediately (a unit propagation or a conflict) could be
// silently missed.
#[test]
fn test_theory_propagate_enqueues_derived_literal_for_bcp() {
    let mut solver = NlsatSolver::new();
    let x = solver.new_arith_var();

    // Atom: x > 0. Its boolean variable starts Undef; theory_propagate
    // must derive its truth value once `x`'s arithmetic value is known.
    let poly = Polynomial::from_var(x);
    let atom_id = solver.new_ineq_atom(poly, AtomKind::Gt);
    let lit_true = solver.atom_literal(atom_id, true);

    // Fix x = 1 directly (bypassing decision machinery), as a
    // unit-level test of `theory_propagate` in isolation.
    solver
        .assignment
        .set_arith(x, BigRational::from_integer(1.into()));

    assert!(solver.propagation_queue.is_empty());

    let result = solver.theory_propagate();
    assert!(
        matches!(result, TheoryPropagation::Ok),
        "no theory conflict expected: {result:?}"
    );

    // x = 1 > 0, so the atom evaluates true: theory_propagate must both
    // (a) actually assign the literal...
    assert!(solver.assignment.bool_value(lit_true.var()).is_true());
    // ...and (b) enqueue it for BCP -- otherwise any clause watching
    // this literal (or its negation) is never re-examined.
    assert!(
        solver.propagation_queue.contains(&lit_true),
        "theory-propagated literal must be enqueued for BCP: queue = {:?}",
        solver.propagation_queue
    );
}

// End-to-end regression: a clause whose unit-propagation consequence
// depends on a theory-derived literal must actually fire. `x > 0` is
// asserted (forcing the atom's literal true only via theory evaluation
// of the arithmetic decision, not via a direct boolean assertion), and
// a second clause `(¬(x > 0) ∨ y)` requires `y` to become true as a
// consequence -- reachable only if BCP sees the theory-propagated
// literal.
#[test]
fn test_theory_propagated_literal_drives_dependent_clause_via_bcp() {
    let mut solver = NlsatSolver::new();
    let x = solver.new_arith_var();

    let poly = Polynomial::from_var(x);
    let atom_x_gt_0 = solver.new_ineq_atom(poly, AtomKind::Gt);
    let lit_x_gt_0 = solver.atom_literal(atom_x_gt_0, true);

    // Assert x > 0 as a fact, but only indirectly: force it through the
    // arithmetic value and let theory evaluation derive the literal.
    solver
        .assignment
        .set_arith(x, BigRational::from_integer(1.into()));

    // A second atom `y`, whose underlying arithmetic variable is
    // deliberately left unassigned: `can_evaluate_atom` will therefore
    // skip it in `theory_propagate`, so its boolean literal can only be
    // pinned by BCP via the clause below, never by theory evaluation.
    let y_var = solver.new_arith_var();
    let atom_y = solver.new_ineq_atom(Polynomial::from_var(y_var), AtomKind::Gt);
    let lit_y = solver.atom_literal(atom_y, true);

    // Clause: ¬(x > 0) ∨ y  -- i.e. if x > 0 holds, y must hold too.
    solver.add_clause(vec![lit_x_gt_0.negate(), lit_y]);

    assert!(solver.propagation_queue.is_empty());
    let theory_result = solver.theory_propagate();
    assert!(
        matches!(theory_result, TheoryPropagation::Ok),
        "no theory conflict expected: {theory_result:?}"
    );

    // The literal must be queued (see the previous test) so that
    // running BCP now sees it and fires the pending unit propagation.
    let bcp_result = solver.propagate();
    assert!(matches!(bcp_result, PropagationResult::Ok));

    assert!(
        solver.assignment.bool_value(lit_y.var()).is_true(),
        "the clause (¬(x>0) ∨ y) must have unit-propagated y once BCP \
             saw the theory-derived (x>0) literal"
    );
}
