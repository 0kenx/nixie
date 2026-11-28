//! `tests`: tests for `decide`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::types::RootAtom;

// Regression test for the item: when a root atom's index references a
// root that doesn't exist for the current substitution (here, `x^2 + 1`
// has zero real roots at all, so root index 1 never exists), the
// *positive* assertion `x = root[1](x^2+1)` can never hold for any x
// (correctly empty), but its negation `x != root[1](x^2+1)` is
// vacuously true for every x -- the feasible region must be the full
// real line, not empty too.
#[test]
fn test_root_atom_missing_root_negated_yields_full_set_not_empty() {
    let solver = NlsatSolver::new();
    let x: Var = 0;

    // x^2 + 1: no real roots.
    let x_poly = Polynomial::from_var(x);
    let poly = Polynomial::add(
        &Polynomial::mul(&x_poly, &x_poly),
        &Polynomial::constant(BigRational::one()),
    );

    let root_atom = RootAtom::new(AtomKind::RootEq, x, 1, poly);
    let atom = Atom::Root(root_atom);

    // Positive polarity: no such root exists, so nothing can satisfy
    // `x = root[1](p)` -- correctly empty.
    let positive_region = solver.atom_constraint_on_var(&atom, x, true);
    assert!(
        positive_region.is_empty(),
        "positive root-atom assertion referencing a nonexistent root \
             must be infeasible"
    );

    // Negated polarity: the (unsatisfiable) positive assertion's
    // negation is vacuously true everywhere.
    let negated_region = solver.atom_constraint_on_var(&atom, x, false);
    assert!(
        negated_region.is_reals(),
        "negated root-atom assertion referencing a nonexistent root must \
             be the full real line, not empty: {negated_region:?}"
    );
}

// Same scenario but for an inequality root-atom kind (RootLt), to cover
// more than just the RootEq branch's point/complement pairing.
#[test]
fn test_root_atom_missing_root_negated_yields_full_set_not_empty_for_inequality() {
    let solver = NlsatSolver::new();
    let x: Var = 0;

    let x_poly = Polynomial::from_var(x);
    let poly = Polynomial::add(
        &Polynomial::mul(&x_poly, &x_poly),
        &Polynomial::constant(BigRational::one()),
    );

    let root_atom = RootAtom::new(AtomKind::RootLt, x, 1, poly);
    let atom = Atom::Root(root_atom);

    let positive_region = solver.atom_constraint_on_var(&atom, x, true);
    assert!(positive_region.is_empty());

    let negated_region = solver.atom_constraint_on_var(&atom, x, false);
    assert!(
        negated_region.is_reals(),
        "negated inequality root-atom assertion referencing a nonexistent \
             root must be the full real line, not empty: {negated_region:?}"
    );
}
