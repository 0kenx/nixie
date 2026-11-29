//! `upstream034_repair_rollback`: tests for `model_builder`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn rejected_scalar_repair_restores_values_and_default_markers() {
    let mut tm = TermManager::new();
    let x = tm.mk_var("x", tm.sorts.int_sort);
    let y = tm.mk_var("y", tm.sorts.int_sort);
    let zero = tm.mk_int(0);
    let distinct_pair = tm.mk_eq(x, y);
    let pinned = tm.mk_eq(x, zero);
    let mut solver = Solver::new();
    let apart = solver.sat.new_var();
    let fixed = solver.sat.new_var();
    solver.atoms.term_to_var.insert(distinct_pair, apart);
    solver.atoms.term_to_var.insert(pinned, fixed);
    assert!(solver.sat.add_clause([nixie_sat::Lit::neg(apart)]));
    assert!(solver.sat.add_clause([nixie_sat::Lit::pos(fixed)]));
    assert_eq!(solver.sat.solve(), nixie_sat::SolverResult::Sat);
    let mut model = Model::new();
    model.set_default(x, zero);
    model.set_default(y, zero);
    model.set(pinned, tm.true_id);
    solver.separate_committed_disequalities(&mut model, &mut tm);
    assert_eq!(model.get(x), Some(zero));
    assert_eq!(model.get(y), Some(zero));
    assert!(model.is_defaulted(x));
    assert!(model.is_defaulted(y));
}

#[test]
fn scalar_real_repair_does_not_overflow_the_narrow_numerator() {
    let mut tm = TermManager::new();
    let x = tm.mk_var("x", tm.sorts.real_sort);
    let y = tm.mk_var("y", tm.sorts.real_sort);
    let value = tm.mk_real(num_rational::Rational64::from_integer(i64::MAX));
    let pair = tm.mk_eq(x, y);
    let mut solver = Solver::new();
    let atom = solver.sat.new_var();
    solver.atoms.term_to_var.insert(pair, atom);
    assert!(solver.sat.add_clause([nixie_sat::Lit::neg(atom)]));
    assert_eq!(solver.sat.solve(), nixie_sat::SolverResult::Sat);
    let mut model = Model::new();
    model.set_default(x, value);
    model.set_default(y, value);
    solver.separate_committed_disequalities(&mut model, &mut tm);
    let repaired = model.get(x).expect("value");
    let exact =
        super::super::array_completion_certify::evaluate_closed_value_pure(&solver, repaired, &tm)
            .expect("exact value")
            .to_big()
            .expect("number");
    assert_eq!(
        exact,
        num_rational::BigRational::from_integer(num_bigint::BigInt::from(i64::MAX) + 1)
    );
}
