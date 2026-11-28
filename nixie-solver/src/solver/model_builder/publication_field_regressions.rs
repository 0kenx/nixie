//! `publication_field_regressions`: tests for `model_builder`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_rational::Rational64;

#[test]
fn scalar_fields_preserve_integrality_and_declared_sorts() {
    let solver = Solver::new();
    let mut manager = TermManager::new();
    let sort = manager.sorts.int_sort;
    let field = manager.mk_var("field", sort);
    let mut model = Model::new();
    let fraction = manager.mk_real(Rational64::new(1, 2));
    model.set(field, fraction);
    assert!(
        solver
            .scalar_value(field, sort, &model, &mut manager)
            .is_none()
    );
    let integer = manager.mk_real(Rational64::from_integer(3));
    model.set(field, integer);
    let expected = manager.mk_int(3);
    assert_eq!(
        solver.scalar_value(field, sort, &model, &mut manager),
        Some(expected)
    );
    model.set(field, manager.true_id);
    assert!(
        solver
            .scalar_value(field, sort, &model, &mut manager)
            .is_none()
    );
}
