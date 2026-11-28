//! `compound_field_regressions`: tests for `model_builder`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn compound_fields_recompute_exact_values_instead_of_cached_defaults() {
    let solver = Solver::new();
    let mut tm = TermManager::new();
    let real = tm.sorts.real_sort;
    let x = tm.mk_var("x", real);
    let integer = tm.mk_int((num_bigint::BigInt::from(1) << 160usize) + 3);
    let three = tm.mk_int(3);
    let value = tm.mk_rdiv(integer, three);
    let one = tm.mk_real(num_rational::Rational64::from_integer(1));
    let compound = tm.mk_add([x, one]);
    let mut model = Model::new();
    model.set(x, value);
    model.set(compound, one);
    let folded = solver
        .scalar_value(compound, real, &model, &mut tm)
        .expect("folded Real");
    let exact =
        super::super::array_completion_certify::evaluate_closed_value_pure(&solver, folded, &tm)
            .expect("literal")
            .to_big()
            .expect("number");
    assert_eq!(
        exact,
        num_rational::BigRational::new((num_bigint::BigInt::from(1) << 160usize) + 6, 3.into())
    );
}
