//! `boundary_tests`: tests for `affine`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn all_twenty_two_coefficients_and_shared_budget_are_checked() {
    let mut manager = TermManager::new();
    let sort = manager.sorts.binary_field(7u32.into()).unwrap();
    let field = manager.sorts.get(sort).unwrap().finite_field().unwrap();
    let target = manager.mk_ff_const(field, 2.into()).unwrap();
    let vars: Vec<_> = (0..11)
        .map(|i| manager.mk_var(&format!("x{i}"), sort))
        .collect();
    let assertions: Vec<_> = vars
        .iter()
        .map(|&x| {
            let square = manager.mk_ff_mul([x, x]).unwrap();
            manager.mk_eq(square, target)
        })
        .collect();
    let binary = manager.sorts.field_desc(field).unwrap().binary().unwrap();
    let mut budget = 100_000;
    let outcome = check(&manager, field, binary, &vars, &assertions, &mut budget).unwrap();
    let FfOutcome::Model(model) = outcome else {
        panic!("{outcome:?}");
    };
    validate_model(&manager, field, &assertions, &model).unwrap();
    assert!(
        vars.iter()
            .all(|&v| model.value_of(v) == Some(&BigUint::from(3u8)))
    );
    let used = 100_000 - budget;
    for limit in [0, 1, used - 1] {
        assert!(matches!(
            check(&manager, field, binary, &vars, &assertions, &mut { limit }),
            Some(FfOutcome::OutOfBudget { .. })
        ));
    }
    assert!(matches!(
        check(&manager, field, binary, &vars, &assertions, &mut { used }),
        Some(FfOutcome::Model(_))
    ));
}

#[test]
fn nonlinear_and_disequality_fallback_do_not_reset_the_work_budget() {
    let mut manager = TermManager::new();
    let sort = manager.sorts.binary_field(7u32.into()).unwrap();
    let field = manager.sorts.get(sort).unwrap().finite_field().unwrap();
    let x = manager.mk_var("x", sort);
    let y = manager.mk_var("y", sort);
    let one = manager.mk_ff_const(field, 1.into()).unwrap();
    let product = manager.mk_ff_mul([x, y]).unwrap();
    let cube = manager.mk_ff_mul([x, x, x]).unwrap();
    let eq = manager.mk_eq(x, one);
    let neq = manager.mk_not(eq);
    for assertion in [manager.mk_eq(product, one), manager.mk_eq(cube, one), neq] {
        let vars = collect_field_variables(&manager, field, &[assertion]).unwrap();
        let binary = manager.sorts.field_desc(field).unwrap().binary().unwrap();
        let mut budget = 10_000;
        assert!(check(&manager, field, binary, &vars, &[assertion], &mut budget).is_none());
        assert!(budget < 10_000);
        let FfOutcome::Model(model) = super::super::check(&manager, field, &[assertion], 10_000)
        else {
            panic!("fallback lost a satisfiable goal");
        };
        validate_model(&manager, field, &[assertion], &model).unwrap();
    }
}
