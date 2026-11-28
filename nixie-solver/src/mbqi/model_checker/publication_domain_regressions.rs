//! `publication_domain_regressions`: tests for `model_checker`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn certification_never_replaces_a_boolean_default_per_quantifier() {
    let mut manager = TermManager::new();
    let sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", sort);
    let name = manager.intern_str("x");
    let symbol = manager.intern_str("p");
    let app = manager.mk_apply("p", vec![x], manager.sorts.bool_sort);
    let body = manager.mk_not(app);
    let q = QuantifiedFormula::new(body, smallvec::smallvec![(name, sort)], body, true);
    let mut model = CompletedModel::new();
    let mut interp =
        FunctionInterpretation::new(symbol, smallvec::smallvec![sort], manager.sorts.bool_sort);
    interp.else_value = Some(manager.mk_true());
    model.function_interps.insert(symbol, interp);
    let mut checker = ModelChecker::new();
    assert!(!matches!(
        checker.check(&q, &model, Some("QF_LIA"), &mut manager),
        ModelCheckOutcome::Satisfied
    ));
    assert!(ModelChecker::new().check_veto(&q, &model, Some("QF_LIA"), &mut manager));
}

#[test]
fn repeated_domain_points_cannot_certify_a_false_body() {
    let mut manager = TermManager::new();
    let name = manager.intern_str("PublicationDomain");
    let sort = manager.sorts.intern(SortKind::Uninterpreted(name));
    let a = manager.mk_var("a", sort);
    let b = manager.mk_var("b", sort);
    let sk = manager.mk_var("sk", sort);
    let name = manager.intern_str("x");
    let mut model = CompletedModel::new();
    model.table_domains.insert(sort, vec![a, b, a]);
    assert_eq!(model.table_domain(sort, &manager), Some(vec![a, b]));
    let body = manager.mk_false();
    let mut checker = ModelChecker::new();
    assert!(matches!(
        checker.aux_refute(
            body,
            &[(name, sort, sk)],
            &model,
            Some("QF_UF"),
            &mut manager
        ),
        Ok(SolverResult::Sat)
    ));
}
