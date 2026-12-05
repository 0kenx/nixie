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

/// The evaluator's arithmetic is exact past `i64`: its `Rational64` folds
/// used to add, subtract and multiply unchecked, so a model value near the
/// `i64` range's end wrapped in a release build (`(* 2^62 2)` became
/// `i64::MIN`, and a body trusting it flipped) and panicked in a checked
/// one. The `TermManager` constructors fold those exactly.
#[test]
fn evaluator_arithmetic_is_exact_past_i64() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let two = manager.mk_int(2);
    let min = manager.mk_int(i64::MIN);
    let big = BigInt::from(1i64 << 62);
    let huge = manager.mk_int(BigInt::from(1i128 << 63));
    let mut model = CompletedModel::new();
    model.assignments.insert(x, manager.mk_int(big));
    let (none, no_else) = (FxHashSet::default(), FxHashMap::default());
    let int_of = |term: TermId, model: &CompletedModel, manager: &mut TermManager| {
        let t = CompletionEval::run(term, model, &none, &no_else, manager).unwrap();
        match manager.get(t).map(|n| &n.kind) {
            Some(TermKind::IntConst(v)) => v.clone(),
            other => panic!("expected IntConst, got {other:?}"),
        }
    };
    // x = 2^62: 2^62 · 2 = 2^63, 2^62 + 2^62 = 2^63.
    assert_eq!(
        int_of(manager.mk_mul([x, two]), &model, &mut manager),
        BigInt::from(1i128 << 63)
    );
    assert_eq!(
        int_of(manager.mk_add([x, x]), &model, &mut manager),
        BigInt::from(1i128 << 63)
    );
    // x = 2^63: x - i64::MIN.
    model.assignments.insert(x, huge);
    assert_eq!(
        int_of(manager.mk_sub(x, min), &model, &mut manager),
        BigInt::from(1i128 << 63) - BigInt::from(i64::MIN)
    );
    // -i64::MIN = 2^63.
    assert_eq!(
        int_of(manager.mk_neg(min), &model, &mut manager),
        BigInt::from(1i128 << 63)
    );
}
