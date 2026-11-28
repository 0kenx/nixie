//! `uf_eval_tests`: tests for `validation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::sort::SortId;

fn uninterpreted_sort(manager: &mut TermManager) -> SortId {
    let name = manager.intern_str("S");
    manager
        .sorts
        .intern(crate::sort::SortKind::Uninterpreted(name))
}

#[test]
fn apply_evaluates_from_model_lookup() {
    let mut manager = TermManager::new();
    let sort = uninterpreted_sort(&mut manager);
    let a = manager.mk_var("a", sort);
    let f_a = manager.mk_apply("f", [a], sort);

    // Without an assignment the application is unevaluable (fail
    // closed), never a default.
    let empty = Model::new();
    assert_eq!(eval_term(f_a, &manager, &empty), None);

    // With per-application assignments the table evaluates.
    let mut model = Model::new();
    model.assign_uninterpreted(a, sort, 0);
    model.assign_uninterpreted(f_a, sort, 7);
    assert_eq!(
        eval_term(f_a, &manager, &model),
        Some(ModelValue::Uninterpreted { sort, id: 7 })
    );
    // The constant itself also looks up.
    assert_eq!(
        eval_term(a, &manager, &model),
        Some(ModelValue::Uninterpreted { sort, id: 0 })
    );
}

#[test]
fn distinct_over_uninterpreted_witnesses() {
    let mut manager = TermManager::new();
    let sort = uninterpreted_sort(&mut manager);
    let a = manager.mk_var("a", sort);
    let b = manager.mk_var("b", sort);
    let c = manager.mk_var("c", sort);

    let mut model = Model::new();
    model.assign_uninterpreted(a, sort, 0);
    model.assign_uninterpreted(b, sort, 0); // same element as a
    model.assign_uninterpreted(c, sort, 1);

    let d = manager.mk_distinct([a, b, c]);
    assert_eq!(
        eval_term(d, &manager, &model),
        Some(ModelValue::Bool(false)), // a and b denote one element
    );

    let d2 = manager.mk_distinct([a, c]);
    assert_eq!(
        eval_term(d2, &manager, &model),
        Some(ModelValue::Bool(true))
    );

    // Singleton distinct is trivially true; unevaluated operands are
    // never guessed.
    let d3 = manager.mk_distinct([a]);
    assert_eq!(
        eval_term(d3, &manager, &model),
        Some(ModelValue::Bool(true))
    );
    let orphan = manager.mk_var("orphan", sort);
    let d4 = manager.mk_distinct([a, orphan]);
    assert_eq!(eval_term(d4, &manager, &model), None);
}

#[test]
fn distinct_mixed_concrete_kinds() {
    let mut manager = TermManager::new();
    let one = manager.mk_int(1);
    let two = manager.mk_int(2);
    let d = manager.mk_distinct([one, two]);
    assert_eq!(
        eval_term(d, &manager, &Model::new()),
        Some(ModelValue::Bool(true))
    );

    let one_again = manager.mk_int(1);
    let d2 = manager.mk_distinct([one, one_again, two]);
    assert_eq!(
        eval_term(d2, &manager, &Model::new()),
        Some(ModelValue::Bool(false))
    );
}
