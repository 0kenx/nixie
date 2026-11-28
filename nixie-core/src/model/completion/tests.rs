//! `tests`: tests for `completion`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::model::Value;

/// `add_children` used to carry a partial `TermKind` match with a
/// `_ => {}` catch-all, so a variable underneath a `Select` (or a
/// `Store`, `Apply`, string op, FP op, quantifier body, datatype node,
/// ...) was never reached and silently stayed unassigned in the
/// "completed" model. It now delegates to the exhaustive `get_children`.
#[test]
fn complete_variables_reaches_variables_under_a_select() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let array_sort = manager.sorts.array(int_sort, int_sort);
    let arr = manager.mk_var("a", array_sort);
    let idx = manager.mk_var("i", int_sort);
    let select = manager.mk_select(arr, idx);

    let mut model = Model::new();
    let mut completion = ModelCompletion::new();
    completion.complete_variables(&mut model, select, &manager);

    assert!(
        model.has(idx),
        "the index variable under a Select must be completed"
    );
    assert!(
        model.has(arr),
        "the array variable under a Select must be completed"
    );
}

/// Semantic pin for the shapes the old partial match already covered.
#[test]
fn complete_variables_still_reaches_variables_under_a_conjunction() {
    let mut manager = TermManager::new();
    let bool_sort = manager.sorts.bool_sort;
    let p = manager.mk_var("p", bool_sort);
    let q = manager.mk_var("q", bool_sort);
    let conj = manager.mk_and(vec![p, q]);

    let mut model = Model::new();
    let mut completion = ModelCompletion::new();
    completion.complete_variables(&mut model, conj, &manager);

    assert_eq!(model.get(p), Some(&Value::Bool(false)));
    assert_eq!(model.get(q), Some(&Value::Bool(false)));
}

#[test]
fn test_completion_config() {
    let config = ModelCompletionConfig::default();
    assert!(config.use_minimal);
    assert!(config.complete_functions);
    assert!(config.complete_arrays);
}

#[test]
fn test_completion_creation() {
    let completion = ModelCompletion::new();
    assert_eq!(completion.num_completed(), 0);
}

#[test]
fn test_completion_reset() {
    let mut completion = ModelCompletion::new();
    completion.completed.insert(TermId::from(1u32));
    assert_eq!(completion.num_completed(), 1);

    completion.reset();
    assert_eq!(completion.num_completed(), 0);
}

// ── Item 3: Array completion + `complete_arrays` / `complete_functions`
// / `use_minimal` actually driving behaviour ─────────────────────────

/// `ValueFactory::default_value`'s new `Array` arm (see `factory.rs`)
/// makes an Array-sorted term completable end to end: `complete` used to
/// have no way to produce `Value::Array` at all, so `select`/`store` on a
/// completed model always errored with `"Select: expected array"`.
#[test]
fn test_complete_assigns_array_default_value() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let arr_sort = manager.sorts.array(int_sort, int_sort);
    let a = manager.mk_var("a", arr_sort);

    let mut model = Model::new();
    let mut completion = ModelCompletion::new();
    completion.complete(&mut model, &[a], &manager);

    match model.get(a) {
        Some(Value::Array(default, exceptions)) => {
            assert_eq!(**default, Value::Int(0));
            assert!(exceptions.is_empty());
        }
        other => panic!("expected Some(Value::Array(..)), got {other:?}"),
    }
    assert_eq!(completion.incomplete_terms().count(), 0);
}

/// `complete_arrays` was declared and never read: any value produced the
/// same behaviour. It must now actually gate Array-sorted completion.
#[test]
fn test_complete_arrays_false_leaves_array_terms_unassigned() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let arr_sort = manager.sorts.array(int_sort, int_sort);
    let a = manager.mk_var("a", arr_sort);

    let mut model = Model::new();
    let mut completion = ModelCompletion::with_config(ModelCompletionConfig {
        complete_arrays: false,
        ..ModelCompletionConfig::default()
    });
    completion.complete(&mut model, &[a], &manager);

    assert!(
        !model.has(a),
        "complete_arrays: false must leave the term unassigned"
    );
    assert!(completion.incomplete_terms().any(|t| t == a));

    // A non-Array sort in the same batch is unaffected by the flag.
    let x = manager.mk_var("x", int_sort);
    completion.complete(&mut model, &[x], &manager);
    assert_eq!(model.get(x), Some(&Value::Int(0)));
}

/// Same defect, same fix, for `complete_functions`: it must gate whether
/// an unassigned `Apply` (uninterpreted function application, or a
/// regex-lowered term) gets defaulted.
#[test]
fn test_complete_functions_false_leaves_apply_terms_unassigned() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let f_x = manager.mk_apply("f", [x], int_sort);

    let mut model = Model::new();
    let mut completion = ModelCompletion::with_config(ModelCompletionConfig {
        complete_functions: false,
        ..ModelCompletionConfig::default()
    });
    completion.complete(&mut model, &[f_x], &manager);

    assert!(!model.has(f_x));
    assert!(completion.incomplete_terms().any(|t| t == f_x));
}

/// `use_minimal` was declared and never read; it must now thread into the
/// internal `ValueFactory`'s `zero_numerics`.
#[test]
fn test_use_minimal_false_threads_into_value_factory() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);

    let mut model = Model::new();
    let mut completion = ModelCompletion::with_config(ModelCompletionConfig {
        use_minimal: false,
        ..ModelCompletionConfig::default()
    });
    completion.complete(&mut model, &[x], &manager);

    assert_eq!(model.get(x), Some(&Value::Int(1)));
}

/// A sort `ValueFactory::default_value` genuinely cannot default (here, a
/// datatype sort) must leave the term unassigned and recorded in
/// `incomplete_terms`, never panic and never fabricate a value.
#[test]
fn test_complete_records_incomplete_for_undefaultable_sort() {
    let mut manager = TermManager::new();
    let red = crate::sort::DataTypeConstructor {
        name: manager.sorts.intern_str("red"),
        selectors: smallvec::SmallVec::new(),
    };
    manager.sorts.declare_datatype("Color", vec![red]);
    let color_sort = manager.sorts.mk_datatype_sort("Color");
    let c = manager.mk_var("c", color_sort);

    let mut model = Model::new();
    let mut completion = ModelCompletion::new();
    completion.complete(&mut model, &[c], &manager);

    assert!(!model.has(c));
    assert!(completion.incomplete_terms().any(|t| t == c));
}
