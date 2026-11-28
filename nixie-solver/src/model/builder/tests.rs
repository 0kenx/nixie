//! `tests`: tests for `builder`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_model_creation() {
    let model = Model::new();
    assert!(model.bool_assignments.is_empty());
    assert!(model.theory_assignments.is_empty());
}

#[test]
fn test_bool_assignment() {
    let mut model = Model::new();
    let lit = Lit::from_dimacs(1);

    model.assign_bool(lit, true);

    assert_eq!(model.get_bool(lit), Some(true));
}

#[test]
fn test_theory_assignment() {
    let mut model = Model::new();

    model.assign_theory(0, Value::Int(42));

    assert_eq!(model.get_theory(0), Some(&Value::Int(42)));
}

#[test]
fn test_builder_creation() {
    let builder = ModelBuilder::new();
    assert_eq!(builder.stats().models_built, 0);
}

#[test]
fn test_build_model() {
    let mut builder = ModelBuilder::new();

    let bool_map = FxHashMap::default();
    let theory_models = vec![{
        let mut m = FxHashMap::default();
        m.insert(0, Value::Int(5));
        m
    }];

    let model = builder.build_model(&bool_map, theory_models);

    assert_eq!(model.get_theory(0), Some(&Value::Int(5)));
    assert_eq!(builder.stats().models_built, 1);
}

#[test]
fn test_validate() {
    let builder = ModelBuilder::new();
    let model = Model::new();

    assert!(builder.validate(&model));
}

#[test]
fn test_value_types() {
    let mut model = Model::new();

    model.assign_theory(0, Value::Bool(true));
    model.assign_theory(1, Value::Int(42));
    model.assign_theory(2, Value::Rational(3, 4));
    model.assign_theory(3, Value::BitVec(0xFF, 8));

    assert_eq!(model.get_theory(0), Some(&Value::Bool(true)));
    assert_eq!(model.get_theory(1), Some(&Value::Int(42)));
    assert_eq!(model.get_theory(2), Some(&Value::Rational(3, 4)));
    assert_eq!(model.get_theory(3), Some(&Value::BitVec(0xFF, 8)));
}
