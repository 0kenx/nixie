//! `tests`: tests for `model`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermId;

#[test]
fn test_empty_model() {
    let model = Model::new();
    assert!(model.is_empty());
    assert_eq!(model.num_assignments(), 0);
    assert_eq!(model.num_functions(), 0);
}

#[test]
fn test_bool_assignment() {
    let mut model = Model::new();
    let var = TermId(0);

    model.assign_bool(var, true);
    assert!(!model.is_empty());
    assert_eq!(model.num_assignments(), 1);

    let value = model.get_assignment(var);
    assert_eq!(value, Some(&ModelValue::Bool(true)));
}

#[test]
fn test_int_assignment() {
    let mut model = Model::new();
    let var = TermId(0);

    model.assign_int(var, BigInt::from(42));

    let value = model.get_assignment(var);
    assert_eq!(value, Some(&ModelValue::Int(BigInt::from(42))));
}

#[test]
fn test_real_assignment() {
    let mut model = Model::new();
    let var = TermId(0);

    let rational = BigRational::new(BigInt::from(3), BigInt::from(2));
    model.assign_real(var, rational.clone());

    let value = model.get_assignment(var);
    assert_eq!(value, Some(&ModelValue::Real(rational)));
}

#[test]
fn test_bitvec_assignment() {
    let mut model = Model::new();
    let var = TermId(0);

    model.assign_bitvec(var, 42, 8);

    let value = model.get_assignment(var);
    assert_eq!(
        value,
        Some(&ModelValue::BitVec {
            value: BigUint::from(42u32),
            width: 8
        })
    );
}

#[test]
fn test_bitvec_assignment_wider_than_64_bits() {
    let mut model = Model::new();
    let var = TermId(0);

    // 2^100 + 7 needs 101 bits; the old `u64` payload kept only the low
    // 64 (which is 7), turning a distinct value into a colliding one.
    let wide = (BigUint::one() << 100u32) + BigUint::from(7u32);
    model.assign_bitvec_big(var, wide.clone(), 128);

    assert_eq!(
        model.get_assignment(var),
        Some(&ModelValue::BitVec {
            value: wide,
            width: 128
        })
    );
}

#[test]
fn test_bitvec_values_are_reduced_to_their_width() {
    // 300 does not fit in 8 bits; the canonical unsigned reading is 44.
    assert_eq!(
        ModelValue::from_bitvec_bits(BigUint::from(300u32), 8),
        ModelValue::BitVec {
            value: BigUint::from(44u32),
            width: 8
        }
    );

    // A negative mathematical integer takes its two's-complement pattern.
    assert_eq!(
        ModelValue::from_bitvec_int(&BigInt::from(-1), 128),
        ModelValue::BitVec {
            value: bitvec_mask(128),
            width: 128
        }
    );

    // ... and that pattern is exactly 128 one-bits, not 64.
    assert_eq!(bitvec_mask(128).count_ones(), 128);
    assert_eq!(bitvec_mask(0), BigUint::from(0u32));
}

#[test]
fn test_as_bitvec_accessor() {
    let value = ModelValue::from_bitvec_bits(BigUint::from(9u32), 4);
    assert_eq!(value.as_bitvec(), Some((&BigUint::from(9u32), 4)));
    assert_eq!(ModelValue::Bool(true).as_bitvec(), None);
}

#[test]
fn test_function_interpretation() {
    let mut func = FunctionInterpretation::new();

    // Add f(0) = 1
    func.add_entry(
        vec![ModelValue::Int(BigInt::from(0))],
        ModelValue::Int(BigInt::from(1)),
    );

    // Add f(1) = 2
    func.add_entry(
        vec![ModelValue::Int(BigInt::from(1))],
        ModelValue::Int(BigInt::from(2)),
    );

    // Set default to 0
    func.set_default(ModelValue::Int(BigInt::from(0)));

    // Test evaluation
    assert_eq!(
        func.eval(&[ModelValue::Int(BigInt::from(0))]),
        Some(ModelValue::Int(BigInt::from(1)))
    );
    assert_eq!(
        func.eval(&[ModelValue::Int(BigInt::from(1))]),
        Some(ModelValue::Int(BigInt::from(2)))
    );
    assert_eq!(
        func.eval(&[ModelValue::Int(BigInt::from(5))]),
        Some(ModelValue::Int(BigInt::from(0)))
    );
}

#[test]
fn test_model_with_function() {
    let mut model = Model::new();
    let mut rodeo =
        crate::interner::Rodeo::with_hasher(crate::interner::FxBuildHasherDbg::default());
    let f_name = rodeo.get_or_intern("f");

    let mut func = FunctionInterpretation::with_default(ModelValue::Int(BigInt::from(0)));
    func.add_entry(
        vec![ModelValue::Int(BigInt::from(1))],
        ModelValue::Int(BigInt::from(10)),
    );

    model.add_function(f_name, func);

    assert_eq!(model.num_functions(), 1);
    assert!(model.get_function(f_name).is_some());

    let result = model.eval_function(f_name, &[ModelValue::Int(BigInt::from(1))]);
    assert_eq!(result, Some(ModelValue::Int(BigInt::from(10))));
}

#[test]
fn test_model_value_display() {
    assert_eq!(ModelValue::Bool(true).to_string(), "true");
    assert_eq!(ModelValue::Int(BigInt::from(42)).to_string(), "42");
    assert_eq!(
        ModelValue::from_bitvec_bits(BigUint::from(5u32), 4).to_string(),
        "#b0101"
    );
    // Display pads to the declared width even past 64 bits.
    let wide = ModelValue::from_bitvec_bits(BigUint::one() << 100u32, 128).to_string();
    assert_eq!(wide.len(), 2 + 128);
    assert!(wide.starts_with("#b0"));
    assert_eq!(wide.matches('1').count(), 1);
}

#[test]
fn test_multiple_assignments() {
    let mut model = Model::new();

    model.assign_bool(TermId(0), true);
    model.assign_int(TermId(1), BigInt::from(10));
    model.assign_bitvec(TermId(2), 255, 8);

    assert_eq!(model.num_assignments(), 3);

    let mut count = 0;
    for _ in model.assignments() {
        count += 1;
    }
    assert_eq!(count, 3);
}
