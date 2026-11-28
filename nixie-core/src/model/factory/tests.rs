//! `tests`: tests for `factory`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermManager;

/// `default_value` unrolls nested array sorts with a loop. It returns
/// `Option`, whose `None` means "cannot default this sort" – not an error
/// channel a depth cap could report through – so recursing here could only
/// abort the process, and `SortManager::array` is `pub` and interns in
/// constant stack, so nothing bounds the depth an embedder can build.
///
/// Runs on a 1 MiB stack; the assertion is that the call returns.
#[test]
fn default_value_survives_a_deeply_nested_array_sort() {
    let handle = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(|| {
            let mut manager = TermManager::new();
            let int_sort = manager.sorts.int_sort;
            let mut sort = int_sort;
            for _ in 0..100_000 {
                sort = manager.sorts.array(int_sort, sort);
            }
            let mut factory = ValueFactory::new();
            let value = factory.default_value(sort, &manager.sorts);
            // Count the array levels without recursing either.
            let mut levels = 0usize;
            let mut node = value.as_ref();
            while let Some(Value::Array(default, _)) = node {
                levels += 1;
                node = Some(default.as_ref());
            }
            (levels, matches!(node, Some(Value::Int(0))))
        })
        .expect("spawn");
    let (levels, innermost_is_int_zero) = handle.join().expect("worker thread must not overflow");
    assert_eq!(levels, 100_000);
    assert!(innermost_is_int_zero);
}

/// Semantic pin: a shallow array sort defaults exactly as the recursive
/// version did, and a custom default still short-circuits at every level.
#[test]
fn default_value_matches_the_recursive_behaviour_for_shallow_sorts() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;
    let inner = manager.sorts.array(int_sort, bool_sort);
    let outer = manager.sorts.array(bool_sort, inner);

    let mut factory = ValueFactory::new();
    assert_eq!(
        factory.default_value(outer, &manager.sorts),
        Some(Value::Array(
            Box::new(Value::Array(Box::new(Value::Bool(false)), Vec::new())),
            Vec::new()
        ))
    );

    // A custom default registered for the *inner* array sort replaces
    // that whole level, exactly as it did when the recursion consulted
    // `custom_defaults` on entry to each call.
    let mut factory = ValueFactory::new();
    factory.set_custom_default(inner, Value::Int(42));
    assert_eq!(
        factory.default_value(outer, &manager.sorts),
        Some(Value::Array(Box::new(Value::Int(42)), Vec::new()))
    );
}

#[test]
fn test_factory_creation() {
    let factory = ValueFactory::new();
    assert_eq!(factory.config.default_bv_width, 32);
    assert!(factory.config.zero_numerics);
}

#[test]
fn test_default_bool() {
    let factory = ValueFactory::new();
    assert_eq!(factory.default_bool(), Value::Bool(false));
}

#[test]
fn test_default_int() {
    let factory = ValueFactory::new();
    assert_eq!(factory.default_int(), Value::Int(0));
}

#[test]
fn test_default_rational() {
    let factory = ValueFactory::new();
    assert_eq!(
        factory.default_rational(),
        Value::Rational(Rational64::from_integer(0))
    );
}

#[test]
fn test_default_bitvec() {
    let factory = ValueFactory::new();
    assert_eq!(factory.default_bitvec(8), Value::BitVec(8, 0));
    assert_eq!(factory.default_bitvec(32), Value::BitVec(32, 0));
}

#[test]
fn test_default_string() {
    let factory = ValueFactory::new();
    assert_eq!(factory.default_string(), Value::String(String::new()));
}

#[test]
fn test_uninterpreted_values() {
    let mut factory = ValueFactory::new();
    let sort = SortId(100);

    let v1 = factory.uninterpreted_value(sort);
    let v2 = factory.uninterpreted_value(sort);
    let v3 = factory.uninterpreted_value(sort);

    assert_eq!(v1, Value::Uninterpreted(0));
    assert_eq!(v2, Value::Uninterpreted(1));
    assert_eq!(v3, Value::Uninterpreted(2));
    assert_eq!(factory.get_counter(sort), 3);
}

#[test]
fn test_custom_default() {
    let manager = SortManager::new();
    let mut factory = ValueFactory::new();
    let sort = manager.int_sort;

    factory.set_custom_default(sort, Value::Int(42));
    assert_eq!(factory.default_value(sort, &manager), Some(Value::Int(42)));

    factory.remove_custom_default(sort);
    // Falls back to the sort's real default (Int -> 0), not the custom one.
    assert_eq!(factory.default_value(sort, &manager), Some(Value::Int(0)));
}

#[test]
fn test_default_value_none_for_unregistered_sort_id() {
    // A `SortId` that was never interned in `manager` at all: there is
    // genuinely nothing to default, so this must be `None`, not a guess.
    let manager = SortManager::new();
    let mut factory = ValueFactory::new();
    assert_eq!(factory.default_value(SortId(9_999), &manager), None);
}

#[test]
fn test_default_value_for_declared_uninterpreted_sort_mints_fresh_values() {
    let mut manager = SortManager::new();
    let spur = manager.intern_str("MyUninterpretedSort");
    let sort = manager.intern(SortKind::Uninterpreted(spur));

    let mut factory = ValueFactory::new();
    assert_eq!(
        factory.default_value(sort, &manager),
        Some(Value::Uninterpreted(0))
    );
    assert_eq!(
        factory.default_value(sort, &manager),
        Some(Value::Uninterpreted(1))
    );
}

#[test]
fn test_default_value_for_float_sort() {
    let mut manager = SortManager::new();
    let f64_sort = manager.float64_sort();
    let mut factory = ValueFactory::new();
    assert_eq!(
        factory.default_value(f64_sort, &manager),
        Some(Value::FloatingPoint(false, 0, 0))
    );
}

#[test]
fn test_default_value_none_for_datatype_and_parameter_sorts() {
    let mut manager = SortManager::new();
    let color = crate::sort::DataTypeConstructor {
        name: manager.intern_str("red"),
        selectors: smallvec::SmallVec::new(),
    };
    manager.declare_datatype("Color", vec![color]);
    let color_sort = manager.mk_datatype_sort("Color");
    let param_sort = manager.mk_sort_parameter("T");

    let mut factory = ValueFactory::new();
    assert_eq!(factory.default_value(color_sort, &manager), None);
    assert_eq!(factory.default_value(param_sort, &manager), None);
}

/// Regression test for: `ValueFactory::default_value` used to dispatch on
/// the raw `SortId` integer with hardcoded `3 == String`, `4 == RegLan`,
/// but `SortManager` only guarantees fixed ids for `Bool`/`Int`/`Real`
/// (0/1/2) – every other sort is interned in whatever order the caller
/// asks for it. This reproduces the report precisely: a `BitVec` sort
/// lands on raw id 3 and an `Array` sort on raw id 4, exactly the ids the
/// old code hardcoded to `String` and `Undefined` (RegLan).
#[test]
fn test_default_value_dispatches_on_sort_kind_not_raw_sort_id() {
    let mut manager = SortManager::new();
    // 4th/5th interned sorts -> raw ids 4/5 (RoundingMode takes 3).
    let bv64 = manager.bitvec(64);
    let arr = manager.array(manager.int_sort, manager.bool_sort);
    assert_eq!(bv64.raw(), 4);
    assert_eq!(arr.raw(), 5);

    let mut factory = ValueFactory::new();

    // The old magic-integer dispatch handed this `Value::String("")` --
    // silently the wrong *sort* of value -- because `sort.0 == 3`.
    assert_eq!(
        factory.default_value(bv64, &manager),
        Some(Value::BitVec(64, 0))
    );

    // ...and this `Value::Undefined`, because `sort.0 == 4`, rather than
    // a usable Array default. Matched by reference: `Value` implements
    // `Drop` (see `model::Value`), so its fields cannot be moved out of.
    match &factory.default_value(arr, &manager) {
        Some(Value::Array(default, exceptions)) => {
            assert_eq!(**default, Value::Bool(false));
            assert!(exceptions.is_empty());
        }
        other => panic!("expected Some(Value::Array(Bool(false), [])), got {other:?}"),
    }
}

#[test]
fn test_reset() {
    let mut factory = ValueFactory::new();
    let sort = SortId(100);

    factory.uninterpreted_value(sort);
    factory.uninterpreted_value(sort);
    assert_eq!(factory.get_counter(sort), 2);

    factory.reset();
    assert_eq!(factory.get_counter(sort), 0);
}

#[test]
fn test_default_array() {
    let manager = SortManager::new();
    let mut factory = ValueFactory::new();
    let int_sort = manager.int_sort;

    let arr = factory
        .default_array(int_sort, &manager)
        .expect("Int has a default");
    // Matched by reference: `Value` implements `Drop` (its structural
    // traits are iterative, see `model::Value`), so its fields cannot be
    // moved out of.
    match &arr {
        Value::Array(default, exceptions) => {
            assert_eq!(**default, Value::Int(0));
            assert!(exceptions.is_empty());
        }
        _ => panic!("Expected array value"),
    }
}

#[test]
fn test_default_array_none_when_element_sort_cannot_be_defaulted() {
    let mut manager = SortManager::new();
    let param_sort = manager.mk_sort_parameter("T");
    let mut factory = ValueFactory::new();
    assert_eq!(factory.default_array(param_sort, &manager), None);
}
