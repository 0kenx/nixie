//! `tests`: tests for `ff_presence`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn field_presence_checks_results_arguments_and_nested_sorts() {
    let mut manager = TermManager::new();
    let field = manager.sorts.binary_field(7u32.into()).unwrap();
    let integer = manager.mk_var("i", manager.sorts.int_sort);
    assert!(!contains(&[integer], &manager));
    let result = manager.mk_apply("f", [integer], field);
    assert!(contains(&[result], &manager));
    let predicate = manager.mk_apply("p", [result], manager.sorts.bool_sort);
    assert!(contains(&[predicate], &manager));
    for sort in [
        manager.sorts.set(field),
        manager.sorts.bag(field),
        manager.sorts.seq(field),
        manager.sorts.array(field, manager.sorts.bool_sort),
        manager.sorts.array(manager.sorts.bool_sort, field),
    ] {
        let value = manager.mk_var("container", sort);
        assert!(contains(&[value], &manager));
    }
}

#[test]
fn field_presence_walks_deep_sorts_iteratively() {
    let mut manager = TermManager::new();
    let mut sort = manager.sorts.binary_field(7u32.into()).unwrap();
    for _ in 0..20_000 {
        sort = manager.sorts.array(manager.sorts.bool_sort, sort);
    }
    let value = manager.mk_var("deep", sort);
    assert!(contains(&[value], &manager));
}
#[test]
fn field_presence_follows_recursive_datatype_definitions_and_parameters() {
    use nixie_core::sort::DataTypeConstructor;
    let mut manager = TermManager::new();
    let field = manager.sorts.binary_field(7u32.into()).unwrap();
    for (name, element, expected) in [
        ("FieldList", field, true),
        ("IntegerList", manager.sorts.int_sort, false),
    ] {
        let list = manager.sorts.mk_datatype_sort(name);
        let cons = manager.sorts.intern_str("cons");
        let nil = manager.sorts.intern_str("nil");
        let head = manager.sorts.intern_str("head");
        let tail = manager.sorts.intern_str("tail");
        manager.sorts.declare_datatype(
            name,
            vec![
                DataTypeConstructor {
                    name: cons,
                    selectors: smallvec::smallvec![(head, element), (tail, list)],
                },
                DataTypeConstructor {
                    name: nil,
                    selectors: smallvec::smallvec![],
                },
            ],
        );
        let value = manager.mk_var(name, list);
        assert_eq!(contains(&[value], &manager), expected);
    }
    manager.sorts.declare_parametric_sort("Container", 1);
    let sort = manager
        .sorts
        .instantiate_parametric_sort("Container", &[field])
        .unwrap();
    let value = manager.mk_var("parameterized", sort);
    assert!(contains(&[value], &manager));
}
