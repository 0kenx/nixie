//! `tests`: tests for `dt_fold`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::super::TermManager;
use crate::ast::term::TermKind;
use crate::prelude::*;
use crate::sort::{DataTypeConstructor, SortId};
use smallvec::smallvec;

#[test]
fn declaration_names_do_not_alias_term_interner_keys() {
    for term_local in [false, true] {
        let mut m = TermManager::new();
        for i in 0..32 {
            m.intern_str(&format!("padding{i}"));
        }
        let sort = m.sorts.mk_datatype_sort("Record");
        let int = m.sorts.int_sort;
        let (ctor, field) = if term_local {
            (m.intern_str("record"), m.intern_str("field"))
        } else {
            (m.sorts.intern_str("record"), m.sorts.intern_str("field"))
        };
        let decl = DataTypeConstructor {
            name: ctor,
            selectors: smallvec![(field, int)],
        };
        if term_local {
            m.declare_datatype("Record", vec![decl]);
        } else {
            m.sorts.declare_datatype("Record", vec![decl]);
        }
        let value = m.mk_int(42);
        let record = m.mk_dt_constructor("record", [value], sort);
        assert_eq!(m.mk_dt_selector("field", record, int), value);
        assert_eq!(m.mk_dt_tester("record", record), m.true_id);
        let stored = &m
            .sorts
            .get_datatype("Record")
            .expect("declaration")
            .constructors[0];
        assert_eq!(m.sorts.resolve_spur(stored.name), "record");
        assert_eq!(m.sorts.resolve_spur(stored.selectors[0].0), "field");
    }
}

/// `L = nil | cons(hd Int, tl L)` in `manager`, with its sort.
fn list(manager: &mut TermManager) -> SortId {
    let sort = manager.sorts.mk_datatype_sort("L");
    let int = manager.sorts.int_sort;
    let cons = DataTypeConstructor {
        name: manager.intern_str("cons"),
        selectors: smallvec![
            (manager.intern_str("hd"), int),
            (manager.intern_str("tl"), sort)
        ],
    };
    let nil = DataTypeConstructor {
        name: manager.intern_str("nil"),
        selectors: smallvec![],
    };
    manager.declare_datatype("L", vec![nil, cons]);
    sort
}

#[test]
fn a_selector_of_the_building_constructor_is_its_field() {
    let mut m = TermManager::new();
    let sort = list(&mut m);
    let int = m.sorts.int_sort;
    let one = m.mk_int(1);
    let l1 = m.mk_var("l1", sort);
    let cell = m.mk_dt_constructor("cons", [one, l1], sort);
    assert_eq!(m.mk_dt_selector("hd", cell, int), one);
    assert_eq!(m.mk_dt_selector("tl", cell, sort), l1);
    // `(hd nil)` is unspecified: kept as a selector node.
    let nil = m.mk_dt_constructor("nil", [], sort);
    let head_of_nil = m.mk_dt_selector("hd", nil, int);
    assert!(matches!(
        m.get(head_of_nil).map(|t| &t.kind),
        Some(TermKind::DtSelector { .. })
    ));
    // Over an opaque list, a selector node too.
    let head = m.mk_dt_selector("hd", l1, int);
    assert!(matches!(
        m.get(head).map(|t| &t.kind),
        Some(TermKind::DtSelector { .. })
    ));
}

#[test]
fn a_tester_of_a_constructor_application_is_a_literal() {
    let mut m = TermManager::new();
    let sort = list(&mut m);
    let one = m.mk_int(1);
    let l1 = m.mk_var("l1", sort);
    let cell = m.mk_dt_constructor("cons", [one, l1], sort);
    assert_eq!(m.mk_dt_tester("cons", cell), m.mk_true());
    assert_eq!(m.mk_dt_tester("nil", cell), m.mk_false());
    let opaque = m.mk_dt_tester("nil", l1);
    assert!(matches!(
        m.get(opaque).map(|t| &t.kind),
        Some(TermKind::DtTester { .. })
    ));
}

/// A node interned past the builder (the pass's input) folds too.
#[test]
fn the_pass_folds_an_accessor_interned_unfolded() {
    let mut m = TermManager::new();
    let sort = list(&mut m);
    let int = m.sorts.int_sort;
    let bool_sort = m.sorts.bool_sort;
    let one = m.mk_int(1);
    let l1 = m.mk_var("l1", sort);
    let cell = m.mk_dt_constructor("cons", [one, l1], sort);
    let hd = m.intern_str("hd");
    let nil_name = m.intern_str("nil");
    let raw_head = m.intern_term(
        TermKind::DtSelector {
            selector: hd,
            arg: cell,
        },
        int,
    );
    let raw_tester = m.intern_term(
        TermKind::DtTester {
            constructor: nil_name,
            arg: cell,
        },
        bool_sort,
    );
    assert_eq!(m.fold_constructor_accessors(raw_head), one);
    assert_eq!(m.fold_constructor_accessors(raw_tester), m.mk_false());
}

/// What a printed model's certificate needs: `(fst p)` once `p` is its
/// value, and a nested accessor chain in one call.
#[test]
fn a_substituted_value_folds_through_nested_accessors() {
    let mut m = TermManager::new();
    let sort = list(&mut m);
    let int_sort = m.sorts.int_sort;
    let seven = m.mk_int(7);
    let l1 = m.mk_var("l1", sort);
    let l2 = m.mk_var("l2", sort);
    let tail = m.mk_dt_selector("tl", l1, sort);
    let head_of_tail = m.mk_dt_selector("hd", tail, int_sort);
    let inner = m.mk_dt_constructor("cons", [seven, l2], sort);
    let value = m.mk_dt_constructor("cons", [seven, inner], sort);
    let mut subst: FxHashMap<_, _> = FxHashMap::default();
    subst.insert(l1, value);
    let closed = m.substitute(head_of_tail, &subst);
    assert_eq!(m.fold_constructor_accessors(closed), seven);
}
