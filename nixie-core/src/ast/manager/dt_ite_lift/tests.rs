//! `tests`: tests for `dt_ite_lift`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::super::TermManager;
use super::MAX_ITE_LIFT_NODES;
use crate::ast::term::TermKind;
use crate::sort::{DataTypeConstructor, SortId};
use smallvec::smallvec;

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

/// `M15`: the tester over `(ite c l1 nil)` is `(and c ((_ is cons) l1))`
/// – the `nil` branch folds to `false` – and no tester over an `ite` is
/// built.
#[test]
fn a_tester_over_an_ite_reads_its_branches() {
    let mut m = TermManager::new();
    let sort = list(&mut m);
    let bool_sort = m.sorts.bool_sort;
    let c = m.mk_var("c", bool_sort);
    let l1 = m.mk_var("l1", sort);
    let nil = m.mk_dt_constructor("nil", [], sort);
    let chosen = m.mk_ite(c, l1, nil);
    let tester = m.mk_dt_tester("cons", chosen);
    let on_l1 = m.mk_dt_tester("cons", l1);
    let fls = m.mk_false();
    assert_eq!(tester, m.mk_ite(c, on_l1, fls));
    assert!(!matches!(
        m.get(tester).map(|t| &t.kind),
        Some(TermKind::DtTester { .. })
    ));
}

/// A selector and an equality lift the same way; an `ite` nested in a
/// branch is lifted through, and a shared node is rebuilt once.
#[test]
fn a_selector_and_an_equality_lift_through_nested_ites() {
    let mut m = TermManager::new();
    let sort = list(&mut m);
    let bool_sort = m.sorts.bool_sort;
    let int = m.sorts.int_sort;
    let (c, d) = (m.mk_var("c", bool_sort), m.mk_var("d", bool_sort));
    let (l1, l2) = (m.mk_var("l1", sort), m.mk_var("l2", sort));
    let inner = m.mk_ite(d, l1, l2);
    let outer = m.mk_ite(c, inner, l1);
    let head = m.mk_dt_selector("hd", outer, int);
    let (h1, h2) = (
        m.mk_dt_selector("hd", l1, int),
        m.mk_dt_selector("hd", l2, int),
    );
    let inner_head = m.mk_ite(d, h1, h2);
    assert_eq!(head, m.mk_ite(c, inner_head, h1));
    let eq = m.mk_eq(outer, l2);
    let (e1, e2) = (m.mk_eq(l1, l2), m.mk_true());
    let inner_eq = m.mk_ite(d, e1, e2);
    assert_eq!(eq, m.mk_ite(c, inner_eq, e1));
}

/// An `ite` tree past the bound is left as written.
#[test]
fn an_ite_tree_past_the_bound_is_left_as_written() {
    let mut m = TermManager::new();
    let sort = list(&mut m);
    let bool_sort = m.sorts.bool_sort;
    let mut chain = m.mk_var("l0", sort);
    for n in 0..=MAX_ITE_LIFT_NODES {
        let cond = m.mk_var(&format!("c{n}"), bool_sort);
        let next = m.mk_var(&format!("l{}", n + 1), sort);
        chain = m.mk_ite(cond, next, chain);
    }
    let tester = m.mk_dt_tester("cons", chain);
    assert!(matches!(
        m.get(tester).map(|t| &t.kind),
        Some(TermKind::DtTester { .. })
    ));
}
