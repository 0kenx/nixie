//! `tests`: tests for `static_features`, kept in a file of their own so the
//! production module holds no test code (issue #64).

//! The feature-classification tests build tiny terms through the public
//! `TermManager` builder API (`mk_*`) and assert the Z3 predicates.  They
//! document the exact shape each gate fires on.

use super::*;
use nixie_core::ast::TermManager;

fn int_var(m: &mut TermManager, name: &str) -> TermId {
    m.mk_var(name, m.sorts.int_sort)
}

fn features(m: &TermManager, assertions: &[TermId]) -> StaticFeatures {
    StaticFeatures::collect(m, assertions)
}

#[test]
fn sum_is_not_difference_logic() {
    let mut m = TermManager::new();
    let x = int_var(&mut m, "x");
    let y = int_var(&mut m, "y");
    // (<= (+ x y) 5)  – not DL
    let five = m.mk_int(5);
    let xy = m.mk_add([x, y]);
    let le = m.mk_le(xy, five);
    let st = features(&m, &[le]);
    assert!(!st.is_diff_logic());
    assert!(!st.is_in_diff_logic());
}

#[test]
fn strict_inequality_counts() {
    let mut m = TermManager::new();
    let x = int_var(&mut m, "x");
    let y = int_var(&mut m, "y");
    // (< x y)  – strict; still DL after normalisation to x - y
    let lt = m.mk_lt(x, y);
    let st = features(&m, &[lt]);
    assert!(st.is_diff_logic());
    assert_eq!(st.num_arith_ineqs, 1);
}

#[test]
fn dense_when_constants_few_and_atoms_many() {
    let mut m = TermManager::new();
    let x = int_var(&mut m, "x");
    let mut atoms = Vec::new();
    // 20 difference atoms over a single constant ⇒ dense.
    for i in 0..20_i64 {
        let k = m.mk_int(i);
        atoms.push(m.mk_le(x, k));
    }
    let st = features(&m, &atoms);
    assert!(st.is_diff_logic());
    assert!(st.is_dense(), "expected dense: {st:?}");
}
