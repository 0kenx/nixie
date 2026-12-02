//! `tests`: tests for `purify_arith`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::ast::TermManager;
use nixie_theories::nlsat::{NlDispatchResult, dispatch_nia_constraints};

#[test]
fn purified_select_box_unsat_via_nia() {
    let mut tm = TermManager::new();
    let int_s = tm.sorts.int_sort;
    let arr_s = tm.sorts.array(int_s, int_s);
    let a = tm.mk_var("A", arr_s);
    let b = tm.mk_var("B", arr_s);
    let i = tm.mk_var("i", int_s);
    let j = tm.mk_var("j", int_s);
    let sa = tm.mk_select(a, i);
    let sb = tm.mk_select(b, j);
    let one = tm.mk_int(1);
    let three = tm.mk_int(3);
    let seven = tm.mk_int(7);
    let ge_a = tm.mk_ge(sa, one);
    let le_a = tm.mk_le(sa, three);
    let ge_b = tm.mk_ge(sb, one);
    let le_b = tm.mk_le(sb, three);
    let prod = tm.mk_mul(vec![sa, sb]);
    let eq_prod = tm.mk_eq(prod, seven);
    let raw = [ge_a, le_a, ge_b, le_b, eq_prod];
    let mut state = PurifyState::new();
    let purified: Vec<_> = raw
        .into_iter()
        .map(|t| purify_assertion(t, &mut tm, &mut state).term)
        .collect();
    let r = dispatch_nia_constraints(
        &purified,
        &mut tm,
        true,
        true,
        &nixie_theories::Knobs::default(),
    );
    assert_eq!(
        r,
        Some(NlDispatchResult::Unsat),
        "purified select box product 7 must be NIA-unsat"
    );
}
