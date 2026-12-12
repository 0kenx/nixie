//! Unit tests for mod-2 parity lemma derivation.

use super::*;

#[test]
fn gf2_elimination_recovers_the_parity_row() {
    let bad = [true, true, true, false, false];
    let rows = vec![
        Gf2Row {
            support: vec![0, 3],
            rhs: false,
        },
        Gf2Row {
            support: vec![1, 4],
            rhs: false,
        },
        Gf2Row {
            support: vec![0, 2],
            rhs: true,
        },
        Gf2Row {
            support: vec![1, 2],
            rhs: false,
        },
    ];
    let out = gf2_eliminate_bad_columns(rows, &bad);
    assert_eq!(
        out,
        vec![Gf2Row {
            support: vec![3, 4],
            rhs: true
        }],
        "expected xor(v0, v1) = 1"
    );
}

#[test]
fn gf2_elimination_reports_mod2_contradiction() {
    let bad = [true, true, true];
    let rows = vec![
        Gf2Row {
            support: vec![0],
            rhs: false,
        },
        Gf2Row {
            support: vec![0],
            rhs: true,
        },
    ];
    let out = gf2_eliminate_bad_columns(rows, &bad);
    assert_eq!(
        out,
        vec![Gf2Row {
            support: vec![],
            rhs: true
        }]
    );
}

#[test]
fn gf2_elimination_all_bad_consumes_everything() {
    let bad = [true, true];
    let rows = vec![Gf2Row {
        support: vec![0, 1],
        rhs: false,
    }];
    assert!(gf2_eliminate_bad_columns(rows, &bad).is_empty());
}

fn test_manager() -> TermManager {
    TermManager::new()
}

fn ite_var(
    manager: &mut TermManager,
    name: &str,
    cond: TermId,
    c1: i64,
    c0: i64,
    defs: &mut FxHashMap<TermId, IteDef>,
) -> TermId {
    let int = manager.sorts.int_sort;
    let v = manager.mk_var(name, int);
    defs.insert(v, (cond, manager.mk_int(c1), manager.mk_int(c0)));
    v
}

#[test]
fn classify_plain_ite_link() {
    let mut m = test_manager();
    let b = m.mk_var("b", m.sorts.bool_sort);
    let mut defs = FxHashMap::default();
    let v = ite_var(&mut m, "v", b, 1, 0, &mut defs);
    assert_eq!(
        classify_column(v, &m, &defs),
        Some(ColumnParity::Literal(b))
    );
    let mut defs2 = FxHashMap::default();
    let w = ite_var(&mut m, "w", b, 0, 1, &mut defs2);
    assert_eq!(
        classify_column(w, &m, &defs2),
        Some(ColumnParity::NegLiteral(b))
    );
}

#[test]
fn classify_div_mod_chain_link() {
    let mut m = test_manager();
    let b = m.mk_var("b", m.sorts.bool_sort);
    let mut defs = FxHashMap::default();
    let v = ite_var(&mut m, "v", b, 4, 24, &mut defs);
    let four = m.mk_int(4);
    let two = m.mk_int(2);
    let q = m.mk_div(v, four);
    let t = m.mk_mod(q, two);
    assert_eq!(
        classify_column(t, &m, &defs),
        Some(ColumnParity::Literal(b))
    );
    let mut defs2 = FxHashMap::default();
    let v2 = ite_var(&mut m, "v2", b, 8, 24, &mut defs2);
    let q2 = m.mk_div(v2, four);
    let t2 = m.mk_mod(q2, two);
    assert_eq!(
        classify_column(t2, &m, &defs2),
        Some(ColumnParity::Const(false))
    );
}

#[test]
fn classify_two_conditions_bails() {
    let mut m = test_manager();
    let b1 = m.mk_var("b1", m.sorts.bool_sort);
    let b2 = m.mk_var("b2", m.sorts.bool_sort);
    let mut defs = FxHashMap::default();
    let v1 = ite_var(&mut m, "v1", b1, 1, 0, &mut defs);
    let v2 = ite_var(&mut m, "v2", b2, 1, 0, &mut defs);
    let sum = m.mk_add([v1, v2]);
    assert_eq!(classify_column(sum, &m, &defs), None);
}

#[test]
fn classify_constant_and_zero_divisor() {
    let mut m = test_manager();
    let mut defs = FxHashMap::default();
    let seven = m.mk_int(7);
    assert_eq!(
        classify_column(seven, &m, &defs),
        Some(ColumnParity::Const(true))
    );
    let b = m.mk_var("b", m.sorts.bool_sort);
    let v = ite_var(&mut m, "v", b, 4, 24, &mut defs);
    let zero = m.mk_int(0);
    let t = m.mk_div(v, zero);
    assert_eq!(classify_column(t, &m, &defs), None);
}

#[test]
fn classify_negative_branch_constants_euclidean() {
    let mut m = test_manager();
    let b = m.mk_var("b", m.sorts.bool_sort);
    let mut defs = FxHashMap::default();
    let v = ite_var(&mut m, "v", b, -1, -2, &mut defs);
    let d = m.mk_int(2);
    let q = m.mk_div(v, d);
    let t = m.mk_mod(q, d);
    assert_eq!(
        classify_column(t, &m, &defs),
        Some(ColumnParity::Const(true))
    );
}

#[test]
fn xor_lemma_folds_duplicates_and_polarity() {
    let mut m = test_manager();
    let c = m.mk_var("c", m.sorts.bool_sort);
    let folded = vec![(c, false)];
    let lemma = build_xor_lemma(&folded, true, &mut m);
    let expect = m.mk_eq(c, m.mk_bool(true));
    assert_eq!(lemma, expect);
    assert_eq!(build_xor_lemma(&[], false, &mut m), m.mk_true());
    assert_eq!(build_xor_lemma(&[], true, &mut m), m.mk_false());
}
