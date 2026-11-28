//! `tests`: tests for `manager`, kept in a file of their own so the
//! production module holds no test code (issue #64).

#[test]
fn raw_bv_numerals_share_the_builders_canonical_residue() {
    use crate::ast::{TermKind, TermManager};
    use num_bigint::BigInt;
    for width in [1, 8, 64, 129] {
        let mut manager = TermManager::new();
        let sort = manager.sorts.bitvec(width);
        let modulus = BigInt::from(1) << width as usize;
        for value in [BigInt::from(-1), &modulus + 3u32, -(&modulus + 3u32)] {
            let raw = manager.intern_term(
                TermKind::BitVecConst {
                    value: value.clone(),
                    width,
                },
                sort,
            );
            let built = manager.mk_bitvec(value, width);
            assert_eq!(raw, built);
            assert_eq!(manager.mk_eq(raw, built), manager.true_id);
        }
    }
}

use super::*;

#[test]
fn test_constants() {
    let manager = TermManager::new();
    assert_ne!(manager.mk_true(), manager.mk_false());
    assert_eq!(manager.mk_bool(true), manager.mk_true());
    assert_eq!(manager.mk_bool(false), manager.mk_false());
}

#[test]
fn test_not_simplification() {
    let mut manager = TermManager::new();
    let t = manager.mk_true();
    let f = manager.mk_false();

    assert_eq!(manager.mk_not(t), f);
    assert_eq!(manager.mk_not(f), t);

    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let not_x = manager.mk_not(x);
    let not_not_x = manager.mk_not(not_x);
    assert_eq!(not_not_x, x);
}

#[test]
fn test_and_simplification() {
    let mut manager = TermManager::new();
    let t = manager.mk_true();
    let f = manager.mk_false();
    let x = manager.mk_var("x", manager.sorts.bool_sort);

    assert_eq!(manager.mk_and([t, x]), x);
    assert_eq!(manager.mk_and([f, x]), f);
    assert_eq!(manager.mk_and([t, t]), t);
    assert_eq!(manager.mk_and(core::iter::empty()), t);
}

#[test]
fn test_or_simplification() {
    let mut manager = TermManager::new();
    let t = manager.mk_true();
    let f = manager.mk_false();
    let x = manager.mk_var("x", manager.sorts.bool_sort);

    assert_eq!(manager.mk_or([f, x]), x);
    assert_eq!(manager.mk_or([t, x]), t);
    assert_eq!(manager.mk_or([f, f]), f);
    assert_eq!(manager.mk_or(core::iter::empty()), f);
}

#[test]
fn test_eq_canonicalization() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);

    let eq1 = manager.mk_eq(x, y);
    let eq2 = manager.mk_eq(y, x);
    assert_eq!(eq1, eq2);
}

#[test]
fn test_bv_commutative_ops_canonicalize_operand_order() {
    let mut manager = TermManager::new();
    let bv8 = manager.sorts.bitvec(8);
    let x = manager.mk_var("x", bv8);
    let y = manager.mk_var("y", bv8);

    assert_eq!(manager.mk_bv_and(x, y), manager.mk_bv_and(y, x));
    assert_eq!(manager.mk_bv_or(x, y), manager.mk_bv_or(y, x));
    assert_eq!(manager.mk_bv_add(x, y), manager.mk_bv_add(y, x));
    assert_eq!(manager.mk_bv_mul(x, y), manager.mk_bv_mul(y, x));
    assert_eq!(manager.mk_bv_xor(x, y), manager.mk_bv_xor(y, x));
}

#[test]
fn test_bv_commutative_ops_canonicalize_const_var_order() {
    let mut manager = TermManager::new();
    let bv8 = manager.sorts.bitvec(8);
    let x = manager.mk_var("x", bv8);
    let three = manager.mk_bitvec(3i64, 8);

    assert_eq!(manager.mk_bv_mul(three, x), manager.mk_bv_mul(x, three));
    assert_eq!(manager.mk_bv_add(three, x), manager.mk_bv_add(x, three));
}

#[test]
fn test_bv_sub_does_not_canonicalize_operand_order() {
    let mut manager = TermManager::new();
    let bv8 = manager.sorts.bitvec(8);
    let x = manager.mk_var("x", bv8);
    let y = manager.mk_var("y", bv8);

    assert_ne!(manager.mk_bv_sub(x, y), manager.mk_bv_sub(y, x));
}

#[test]
fn test_ite_simplification() {
    let mut manager = TermManager::new();
    let t = manager.mk_true();
    let f = manager.mk_false();
    let x = manager.mk_var("x", manager.sorts.bool_sort);
    let y = manager.mk_var("y", manager.sorts.bool_sort);

    assert_eq!(manager.mk_ite(t, x, y), x);
    assert_eq!(manager.mk_ite(f, x, y), y);
    assert_eq!(manager.mk_ite(x, t, f), x);
}

#[test]
fn test_interning() {
    let mut manager = TermManager::new();
    let x1 = manager.mk_var("x", manager.sorts.int_sort);
    let x2 = manager.mk_var("x", manager.sorts.int_sort);
    assert_eq!(x1, x2);

    let y = manager.mk_var("y", manager.sorts.int_sort);
    assert_ne!(x1, y);
}

#[test]
fn test_term_size() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);
    let z = manager.mk_var("z", manager.sorts.int_sort);

    assert_eq!(manager.term_size(x), 1);

    let add_xy = manager.mk_add([x, y]);
    assert_eq!(manager.term_size(add_xy), 3);

    let add_xyz = manager.mk_add([x, y, z]);
    assert_eq!(manager.term_size(add_xyz), 4);

    let nested = manager.mk_add([add_xy, z]);
    // add_xy has size 3, z has size 1, outer add has size 1
    // But x and y appear only once each due to hash-consing
    assert_eq!(manager.term_size(nested), 5);
}

#[test]
fn test_term_depth() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);

    assert_eq!(manager.term_depth(x), 0);

    let add_xy = manager.mk_add([x, y]);
    assert_eq!(manager.term_depth(add_xy), 1);

    let nested = manager.mk_add([add_xy, x]);
    assert_eq!(manager.term_depth(nested), 2);
}

#[test]
fn test_substitute() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);
    let c = manager.mk_int(42);

    let expr = manager.mk_add([x, y]);

    let mut subst = FxHashMap::default();
    subst.insert(x, c);

    let result = manager.substitute(expr, &subst);

    let expected = manager.mk_add([c, y]);
    assert_eq!(result, expected);
}

#[test]
fn test_free_vars() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);
    let c = manager.mk_int(42);

    let expr = manager.mk_add([x, y, c]);
    let vars = manager.free_vars(expr);
    assert_eq!(vars.len(), 2);
    assert!(vars.contains(&x));
    assert!(vars.contains(&y));

    let const_expr = manager.mk_int(100);
    let vars = manager.free_vars(const_expr);
    assert!(vars.is_empty());
}

// ======== Quantifier Pattern Tests ========

#[test]
fn test_forall_without_patterns() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    let x = manager.mk_var("x", int_sort);
    let zero = manager.mk_int(0);
    let gt_zero = manager.mk_gt(x, zero);

    let forall = manager.mk_forall([("x", int_sort)], gt_zero);
    let term = manager.get(forall).expect("forall term should exist");

    assert_eq!(term.sort, bool_sort);
    match &term.kind {
        TermKind::Forall {
            vars,
            body,
            patterns,
        } => {
            assert_eq!(vars.len(), 1);
            assert_eq!(*body, gt_zero);
            assert!(patterns.is_empty(), "should have no patterns");
        }
        _ => panic!("expected Forall term"),
    }
}

#[test]
fn test_forall_with_patterns() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;

    let x = manager.mk_var("x", int_sort);
    let f_x = manager.mk_apply("f", [x], int_sort);
    let zero = manager.mk_int(0);
    let gt_zero = manager.mk_gt(f_x, zero);

    let forall = manager.mk_forall_with_patterns([("x", int_sort)], gt_zero, [[f_x]]);
    let term = manager.get(forall).expect("forall term should exist");

    assert_eq!(term.sort, bool_sort);
    match &term.kind {
        TermKind::Forall {
            vars,
            body,
            patterns,
        } => {
            assert_eq!(vars.len(), 1);
            assert_eq!(*body, gt_zero);
            assert_eq!(patterns.len(), 1, "should have 1 pattern");
            assert_eq!(patterns[0].len(), 1, "pattern should have 1 term");
            assert_eq!(patterns[0][0], f_x, "pattern term should be f(x)");
        }
        _ => panic!("expected Forall term"),
    }
}

#[test]
fn test_forall_with_multiple_patterns() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let f_x = manager.mk_apply("f", [x], int_sort);
    let g_x = manager.mk_apply("g", [x], int_sort);
    let zero = manager.mk_int(0);
    let body = manager.mk_gt(f_x, zero);

    // Two patterns: (f x) and (g x)
    let forall = manager.mk_forall_with_patterns([("x", int_sort)], body, [[f_x], [g_x]]);

    match &manager.get(forall).expect("forall term should exist").kind {
        TermKind::Forall { patterns, .. } => {
            assert_eq!(patterns.len(), 2, "should have 2 patterns");
        }
        _ => panic!("expected Forall term"),
    }
}

#[test]
fn test_forall_with_multi_term_pattern() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let f_x = manager.mk_apply("f", [x], int_sort);
    let g_y = manager.mk_apply("g", [y], int_sort);
    let body = manager.mk_gt(f_x, g_y);

    // One pattern with two terms: (f x) (g y)
    let forall =
        manager.mk_forall_with_patterns([("x", int_sort), ("y", int_sort)], body, [[f_x, g_y]]);

    match &manager.get(forall).expect("forall term should exist").kind {
        TermKind::Forall { patterns, .. } => {
            assert_eq!(patterns.len(), 1, "should have 1 pattern");
            assert_eq!(patterns[0].len(), 2, "pattern should have 2 terms");
        }
        _ => panic!("expected Forall term"),
    }
}

#[test]
fn test_exists_with_patterns() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;

    let x = manager.mk_var("x", int_sort);
    let f_x = manager.mk_apply("f", [x], int_sort);
    let zero = manager.mk_int(0);
    let body = manager.mk_gt(f_x, zero);

    let exists = manager.mk_exists_with_patterns([("x", int_sort)], body, [[f_x]]);

    match &manager.get(exists).expect("exists term should exist").kind {
        TermKind::Exists { patterns, .. } => {
            assert_eq!(patterns.len(), 1);
        }
        _ => panic!("expected Exists term"),
    }
}
