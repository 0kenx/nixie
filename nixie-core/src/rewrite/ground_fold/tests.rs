//! `tests`: tests for `ground_fold`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::traversal::compute_depth;

fn mk_var(manager: &mut TermManager, name: &str) -> TermId {
    manager.mk_var(name, manager.sorts.int_sort)
}

fn int_const_is(term: TermId, manager: &TermManager, expect: &BigInt) {
    assert!(
        matches!(&manager.get(term).map(|n| &n.kind), Some(TermKind::IntConst(n)) if n == expect),
        "expected IntConst({expect}), got {:?}",
        manager.get(term).map(|n| &n.kind)
    );
}

#[test]
fn deep_right_nested_constant_add_chain_collapses() {
    let mut manager = TermManager::new();
    // (+ 1 (+ 1 (+ 1 ... 0))) at depth 600 used to be refused by the
    // encode-depth guard as a >512-deep term even though it folds to 600.
    // The builder's constant folding now collapses each `(+ 1 c)` into
    // `c + 1` AT CONSTRUCTION, so the deep chain cannot be built through
    // `mk_add` at all -- which is the fix working.  Pin both halves:
    // the built term is already the exact numeral (depth 1), and
    // `fold_ground` agrees with it.
    let mut term = manager.mk_int(0);
    let one = manager.mk_int(1);
    for _ in 0..600 {
        term = manager.mk_add([one, term]);
    }
    assert_eq!(compute_depth(term, &manager), 1);
    int_const_is(term, &manager, &BigInt::from(600));
    let folded = fold_ground(term, &mut manager);
    int_const_is(folded, &manager, &BigInt::from(600));
}

#[test]
fn deep_variable_add_chain_normalizes_to_one_constant() {
    let mut manager = TermManager::new();
    let x = mk_var(&mut manager, "x");
    let one = manager.mk_int(1);
    let mut term = x;
    for _ in 0..600 {
        term = manager.mk_add([one, term]);
    }
    let folded = fold_ground(term, &mut manager);
    // (+ 1 (+ 1 … x)) => (+ x 600): nesting gone, one folded constant.
    let c = manager.mk_int(600);
    let expect = manager.mk_add([x, c]);
    assert_eq!(folded, expect);
    assert!(compute_depth(folded, &manager) <= 3);
}

#[test]
fn deep_bv_xor_constant_chain_collapses() {
    let mut manager = TermManager::new();
    let w = 32;
    let bv_sort = manager.sorts.bitvec(w);
    let x = manager.mk_var("x", bv_sort);
    // (bvxor (bvxor x c1) c2) … with the constants XOR-ing to K.
    let mut term = x;
    let mut k: i64 = 0;
    for i in 0..600u64 {
        let c = ((i * 7 + 3) % 1000) as i64;
        k ^= c;
        let cc = manager.mk_bitvec(c, w);
        term = manager.mk_bv_xor(term, cc);
    }
    let folded = fold_ground(term, &mut manager);
    let kc = manager.mk_bitvec(k, w);
    let expect = manager.mk_bv_xor(x, kc);
    assert_eq!(folded, expect, "chain must collapse to x ⊕ K");
    assert!(compute_depth(folded, &manager) <= 3);
}

#[test]
fn bv_chain_identities() {
    let mut manager = TermManager::new();
    let w = 8;
    let bv_sort = manager.sorts.bitvec(w);
    let x = manager.mk_var("x", bv_sort);
    // (bvxor x 0) => x
    let z = manager.mk_bitvec(0, w);
    let t = manager.mk_bv_xor(x, z);
    assert_eq!(fold_ground(t, &mut manager), x);
    // (bvmul x 1) => x ; (bvmul x 0) => 0
    let one = manager.mk_bitvec(1, w);
    let t = manager.mk_bv_mul(x, one);
    assert_eq!(fold_ground(t, &mut manager), x);
    let t = manager.mk_bv_mul(x, z);
    assert_eq!(fold_ground(t, &mut manager), z);
    // (bvadd (bvadd x 250) 10) => (bvadd x 4): 260 wraps mod 2^8.
    let c250 = manager.mk_bitvec(250, w);
    let c10 = manager.mk_bitvec(10, w);
    let inner = manager.mk_bv_add(x, c250);
    let t = manager.mk_bv_add(inner, c10);
    let folded = fold_ground(t, &mut manager);
    let c4 = manager.mk_bitvec(4, w);
    let expect = manager.mk_bv_add(x, c4);
    assert_eq!(folded, expect);
}

#[test]
fn bigint_constants_fold_exactly() {
    let mut manager = TermManager::new();
    // Two constants beyond i64 must not be truncated or skipped.
    let big = BigInt::from(i64::MAX) * 2u32 + 1u32;
    let a = manager.mk_int(big.clone());
    let b = manager.mk_int(1u32);
    let sum = manager.mk_add([a, b]);
    let folded = fold_ground(sum, &mut manager);
    int_const_is(folded, &manager, &(big + 1u32));
}

#[test]
fn rational_overflow_skips_instead_of_wrapping() {
    let mut manager = TermManager::new();
    let huge = manager.mk_real(Rational64::new(i64::MAX / 2 + 1, 1));
    let sum = manager.mk_add([huge, huge]);
    let folded = fold_ground(sum, &mut manager);
    assert_eq!(folded, sum, "overflowing rational fold must be skipped");
}

#[test]
fn euclidean_div_mod_on_negatives() {
    let mut manager = TermManager::new();
    // (a, b, a div b, a mod b) under SMT-LIB Euclidean semantics.
    let cases: &[(i64, i64, i64, i64)] = &[
        (-7, 5, -2, 3),
        (7, -5, -1, 2),
        (-7, -5, 2, 3),
        (12, 4, 3, 0),
    ];
    for &(a, b, q, r) in cases {
        let ca = manager.mk_int(a);
        let cb = manager.mk_int(b);
        let div = manager.mk_div(ca, cb);
        let folded = fold_ground(div, &mut manager);
        int_const_is(folded, &manager, &BigInt::from(q));
        let mo = manager.mk_mod(ca, cb);
        let folded = fold_ground(mo, &mut manager);
        int_const_is(folded, &manager, &BigInt::from(r));
    }
}

#[test]
fn division_by_zero_stays_unfolded() {
    let mut manager = TermManager::new();
    let c1 = manager.mk_int(1);
    let c0 = manager.mk_int(0);
    let div = manager.mk_div(c1, c0);
    assert_eq!(fold_ground(div, &mut manager), div);
    let mo = manager.mk_mod(c1, c0);
    assert_eq!(fold_ground(mo, &mut manager), mo);
}

#[test]
fn bool_shortcuts_and_ite() {
    let mut manager = TermManager::new();
    let x = mk_var(&mut manager, "x");
    // and(false, x) => false even though x is not ground.
    let f = manager.mk_false();
    let and = manager.mk_and([f, x]);
    let folded = fold_ground(and, &mut manager);
    assert!(matches!(
        manager.get(folded).map(|n| &n.kind),
        Some(TermKind::False)
    ));
    // ite(true, deep-chain, x) => deep-chain (itself folded).
    let mut chain = manager.mk_int(0);
    let one = manager.mk_int(1);
    for _ in 0..600 {
        chain = manager.mk_add([one, chain]);
    }
    let t = manager.mk_true();
    let ite = manager.mk_ite(t, chain, x);
    let folded = fold_ground(ite, &mut manager);
    int_const_is(folded, &manager, &BigInt::from(600));
}

#[test]
fn binder_bodies_are_not_folded() {
    let mut manager = TermManager::new();
    let mut chain = manager.mk_int(0);
    let one = manager.mk_int(1);
    for _ in 0..600 {
        chain = manager.mk_add([one, chain]);
    }
    let six = manager.mk_int(600);
    let body = manager.mk_eq(chain, six);
    let forall = manager.mk_forall([("x", manager.sorts.int_sort)], body);
    let folded = fold_ground(forall, &mut manager);
    assert_eq!(folded, forall, "binder bodies must be skipped");
}

#[test]
fn comparisons_and_mixed_real_fold() {
    let mut manager = TermManager::new();
    // (< 1 2.0) over mixed Int/Real views folds to true.
    let c1 = manager.mk_int(1);
    let r2 = manager.mk_real(Rational64::from_integer(2));
    let lt = manager.mk_lt(c1, r2);
    let folded = fold_ground(lt, &mut manager);
    assert!(matches!(
        manager.get(folded).map(|n| &n.kind),
        Some(TermKind::True)
    ));
    // real chain: 1/2 + 1/2 = 1
    let half = manager.mk_real(Rational64::new(1, 2));
    let sum = manager.mk_add([half, half]);
    let folded = fold_ground(sum, &mut manager);
    assert!(
        matches!(&manager.get(folded).map(|n| &n.kind), Some(TermKind::RealConst(r)) if *r == Rational64::from_integer(1))
    );
}

#[test]
fn distinct_over_constants_folds() {
    let mut manager = TermManager::new();
    let c1 = manager.mk_int(1);
    let c2 = manager.mk_int(2);
    let c3 = manager.mk_int(3);
    let d = manager.mk_distinct([c1, c2, c3]);
    let folded = fold_ground(d, &mut manager);
    assert!(matches!(
        manager.get(folded).map(|n| &n.kind),
        Some(TermKind::True)
    ));
    let d2 = manager.mk_distinct([c1, c2, c1]);
    let folded = fold_ground(d2, &mut manager);
    assert!(matches!(
        manager.get(folded).map(|n| &n.kind),
        Some(TermKind::False)
    ));
}
