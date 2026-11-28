//! `tests`: tests for `virtual_term`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::ast::TermKind;
use num_bigint::BigInt;
use num_rational::{BigRational, Rational64};
use num_traits::{One, Zero};

fn real_var(tm: &mut TermManager, name: &str) -> TermId {
    let real_sort = tm.sorts.real_sort;
    tm.mk_var(name, real_sort)
}

fn rl(tm: &mut TermManager, n: i64) -> TermId {
    tm.mk_real(Rational64::new(n, 1))
}

/// Exact-rational ground evaluator over the fragment the eliminator emits.
fn eval_bool(tm: &TermManager, id: TermId) -> bool {
    fn num(tm: &TermManager, id: TermId) -> BigRational {
        match &tm.get(id).expect("term").kind {
            TermKind::IntConst(n) => BigRational::from_integer(n.clone()),
            TermKind::RealConst(r) => {
                BigRational::new(BigInt::from(*r.numer()), BigInt::from(*r.denom()))
            }
            TermKind::Neg(a) => -num(tm, *a),
            TermKind::Add(args) => args
                .iter()
                .fold(BigRational::zero(), |acc, &a| acc + num(tm, a)),
            TermKind::Sub(a, b) => num(tm, *a) - num(tm, *b),
            TermKind::Mul(args) => args
                .iter()
                .fold(BigRational::one(), |acc, &a| acc * num(tm, a)),
            other => panic!("unexpected arithmetic term {other:?}"),
        }
    }
    match &tm.get(id).expect("term").kind {
        TermKind::True => true,
        TermKind::False => false,
        TermKind::Not(a) => !eval_bool(tm, *a),
        TermKind::And(args) => args.iter().all(|&a| eval_bool(tm, a)),
        TermKind::Or(args) => args.iter().any(|&a| eval_bool(tm, a)),
        TermKind::Implies(a, b) => !eval_bool(tm, *a) || eval_bool(tm, *b),
        TermKind::Lt(a, b) => num(tm, *a) < num(tm, *b),
        TermKind::Le(a, b) => num(tm, *a) <= num(tm, *b),
        TermKind::Gt(a, b) => num(tm, *a) > num(tm, *b),
        TermKind::Ge(a, b) => num(tm, *a) >= num(tm, *b),
        TermKind::Eq(a, b) => num(tm, *a) == num(tm, *b),
        other => panic!("unexpected boolean term {other:?}"),
    }
}

#[test]
fn test_eliminator_starts_empty() {
    let e = VirtualTermEliminator::new();
    assert_eq!(e.stats().quantifiers_eliminated, 0);
}

#[test]
fn strict_open_interval_is_true() {
    // ∃x. (x > 2) ∧ (x < 4)   → true.
    let mut tm = TermManager::new();
    let x = real_var(&mut tm, "x");
    let two = rl(&mut tm, 2);
    let four = rl(&mut tm, 4);
    let c1 = tm.mk_gt(x, two);
    let c2 = tm.mk_lt(x, four);
    let phi = tm.mk_and(vec![c1, c2]);

    let mut e = VirtualTermEliminator::new();
    let result = e
        .eliminate_exists("x".to_string(), phi, &mut tm)
        .expect("elimination should succeed");
    let x_spur = tm.intern_str("x");
    assert!(!lra::mentions_var(result, x_spur, &tm), "x still present");
    assert!(eval_bool(&tm, result), "expected true");
}

#[test]
fn strict_empty_interval_is_false() {
    // ∃x. (x > 2) ∧ (x < 2)   → false.
    let mut tm = TermManager::new();
    let x = real_var(&mut tm, "x");
    let two = rl(&mut tm, 2);
    let c1 = tm.mk_gt(x, two);
    let c2 = tm.mk_lt(x, two);
    let phi = tm.mk_and(vec![c1, c2]);

    let mut e = VirtualTermEliminator::new();
    let result = e
        .eliminate_exists("x".to_string(), phi, &mut tm)
        .expect("elimination should succeed");
    let x_spur = tm.intern_str("x");
    assert!(!lra::mentions_var(result, x_spur, &tm), "x still present");
    assert!(!eval_bool(&tm, result), "expected false");
}

#[test]
fn half_open_boundary_via_epsilon() {
    // ∃x. (x > 2) ∧ (x ≤ 2)   → false: the strict lower bound has no room.
    let mut tm = TermManager::new();
    let x = real_var(&mut tm, "x");
    let two = rl(&mut tm, 2);
    let c1 = tm.mk_gt(x, two);
    let c2 = tm.mk_le(x, two);
    let phi = tm.mk_and(vec![c1, c2]);

    let mut e = VirtualTermEliminator::new();
    let result = e
        .eliminate_exists("x".to_string(), phi, &mut tm)
        .expect("elimination should succeed");
    assert!(!eval_bool(&tm, result), "expected false");
}

#[test]
fn unbounded_below_is_true() {
    // ∃x. x < 5   → true (witnessed at -∞).
    let mut tm = TermManager::new();
    let x = real_var(&mut tm, "x");
    let five = rl(&mut tm, 5);
    let phi = tm.mk_lt(x, five);

    let mut e = VirtualTermEliminator::new();
    let result = e
        .eliminate_exists("x".to_string(), phi, &mut tm)
        .expect("elimination should succeed");
    assert!(eval_bool(&tm, result), "expected true");
}

#[test]
fn disequality_is_satisfiable() {
    // ∃x. x ≠ 3   → true over the reals.
    let mut tm = TermManager::new();
    let x = real_var(&mut tm, "x");
    let three = rl(&mut tm, 3);
    let eq = tm.mk_eq(x, three);
    let phi = tm.mk_not(eq);

    let mut e = VirtualTermEliminator::new();
    let result = e
        .eliminate_exists("x".to_string(), phi, &mut tm)
        .expect("elimination should succeed");
    assert!(eval_bool(&tm, result), "expected true");
}

#[test]
fn integer_sort_is_rejected() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("x", int_sort);
    let five = tm.mk_int(5);
    let phi = tm.mk_lt(x, five);

    let mut e = VirtualTermEliminator::new();
    assert!(
        e.eliminate_exists("x".to_string(), phi, &mut tm).is_err(),
        "integer sort must be rejected, not faked"
    );
}

#[test]
fn nonlinear_is_rejected() {
    let mut tm = TermManager::new();
    let x = real_var(&mut tm, "x");
    let y = real_var(&mut tm, "y");
    let xx = tm.mk_mul(vec![x, x]);
    let phi = tm.mk_eq(xx, y);

    let mut e = VirtualTermEliminator::new();
    assert!(
        e.eliminate_exists("x".to_string(), phi, &mut tm).is_err(),
        "non-linear input must be rejected, not faked"
    );
}
