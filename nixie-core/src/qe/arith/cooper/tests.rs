//! `tests`: tests for `cooper`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn int_var(tm: &mut TermManager, name: &str) -> TermId {
    let z = tm.mk_int(0);
    let int_sort = tm.get(z).expect("int const has a sort").sort;
    tm.mk_var(name, int_sort)
}

#[test]
fn test_cooper_eliminator() {
    let eliminator = CooperEliminator::new();
    assert_eq!(eliminator.stats.quantifiers_eliminated, 0);
}

#[test]
fn test_result_is_x_free_even_predicate() {
    // ∃x. 2*x = y   ≡   y even
    let mut tm = TermManager::new();
    let x = int_var(&mut tm, "x");
    let y = int_var(&mut tm, "y");
    let two = tm.mk_int(2);
    let two_x = tm.mk_mul(vec![two, x]);
    let phi = tm.mk_eq(two_x, y);

    let mut elim = CooperEliminator::new();
    let result = elim
        .eliminate_exists("x".to_string(), phi, &mut tm)
        .expect("elimination should succeed");

    // The quantified variable must no longer occur.
    let x_spur = tm.intern_str("x");
    assert!(
        !elim.mentions_x(result, x_spur, &tm),
        "eliminated variable x still occurs in the result"
    );
    // And it must not simply be the input formula.
    assert_ne!(result, phi, "result equals the input (unsound stub)");
}

/// Minimal ground evaluator over the fragment Cooper emits (no free vars).
pub(super) fn eval_ground(tm: &TermManager, id: TermId) -> bool {
    fn int(tm: &TermManager, id: TermId) -> i128 {
        match &tm.get(id).expect("term").kind {
            TermKind::IntConst(n) => n.to_string().parse::<i128>().expect("fits"),
            TermKind::Neg(a) => -int(tm, *a),
            TermKind::Add(args) => args.iter().map(|&a| int(tm, a)).sum(),
            TermKind::Sub(a, b) => int(tm, *a) - int(tm, *b),
            TermKind::Mul(args) => args.iter().map(|&a| int(tm, a)).product(),
            TermKind::Mod(a, b) => int(tm, *a).rem_euclid(int(tm, *b)),
            other => panic!("unexpected int term {other:?}"),
        }
    }
    match &tm.get(id).expect("term").kind {
        TermKind::True => true,
        TermKind::False => false,
        TermKind::Not(a) => !eval_ground(tm, *a),
        TermKind::And(args) => args.iter().all(|&a| eval_ground(tm, a)),
        TermKind::Or(args) => args.iter().any(|&a| eval_ground(tm, a)),
        TermKind::Lt(a, b) => int(tm, *a) < int(tm, *b),
        TermKind::Le(a, b) => int(tm, *a) <= int(tm, *b),
        TermKind::Gt(a, b) => int(tm, *a) > int(tm, *b),
        TermKind::Ge(a, b) => int(tm, *a) >= int(tm, *b),
        TermKind::Eq(a, b) => int(tm, *a) == int(tm, *b),
        other => panic!("unexpected bool term {other:?}"),
    }
}

#[test]
fn test_bounded_true() {
    // ∃x. (2 < x) ∧ (x < 4)  is true (x = 3).
    let mut tm = TermManager::new();
    let x = int_var(&mut tm, "x");
    let two = tm.mk_int(2);
    let four = tm.mk_int(4);
    let c1 = tm.mk_lt(two, x);
    let c2 = tm.mk_lt(x, four);
    let phi = tm.mk_and(vec![c1, c2]);

    let mut elim = CooperEliminator::new();
    let result = elim
        .eliminate_exists("x".to_string(), phi, &mut tm)
        .expect("elimination should succeed");
    let x_spur = tm.intern_str("x");
    assert!(!elim.mentions_x(result, x_spur, &tm), "x still present");
    assert!(eval_ground(&tm, result), "expected the result to be true");
}

#[test]
fn test_bounded_false() {
    // ∃x. (4 < x) ∧ (x < 4)  is false (empty interval).
    let mut tm = TermManager::new();
    let x = int_var(&mut tm, "x");
    let four = tm.mk_int(4);
    let c1 = tm.mk_lt(four, x);
    let c2 = tm.mk_lt(x, four);
    let phi = tm.mk_and(vec![c1, c2]);

    let mut elim = CooperEliminator::new();
    let result = elim
        .eliminate_exists("x".to_string(), phi, &mut tm)
        .expect("elimination should succeed");
    let x_spur = tm.intern_str("x");
    assert!(!elim.mentions_x(result, x_spur, &tm), "x still present");
    assert!(!eval_ground(&tm, result), "expected the result to be false");
}

#[test]
fn test_nonlinear_is_rejected() {
    // ∃x. x*x = y  is outside the linear fragment → honest Err.
    let mut tm = TermManager::new();
    let x = int_var(&mut tm, "x");
    let y = int_var(&mut tm, "y");
    let xx = tm.mk_mul(vec![x, x]);
    let phi = tm.mk_eq(xx, y);

    let mut elim = CooperEliminator::new();
    let result = elim.eliminate_exists("x".to_string(), phi, &mut tm);
    assert!(
        result.is_err(),
        "non-linear input must be rejected, not faked"
    );
}

#[test]
fn test_x_free_formula_returned() {
    // ∃x. (y < 3)  with x absent ≡ (y < 3).
    let mut tm = TermManager::new();
    let y = int_var(&mut tm, "y");
    let three = tm.mk_int(3);
    let phi = tm.mk_lt(y, three);

    let mut elim = CooperEliminator::new();
    let result = elim
        .eliminate_exists("x".to_string(), phi, &mut tm)
        .expect("elimination should succeed");
    assert_eq!(result, phi);
}
