//! `tests`: tests for `nl_preprocess`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

fn int_env(pairs: &[(TermId, i64)]) -> HashMap<TermId, BigInt> {
    pairs.iter().map(|(t, v)| (*t, BigInt::from(*v))).collect()
}

#[test]
fn euclidean_div_mod_smtlib_semantics() {
    // The constant folder reads `div` / `mod` through `nixie_math::rational`;
    // this pins the convention it expects of it.
    use nixie_math::rational::{div_euclid, mod_euclid};
    assert_eq!(
        div_euclid(&BigInt::from(-7), &BigInt::from(2)),
        BigInt::from(-4)
    );
    assert_eq!(
        mod_euclid(&BigInt::from(-7), &BigInt::from(2)),
        BigInt::from(1)
    );
    assert_eq!(
        div_euclid(&BigInt::from(7), &BigInt::from(2)),
        BigInt::from(3)
    );
    assert_eq!(
        mod_euclid(&BigInt::from(-7), &BigInt::from(-2)),
        BigInt::from(1)
    );
    assert_eq!(
        div_euclid(&BigInt::from(-7), &BigInt::from(-2)),
        BigInt::from(4)
    );
    assert_eq!(
        div_euclid(&BigInt::from(6), &BigInt::from(3)),
        BigInt::from(2)
    );
}

#[test]
fn eval_int_add_mul_chain() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let y = m.mk_var("y", m.sorts.int_sort);
    let xy = m.mk_mul([x, y]);
    let three = m.mk_int(3);
    let e = m.mk_add([xy, three]);
    let env = int_env(&[(x, 4), (y, 5)]);
    assert_eq!(eval_int(e, &env, &m), Some(BigInt::from(23)));
}

#[test]
fn eval_int_rejects_uncovered_leaf() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let y = m.mk_var("y", m.sorts.int_sort);
    let e = m.mk_add([x, y]);
    let env = int_env(&[(x, 4)]);
    assert_eq!(eval_int(e, &env, &m), None);
}

#[test]
fn gaussian_eliminates_defining_equality() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let y = m.mk_var("y", m.sorts.int_sort);
    // (and (= x (+ y 1)) (>= (* x y) 6))
    let one = m.mk_int(1);
    let y1 = m.mk_add([y, one]);
    let eq = m.mk_eq(x, y1);
    let xy = m.mk_mul([x, y]);
    let six = m.mk_int(6);
    let ge = m.mk_ge(xy, six);
    let goal = m.mk_and([eq, ge]);
    let r = gaussian_eliminate(&[goal], &mut m);
    assert!(r.changed);
    assert_eq!(r.eliminations.len(), 1);
    assert_eq!(r.eliminations[0].0, x);
    // The rewritten product mentions only y.
    let product = r
        .conjuncts
        .iter()
        .find_map(|&c| {
            let n = m.get(c)?;
            let TermKind::Ge(l, _) = &n.kind else {
                return None;
            };
            m.get(*l)
                .filter(|ln| matches!(ln.kind, TermKind::Mul(_)))
                .map(|_| c)
        })
        .expect("rewritten product conjunct");
    assert!(!contains_term(product, x, &m));
}

#[test]
fn extend_model_restores_eliminated_value() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let y = m.mk_var("y", m.sorts.int_sort);
    let one = m.mk_int(1);
    let y1 = m.mk_add([y, one]);
    let eq = m.mk_eq(x, y1);
    let xy = m.mk_mul([x, y]);
    let six = m.mk_int(6);
    let ge = m.mk_ge(xy, six);
    let goal = m.mk_and([eq, ge]);
    let r = gaussian_eliminate(&[goal], &mut m);
    let mut model = int_env(&[(y, 5)]);
    assert!(extend_model(&r.eliminations, &mut model, &m));
    assert_eq!(model.get(&x), Some(&BigInt::from(6)));
}

#[test]
fn gaussian_flips_sides_and_neg_coeffs() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let y = m.mk_var("y", m.sorts.int_sort);
    // (= (* x (- 1))) i.e.  -x = y  ⟹  x = -y
    let minus_one = m.mk_int(-1);
    let neg_x = m.mk_mul([x, minus_one]);
    let eq = m.mk_eq(neg_x, y);
    let xx = m.mk_mul([x, x]);
    let nine = m.mk_int(9);
    let le = m.mk_le(xx, nine);
    let goal = m.mk_and([eq, le]);
    let r = gaussian_eliminate(&[goal], &mut m);
    assert!(r.changed);
    // Exactly one of {x, y} is eliminated (mk_eq normalizes argument
    // order, so which one the scan reaches first is builder-defined).
    assert_eq!(r.eliminations.len(), 1);
    let eliminated = r.eliminations[0].0;
    assert!(eliminated == x || eliminated == y);
}

#[test]
fn no_gaussian_when_quantified() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let y = m.mk_var("y", m.sorts.int_sort);
    let one = m.mk_int(1);
    let y1 = m.mk_add([y, one]);
    let eq = m.mk_eq(x, y1);
    let zero = m.mk_int(0);
    let x0 = m.mk_ge(x, zero);
    let body = m.mk_and([eq, x0]);
    let forall = m.mk_forall([("q", m.sorts.int_sort)], body);
    let r = gaussian_eliminate(&[forall], &mut m);
    assert!(!r.changed);
    assert!(r.eliminations.is_empty());
}
