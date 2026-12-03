//! `tests`: tests for `nl_eval`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_traits::Signed;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(BigInt::from(n))
}

#[test]
fn test_pr31_eval_product_equation() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("qx", int_sort);
    let y = tm.mk_var("qy", int_sort);
    let product = tm.mk_mul(vec![x, y]);
    let twelve = tm.mk_int(12);
    let goal = tm.mk_eq(product, twelve);

    let mut interp = Interpretation::empty();
    interp.pin_int(x, BigInt::from(3));
    interp.pin_int(y, BigInt::from(4));
    assert!(holds_under(&[goal], &tm, &interp));

    let mut wrong = Interpretation::empty();
    wrong.pin_int(x, BigInt::from(3));
    wrong.pin_int(y, BigInt::from(5));
    assert!(!holds_under(&[goal], &tm, &wrong));
}

#[test]
fn test_pr31_eval_unassigned_leaf_refuses() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("ux", int_sort);
    let zero = tm.mk_int(0);
    let goal = tm.mk_ge(x, zero);
    let interp = Interpretation::empty();
    assert_eq!(evaluate(goal, &tm, &interp), None);
    assert!(!holds_under(&[goal], &tm, &interp));
}

#[test]
fn test_pr31_eval_euclidean_div_mod_signs() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let m = tm.mk_var("dm", int_sort);
    let n = tm.mk_var("dn", int_sort);
    let quotient = tm.mk_div(m, n);
    let residue = tm.mk_mod(m, n);

    // (div (- 7) 2) = -4 and (mod (- 7) 2) = 1.
    let mut interp = Interpretation::empty();
    interp.pin_int(m, BigInt::from(-7));
    interp.pin_int(n, BigInt::from(2));
    assert_eq!(
        evaluate(quotient, &tm, &interp).and_then(|v| v.as_num().cloned()),
        Some(rat(-4))
    );
    assert_eq!(
        evaluate(residue, &tm, &interp).and_then(|v| v.as_num().cloned()),
        Some(rat(1))
    );

    // (div 7 (- 2)) = -3 and (mod 7 (- 2)) = 1.
    let mut interp = Interpretation::empty();
    interp.pin_int(m, BigInt::from(7));
    interp.pin_int(n, BigInt::from(-2));
    assert_eq!(
        evaluate(quotient, &tm, &interp).and_then(|v| v.as_num().cloned()),
        Some(rat(-3))
    );
    assert_eq!(
        evaluate(residue, &tm, &interp).and_then(|v| v.as_num().cloned()),
        Some(rat(1))
    );
}

/// The i64 fast path in `euclidean` must agree with the exact bignum
/// fallback on every corner it can take, and must FALL BACK on the
/// corners it cannot (i64::MIN / -1 overflows the checked machine ops;
/// wider-than-i64 operands route to bignums directly).  Pins the
/// equivalence by evaluating the same value pairs through the public
/// path and comparing against the mathematically expected Euclidean
/// results (regression for the fast path added in scan #2 item #3).
#[test]
fn test_euclidean_fast_path_matches_bignum_fallback() {
    let tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    // (m, n) pairs chosen to hit: both signs, |n| = 1, exact division,
    // correction on both branches, i64 rails, and the overflow fallback.
    let cases: &[(i64, i64)] = &[
        (7, 2),
        (-7, 2),
        (7, -2),
        (-7, -2),
        (6, 3),
        (-6, 3),
        (6, -3),
        (-6, -3),
        (5, 1),
        (5, -1),
        (-5, -1),
        (i64::MAX, 3),
        (i64::MIN + 1, 3),
        (i64::MIN, i64::MAX),
        (i64::MIN, -1), // checked_div overflow: must fall back to bignums
    ];
    for &(m, n) in cases {
        let bm = BigInt::from(m);
        let bn = BigInt::from(n);
        let expected_q = &bm / &bn
            + if (&bm - (&bm / &bn) * &bn).is_negative() {
                if bn.is_positive() {
                    BigInt::from(-1)
                } else {
                    BigInt::one()
                }
            } else {
                BigInt::zero()
            };
        let expected_r = &bm - &expected_q * &bn;
        // Reference: 0 <= r < |n| by the Euclidean convention.
        assert!(!expected_r.is_negative() && expected_r < bn.abs());

        let q = euclidean(
            &tm,
            int_sort,
            BigRational::from(bm.clone()),
            BigRational::from(bn.clone()),
            DivPart::Quotient,
        )
        .and_then(|v| v.as_num().cloned());
        let r = euclidean(
            &tm,
            int_sort,
            BigRational::from(bm.clone()),
            BigRational::from(bn.clone()),
            DivPart::Residue,
        )
        .and_then(|v| v.as_num().cloned());
        assert_eq!(
            q,
            Some(BigRational::from(expected_q.clone())),
            "quotient {m}/{n}"
        );
        assert_eq!(
            r,
            Some(BigRational::from(expected_r.clone())),
            "residue {m}%{n}"
        );
    }
    // Wider-than-i64 operands route through bignums (the fallback path).
    let big = BigInt::from(i64::MAX as i128 + 7);
    let q = euclidean(
        &tm,
        int_sort,
        BigRational::from(big.clone()),
        BigRational::from_integer(BigInt::from(3)),
        DivPart::Quotient,
    )
    .and_then(|v| v.as_num().cloned());
    assert_eq!(q, Some(BigRational::from_integer(&big / BigInt::from(3))));
}

#[test]
fn test_pr31_eval_zero_divisor_refuses() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let m = tm.mk_var("zm", int_sort);
    let zero = tm.mk_int(0);
    let quotient = tm.mk_div(m, zero);
    let mut interp = Interpretation::empty();
    interp.pin_int(m, BigInt::from(5));
    assert_eq!(evaluate(quotient, &tm, &interp), None);
}

#[test]
fn test_pr31_eval_ite_skips_undefined_branch() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("ix", int_sort);
    let zero = tm.mk_int(0);
    let one = tm.mk_int(1);
    let guard = tm.mk_eq(x, zero);
    let risky = tm.mk_div(one, x);
    let selected = tm.mk_ite(guard, zero, risky);
    let goal = tm.mk_eq(selected, zero);

    // x = 0 takes the safe branch; the `div` by zero is never demanded.
    let mut interp = Interpretation::empty();
    interp.pin_int(x, BigInt::from(0));
    assert!(holds_under(&[goal], &tm, &interp));
}

/// An `Ite` must take the value of the branch its *condition* selected,
/// never of whichever branch happens to be in the shared memo already.
///
/// The shape below is the one that made this go wrong. Terms are
/// hash-consed, so the literal `5` inside the `ite` and the literal `5` in
/// the trailing `(= y 5)` conjunct are one and the same node. The walker
/// folds the conjuncts back-to-front, so `(= y 5)` memoises that shared `5`
/// *before* the `ite` is folded – and a fold that merely asked "is the then
/// branch memoised?" then answered `5` for an `ite` whose condition is
/// false and whose else branch is `7`. That turns an unsatisfiable
/// assertion into a `true`, i.e. a fabricated model.
#[test]
fn test_pr31_ite_memo_respects_condition() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("mx", int_sort);
    let y = tm.mk_var("my", int_sort);
    let zero = tm.mk_int(0);
    let five = tm.mk_int(5);
    let seven = tm.mk_int(7);

    let x_is_zero = tm.mk_eq(x, zero);
    let selected = tm.mk_ite(x_is_zero, five, seven);
    let x_is_nonzero = tm.mk_not(x_is_zero);
    let y_matches_ite = tm.mk_eq(y, selected);
    let y_is_five = tm.mk_eq(y, five);
    let conjunction = tm.mk_and(vec![x_is_nonzero, y_matches_ite, y_is_five]);

    // x = 1 falsifies the condition, so the `ite` is 7 and `y` would have
    // to be both 7 and 5. No interpretation satisfies this.
    let mut interp = Interpretation::empty();
    interp.pin_int(x, BigInt::from(1));
    interp.pin_int(y, BigInt::from(5));
    assert!(
        !holds_under(&[conjunction], &tm, &interp),
        "x != 0 selects the else branch (7), so y = 5 cannot hold"
    );

    // The same assertion split into separately-ordered formulas, so the
    // shared `5` is memoised by an earlier formula rather than by an
    // earlier conjunct.
    let split = [y_is_five, x_is_nonzero, y_matches_ite];
    assert!(
        !holds_under(&split, &tm, &interp),
        "formula order must not change which branch an ite reports"
    );

    // And the interpretation that *does* satisfy it still evaluates true,
    // so the guard is not simply refusing everything.
    let mut satisfying = Interpretation::empty();
    satisfying.pin_int(x, BigInt::from(1));
    satisfying.pin_int(y, BigInt::from(7));
    let consistent = tm.mk_and(vec![x_is_nonzero, y_matches_ite]);
    assert!(holds_under(&[consistent], &tm, &satisfying));
}

/// The mirror image: the *else* term pre-memoised while the condition
/// selects the then branch. This direction was never mis-folded (the walk
/// always memoises the branch it demanded, so the then branch was already
/// present), so this is a standing guard against the fix being written
/// backwards rather than a second reproduction.
#[test]
fn test_pr31_ite_memo_guard_for_prememoised_else_branch() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("gx", int_sort);
    let y = tm.mk_var("gy", int_sort);
    let zero = tm.mk_int(0);
    let five = tm.mk_int(5);
    let seven = tm.mk_int(7);

    let x_is_zero = tm.mk_eq(x, zero);
    let selected = tm.mk_ite(x_is_zero, five, seven);
    let y_matches_ite = tm.mk_eq(y, selected);
    let y_is_seven = tm.mk_eq(y, seven);
    let conjunction = tm.mk_and(vec![x_is_zero, y_matches_ite, y_is_seven]);

    let mut interp = Interpretation::empty();
    interp.pin_int(x, BigInt::from(0));
    interp.pin_int(y, BigInt::from(7));
    assert!(
        !holds_under(&[conjunction], &tm, &interp),
        "x = 0 selects the then branch (5), so y = 7 cannot hold"
    );

    let mut satisfying = Interpretation::empty();
    satisfying.pin_int(x, BigInt::from(0));
    satisfying.pin_int(y, BigInt::from(5));
    let consistent = tm.mk_and(vec![x_is_zero, y_matches_ite]);
    assert!(holds_under(&[consistent], &tm, &satisfying));
}

#[test]
fn test_pr31_eval_read_over_write() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let array_sort = tm.sorts.array(int_sort, int_sort);
    let a = tm.mk_var("ra", array_sort);
    let i = tm.mk_int(1);
    let j = tm.mk_int(2);
    let v = tm.mk_int(9);
    let written = tm.mk_store(a, i, v);
    let read_same = tm.mk_select(written, i);
    let read_other = tm.mk_select(written, j);

    let mut interp = Interpretation::empty();
    interp.pin_fallback(a, Value::Num(rat(0)));
    assert_eq!(
        evaluate(read_same, &tm, &interp).and_then(|v| v.as_num().cloned()),
        Some(rat(9))
    );
    assert_eq!(
        evaluate(read_other, &tm, &interp).and_then(|v| v.as_num().cloned()),
        Some(rat(0))
    );
}

/// The congruence check must compare array-sorted arguments the way `=`
/// does – extensionally – not by the write list they happen to carry.
///
/// `a` and `store(store(a, i, v), i, v)` are the same array whenever
/// `a[i] = v`, but they are structurally different [`Value::Mapping`]s
/// (empty write list vs. two redundant writes). Pinning `f` apart on the
/// two is therefore a congruence violation, and an interpretation carrying
/// it is not a model however many formulas it satisfies.
#[test]
fn test_pr31_congruence_compares_arrays_extensionally() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let array_sort = tm.sorts.array(int_sort, int_sort);
    let a = tm.mk_var("ca", array_sort);
    let index = tm.mk_int(1);
    let value = tm.mk_int(4);
    let rewritten = tm.mk_store(a, index, value);
    let rewritten_twice = tm.mk_store(rewritten, index, value);

    let plain = tm.mk_apply("cf", [a], int_sort);
    let layered = tm.mk_apply("cf", [rewritten_twice], int_sort);
    let one = tm.mk_int(1);
    let two = tm.mk_int(2);
    let first = tm.mk_eq(plain, one);
    let second = tm.mk_eq(layered, two);

    // `a` reads 4 everywhere, so the two writes of 4 at index 1 change
    // nothing and the two arguments denote the same array.
    let mut interp = Interpretation::empty();
    interp.pin_fallback(a, Value::Num(rat(4)));
    interp.pin_int(plain, BigInt::from(1));
    interp.pin_int(layered, BigInt::from(2));
    assert!(
        !holds_under(&[first, second], &tm, &interp),
        "f applied to the same array twice cannot take two different values"
    );

    // Make the arrays genuinely different (`a[1]` is now 9, so the writes
    // do change something) and the same pinning is a legitimate model.
    let mut apart = Interpretation::empty();
    apart.pin_fallback(a, Value::Num(rat(9)));
    apart.pin_int(plain, BigInt::from(1));
    apart.pin_int(layered, BigInt::from(2));
    assert!(holds_under(&[first, second], &tm, &apart));
}

#[test]
fn test_pr31_eval_distinct_roots_refuse_equality() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let array_sort = tm.sorts.array(int_sort, int_sort);
    let a = tm.mk_var("ea", array_sort);
    let b = tm.mk_var("eb", array_sort);
    let goal = tm.mk_eq(a, b);
    let interp = Interpretation::empty();
    assert_eq!(evaluate(goal, &tm, &interp), None);
}

#[test]
fn test_pr31_eval_deep_term_does_not_overflow() {
    let mut tm = TermManager::new();
    let int_sort = tm.sorts.int_sort;
    let x = tm.mk_var("deep", int_sort);
    let one = tm.mk_int(1);
    let mut acc = x;
    for _ in 0..100_000 {
        acc = tm.mk_add(vec![acc, one]);
    }
    let hundred_thousand = tm.mk_int(100_000);
    let goal = tm.mk_eq(acc, hundred_thousand);
    let mut interp = Interpretation::empty();
    interp.pin_int(x, BigInt::from(0));
    assert!(holds_under(&[goal], &tm, &interp));
}
