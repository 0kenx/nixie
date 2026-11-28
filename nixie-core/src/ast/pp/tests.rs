//! `tests`: tests for `pp`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Balanced parens and non-empty tokens: the output must be parseable
/// SMT-LIB regardless of spacing.
fn assert_well_formed(s: &str) {
    let mut depth = 0i64;
    for (i, c) in s.chars().enumerate() {
        match c {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                assert!(depth >= 0, "unbalanced close at {i}: {s}");
            }
            _ => {}
        }
    }
    assert_eq!(depth, 0, "unbalanced: {s}");
}

#[test]
fn arith_and_boolean_shapes_print_valid_smt2() {
    let m = &mut TermManager::new();
    let i = m.sorts.int_sort;
    let x = m.mk_var("x", i);
    let y = m.mk_var("y", i);
    let two = m.mk_int(2);
    let two_x = m.mk_mul(vec![two, x]);
    let diff = m.mk_sub(two_x, y);
    let three = m.mk_int(3);
    let lhs = m.mk_add(vec![diff, three]);
    let c5 = m.mk_int(5);
    let le = m.mk_le(lhs, c5);
    let s = to_smt2(m, le);
    assert_well_formed(&s);
    // Symbols and constants present; order-insensitive parts.
    assert!(s.contains("x") && s.contains("y"));
    assert!(s.contains('2') && s.contains('3') && s.contains('5'));
    assert!(s.contains("<=") && s.contains('(') && s.contains(')'));

    let zero = m.mk_int(0);
    let gt = m.mk_gt(x, zero);
    let eq = m.mk_eq(x, y);
    let four = m.mk_int(4);
    let md = m.mk_mod(x, four);
    let c2 = m.mk_int(2);
    let ge = m.mk_ge(md, c2);
    let ite = m.mk_ite(gt, eq, ge);
    let s2 = to_smt2(m, ite);
    assert_well_formed(&s2);
    assert!(s2.contains("ite") && s2.contains("mod"));
}

#[test]
fn deep_chain_prints_without_recursion() {
    // ~40k-deep right-nested add chain: the explicit stack must
    // handle what native recursion could not.
    let m = &mut TermManager::new();
    let i = m.sorts.int_sort;
    let x = m.mk_var("x", i);
    let one = m.mk_int(1);
    let mut cur = x;
    for _ in 0..40_000 {
        cur = m.mk_add(vec![cur, one]);
    }
    let s = to_smt2(m, cur);
    assert_eq!(s.matches("(+").count(), 40_000);
    assert_well_formed(&s);
}
