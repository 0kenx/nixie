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

/// Every application head is separated from its first argument: the
/// printer's output is what `NIXIE_THEORY_CONFLICT_DUMP` hands to z3, and
/// `(=x0 3)` / `(xorp q)` / `div a b)` are not SMT-LIB.  The spelling of
/// each two-place head, an uninterpreted application, and the real and the
/// integer division.
#[test]
fn every_head_is_separated_from_its_arguments() {
    let mut m = TermManager::new();
    let (i, r, b) = (m.sorts.int_sort, m.sorts.real_sort, m.sorts.bool_sort);
    let x = m.mk_var("x", i);
    let y = m.mk_var("y", i);
    let three = m.mk_int(3);
    let p = m.mk_var("p", b);
    let q = m.mk_var("q", b);
    let xr = m.mk_var("xr", r);
    let yr = m.mk_var("yr", r);
    let eq = m.mk_eq(x, three);
    let xor = m.mk_xor(p, q);
    let imp = m.mk_implies(p, q);
    let sub = m.mk_sub(x, y);
    let neg = m.mk_neg(x);
    let div = m.mk_div(x, y);
    let rdiv = m.mk_rdiv(xr, yr);
    let app = m.mk_apply("f", [x, y], i);
    let nullary = m.mk_apply("g", [], i);
    assert_eq!(to_smt2(&m, eq), "(= x 3)");
    assert_eq!(to_smt2(&m, xor), "(xor p q)");
    assert_eq!(to_smt2(&m, imp), "(=> p q)");
    assert_eq!(to_smt2(&m, sub), "(- x y)");
    assert_eq!(to_smt2(&m, neg), "(- x)");
    assert_eq!(to_smt2(&m, div), "(div x y)");
    assert_eq!(to_smt2(&m, rdiv), "(/ xr yr)");
    assert_eq!(to_smt2(&m, app), "(f x y)");
    assert_eq!(to_smt2(&m, nullary), "(g )");
}

/// `mod` printed as `(modB 16)` – the operator token without the trailing
/// space every other operator carries.  Balanced parens, so the shape test
/// above passed; and every `NIXIE_THEORY_CONFLICT_DUMP` file with a `mod`
/// antecedent was unreadable to z3, which is the one thing those files are
/// for (found when such a dump was the soundness oracle for the sign-split
/// conflict core, 2026-12-14).
#[test]
fn mod_is_separated_from_its_first_argument() {
    let m = &mut TermManager::new();
    let i = m.sorts.int_sort;
    let b = m.mk_var("B", i);
    let sixteen = m.mk_int(16);
    let md = m.mk_mod(b, sixteen);
    assert_eq!(to_smt2(m, md), "(mod B 16)");
    let one = m.mk_int(1);
    let plus = m.mk_add(vec![b, one]);
    let md_plus = m.mk_mod(plus, sixteen);
    assert_eq!(to_smt2(m, md_plus), "(mod (+ B 1) 16)");
}

/// A dump declares the variables of the formulas it prints; the
/// declarations must use the printer's own spelling of each name.  They
/// used to be emitted raw (`__sp_c#1#0`) under formulas that spelled them
/// sanitized (`__sp_c_1_0`), so z3 rejected the file at its first assert.
#[test]
fn collected_var_names_are_the_printed_spellings() {
    let m = &mut TermManager::new();
    let i = m.sorts.int_sort;
    let hashed = m.mk_var("__sp_c#1#0", i);
    let plain = m.mk_var("x", i);
    let two = m.mk_int(2);
    let two_hashed = m.mk_mul(vec![two, hashed]);
    let eq = m.mk_eq(two_hashed, plain);
    let printed = to_smt2(m, eq);
    assert_eq!(printed, "(= x (* __sp_c_1_0 2))");
    let mut names = BTreeSet::new();
    collect_var_names(m, eq, &mut names);
    assert_eq!(
        names.into_iter().collect::<Vec<_>>(),
        vec![to_smt2(m, hashed), to_smt2(m, plain)]
    );
    // Every declaration occurs in the formula, as a whole word.
    for name in ["__sp_c_1_0", "x"] {
        assert!(
            printed.split(['(', ')', ' ']).any(|tok| tok == name),
            "{name} is declared but not printed: {printed}"
        );
    }
}
