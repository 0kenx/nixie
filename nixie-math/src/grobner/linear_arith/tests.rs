//! `tests`: tests for `linear_arith`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

// ========  ========
// Whitebox regression test for the Fourier-Motzkin resolvent used by
// the linear inequality decision procedure (`decide_linear_arms` /
// `linear_system_sat`). Public-API-level coverage of `check_sat` with
// linear inequalities lives in
// `nixie-math/tests/audit_qe_math_follow.rs` (it needs no access to
// these private internals).
// ========  ========

#[test]
fn test_fm_eliminate_var_combines_strict_and_non_strict_correctly() {
    // Directly exercise the Fourier-Motzkin resolvent: x >= 0 (lower,
    // non-strict) and -x > 0 i.e. x < 0 (upper, strict) eliminate to
    // `0 > 0`, which is false -- so the pair is Unsat. The combined
    // atom must inherit strictness from its strict parent.
    let ge = LinearAtom::from_polynomial(&Polynomial::from_var(0), Relation::GreaterEqual);
    let lt = LinearAtom::from_polynomial(&Polynomial::from_var(0), Relation::Less);

    let resolved = fm_eliminate_var(vec![ge, lt], 0).expect("small system stays under cap");
    assert_eq!(resolved.len(), 1);
    assert!(resolved[0].coeffs.is_empty());
    assert!(
        resolved[0].strict,
        "resolvent of a strict parent must be strict"
    );
    assert!(
        !resolved[0].constant.is_positive() && !resolved[0].constant.is_negative(),
        "0 > 0 must reduce to a false constant atom (constant == 0, strict)"
    );
}
