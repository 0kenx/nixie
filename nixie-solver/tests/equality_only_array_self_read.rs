//! Regression: a contradiction that lives entirely in array **equalities**
//! was answered `sat` (2026-09-23,
//! `agent/memory/studies/2026-09-23-equality-only-array-false-sat.md`).
//!
//! Every lazy array-axiom family was gated on something *observed* – a
//! `select` term, a read index, a separated pair – and a contradiction
//! among equated stores observes none of them: EUF merges the arrays,
//! congruence closure has no `select` to close over, and the search reports
//! a candidate model the array theory never refuted.  The fix is Z3's eager
//! axiom 1, `select(store(b, i, v), i) = v` for every store term
//! (`build_store_self_reads`), which gives congruence closure the reads.
//!
//! Both reproducers are `unsat` in z3 4.16.0 and were `sat` here before
//! the fix.  They were first pinned in a `store_self_read_tests` module
//! that is no longer in the tree; this file restores the pin (issue #253).

use nixie_solver::Context;

fn verdict(script: &str) -> String {
    let mut ctx = Context::new();
    let out = ctx.execute_script(script).expect("executes");
    out.into_iter()
        .find(|l| matches!(l.as_str(), "sat" | "unsat" | "unknown"))
        .expect("a verdict")
}

/// Two stores collide through an equated pair; nothing selects at 1.
/// `f = store(b1, 1, 1)`, `f = g`, `g = store(b2, 1, 2)`: the committed
/// equalities merge the two stores, so both write the same array at the
/// same index, and `1 = 2`.
#[test]
fn two_stores_colliding_through_an_equated_pair_are_unsat() {
    let script = r#"
(set-logic ALL)
(declare-fun f () (Array Int Int))
(declare-fun g () (Array Int Int))
(declare-fun b1 () (Array Int Int))
(declare-fun b2 () (Array Int Int))
(assert (= f (store b1 1 1)))
(assert (= f g))
(assert (= g (store b2 1 2)))
(check-sat)
"#;
    assert_eq!(verdict(script), "unsat");
}

/// The BMC branch shape in isolation: `x1 = x2`, `x2 = store(x1, 1, 1)`
/// and `x1 = store(store(b, 1, 0), 2, 0)` make `x1[1]` both `1` and `0`.
#[test]
fn a_store_chained_through_an_equality_cannot_keep_the_old_value() {
    let script = r#"
(set-logic ALL)
(declare-fun x1 () (Array Int Int))
(declare-fun x2 () (Array Int Int))
(declare-fun b () (Array Int Int))
(assert (= x1 x2))
(assert (= x2 (store x1 1 1)))
(assert (= x1 (store (store b 1 0) 2 0)))
(check-sat)
"#;
    assert_eq!(verdict(script), "unsat");
}
