//! `store_self_read_tests`: tests for `array_axioms`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use crate::Context;

/// Runs `script`, returns the final verdict line.
fn verdict(script: &str) -> String {
    let mut ctx = Context::new();
    let out = ctx.execute_script(script).expect("executes");
    out.iter()
        .rev()
        .find(|l| matches!(l.as_str(), "sat" | "unsat" | "unknown"))
        .cloned()
        .unwrap_or_else(|| "no-verdict".to_string())
}

/// Two stores writing DIFFERENT values at the SAME index, equated
/// through a variable chain – UNSAT by extensionality, and nothing in
/// the input selects at that index.  Before the eager axiom-1 family
/// (`build_store_self_reads`) every instantiation family here was
/// gated on an observed read, a separated pair, or a select term, so
/// this contradiction had no lever: EUF merged the three arrays (the
/// equalities are facts) but congruence closure had no selects to
/// close over, the refinement loop asserted nothing, and the solver
/// answered `sat`.  Z3: `unsat`.  Found through the TLA+ two-array BMC
/// shape (see `a_two_array_pluscal_spec_never_answers_a_false_clean`
/// in nixie-tla-check).
#[test]
fn equality_only_store_collision_is_unsat() {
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

/// The BMC branch shape in isolation: an UNCHANGED-style alias
/// (`x1 = x2`) simultaneously true with a branch update
/// (`x2 = store(x1, 1, 1)`) and an init chain pinning `x1[1] = 0`.
/// UNSAT – the alias forces `x1[1] = 1` – and again no select exists.
/// This is the exact committed-equality set the two-array pipeline
/// model used to accept, and the decoder then had to complete the
/// never-read point `x2[1]` against a contradictory model.
#[test]
fn branch_alias_and_init_chain_contradiction_is_unsat() {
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

/// The neighbouring SAT shape: identical write values at the same
/// index make the stores equal, and the arrangement is satisfiable
/// with free bases.  Pins that the new family does not over-refute.
#[test]
fn no_op_store_collision_stays_sat() {
    let script = r#"
(set-logic ALL)
(declare-fun f () (Array Int Int))
(declare-fun g () (Array Int Int))
(declare-fun b1 () (Array Int Int))
(declare-fun b2 () (Array Int Int))
(assert (= f (store b1 1 7)))
(assert (= f g))
(assert (= g (store b2 1 7)))
(check-sat)
"#;
    assert_eq!(verdict(script), "sat");
}

/// A disjunctive branch taking the store side while the alias side is
/// ruled out: satisfiable (the store's write makes the arrays differ),
/// and Z3 agrees.  The complement of
/// [`Self::branch_alias_and_init_chain_contradiction_is_unsat`]: with
/// the alias disjunct *negated*, the arrangement must survive.
#[test]
fn branch_disjunction_without_alias_stays_sat() {
    let script = r#"
(set-logic ALL)
(declare-fun x1 () (Array Int Int))
(declare-fun x2 () (Array Int Int))
(declare-fun b () (Array Int Int))
(assert (= x1 (store (store b 1 0) 2 0)))
(assert (or (= x1 x2) (= x2 (store x1 1 1))))
(assert (not (= x1 x2)))
(check-sat)
"#;
    assert_eq!(verdict(script), "sat");
}
