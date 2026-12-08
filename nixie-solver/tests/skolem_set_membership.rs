//! The membership of a **Skolem witness** in a set (issue #184).
//!
//! `(not (forall ((q Int)) (or (not (set.member q t)) (= q 0))))` is
//! Skolemized at assert time into `(not (or (not (set.member sk t)) (= sk
//! 0)))` – but the set reduction had already run, over the *bound* `q`, and
//! the ground atom `(set.member sk t)` the search decides had no axioms: with
//! `t = {}` asserted, nothing said `sk` is not in `t`. The search answered
//! `sat`, the model check refused the model, and the answer was `unknown` –
//! for `t = {} /\ ~(t \subseteq {0})`, which is `unsat`. The reduction now
//! runs again over the Skolemized assertion.
use nixie_solver::Context;

fn first(script: &str) -> String {
    let mut context = Context::new();
    context
        .execute_script(script)
        .expect("script executes")
        .into_iter()
        .next()
        .unwrap_or_default()
}

const EMPTY: &str = "(set-logic ALL)\n\
     (declare-fun t () (Set Int))\n\
     (assert (= t (as set.empty (Set Int))))\n";

/// The negated universal `nixie-tla` writes for `~(t \subseteq {0})`.
#[test]
fn a_negated_universal_over_an_empty_set_is_unsat() {
    let script = format!(
        "{EMPTY}(assert (not (forall ((q Int)) (or (not (set.member q t)) (= q 0)))))\n(check-sat)\n"
    );
    assert_eq!(first(&script), "unsat");
}

/// The same obligation as a plain existential.
#[test]
fn an_existential_member_of_an_empty_set_is_unsat() {
    let script = format!(
        "{EMPTY}(assert (exists ((q Int)) (and (set.member q t) (not (= q 0)))))\n(check-sat)\n"
    );
    assert_eq!(first(&script), "unsat");
}

/// And over a set that has such a member, `sat`: the axioms only say what
/// the set theory says.
#[test]
fn a_negated_universal_over_a_set_with_a_witness_is_sat() {
    let script = "(set-logic ALL)\n\
         (declare-fun t () (Set Int))\n\
         (assert (= t (set.singleton 1)))\n\
         (assert (not (forall ((q Int)) (or (not (set.member q t)) (= q 0)))))\n\
         (check-sat)\n";
    assert_eq!(first(script), "sat");
}
