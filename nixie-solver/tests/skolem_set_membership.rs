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

/// One connective deeper: the negated universal behind a disjunction. An
/// existential at positive polarity under `or` / `not (and ..)` is Skolemized
/// like a top-level one; left quantified, nothing decided it and the answer
/// was `unknown`. `nixie-tla` writes this shape for `t \subseteq S /\ d`.
#[test]
fn a_negated_universal_behind_a_disjunction_is_skolemized() {
    let shapes = [
        "(assert (or (not (forall ((q Int)) (or (not (set.member q t)) (= q 0)))) d))",
        "(assert (not (and (forall ((q Int)) (or (not (set.member q t)) (= q 0))) (not d))))",
        "(assert (=> (not d) (not (forall ((q Int)) (or (not (set.member q t)) (= q 0))))))",
    ];
    for shape in shapes {
        let script =
            format!("{EMPTY}(declare-fun d () Bool)\n(assert (not d))\n{shape}\n(check-sat)\n");
        assert_eq!(first(&script), "unsat", "{shape}");
        // With a member outside `{0}` the witness exists.
        let script = format!(
            "(set-logic ALL)\n(declare-fun t () (Set Int))\n(declare-fun d () Bool)\n\
             (assert (= t (set.singleton 1)))\n(assert (not d))\n{shape}\n(check-sat)\n"
        );
        assert_eq!(first(&script), "sat", "{shape}");
    }
}

/// An existential whose polarity is not fixed – under an `ite` condition – is
/// left alone: Skolemizing it would decide a formula the input does not state.
#[test]
fn an_existential_under_an_ite_condition_is_not_skolemized() {
    let script = "(set-logic ALL)\n\
         (declare-fun d () Bool)\n\
         (declare-fun y () Int)\n\
         (assert (or (ite (exists ((x Int)) (> x y)) false true) d))\n\
         (assert (not d))\n\
         (check-sat)\n";
    assert_ne!(first(script), "sat");
}

/// `n` string variables, each pinned to a literal and stated a member of a
/// literal set of `width` strings, beside `t = {}` and `~(t \subseteq {..})`
/// – the negation of a type invariant, as `nixie-tla` writes it at step 0.
fn type_invariant_negation(n: usize, width: usize) -> String {
    let mut script = String::from(
        "(set-logic ALL)\n(declare-fun t () (Set String))\n(assert (= t (as set.empty (Set String))))\n",
    );
    let mut conjuncts = vec![
        "(forall ((q String)) (or (not (set.member q t)) (set.member q (set.union (set.singleton \"a\") (set.singleton \"b\")))))"
            .to_string(),
    ];
    for i in 0..n {
        script.push_str(&format!(
            "(declare-fun v{i} () String)\n(assert (= v{i} \"s{i}_0\"))\n"
        ));
        let mut set = format!("(set.singleton \"s{i}_0\")");
        for j in 1..width {
            set = format!("(set.union {set} (set.singleton \"s{i}_{j}\"))");
        }
        conjuncts.push(format!("(set.member v{i} {set})"));
    }
    script.push_str(&format!(
        "(assert (not (and {})))\n(check-sat)\n",
        conjuncts.join(" ")
    ));
    script
}

/// The negated universal behind a conjunction of string memberships. The set
/// reduction's axioms are conjoined to the assertion before the Skolemizer
/// scans it, and with ten memberships of ten strings they were past the
/// scan's conjunct cap: the universal was never Skolemized, the search set
/// its Boolean freely, and the answer was `unknown` (issue #199). The cap now
/// counts the quantified conjuncts only.
#[test]
fn a_negated_universal_beside_many_memberships_is_skolemized() {
    assert_eq!(first(&type_invariant_negation(2, 3)), "unsat");
    assert_eq!(first(&type_invariant_negation(10, 10)), "unsat");
}
