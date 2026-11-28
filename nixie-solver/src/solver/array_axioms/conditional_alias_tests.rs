//! `conditional_alias_tests`: tests for `array_axioms`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use crate::Context;
use nixie_core::ast::TermManager;

/// A satisfiable two-array goal every disjunct of whose transition-like
/// assertions equates a variable with a store: the conditional-alias
/// shape.  Satisfiable by driving the second index (`pc@2 1 -> 2 -> pc2
/// index 1 untouched`), so any `unsat` here is a fabricated lemma.
///
/// Found as a false `unsat` on a PlusCal-translated two-process
/// specification (multiprocess translations put every
/// `pc' = [pc EXCEPT ![self] = ...]` inside the transition relation's
/// disjunction, so *every* alias they contain is conditional): the
/// upward aliased read-over-write loop iterated `aliases` – which
/// deliberately includes conditional aliases for the guarded families –
/// and asserted the unguarded miss-case lemmas as facts, killing the
/// satisfiable interleavings.  The gate is `asserted_aliases`.
#[test]
fn conditional_alias_upward_read_over_write_does_not_fabricate() {
    let script = r#"
(declare-fun x0 () (Array Int Int)) (declare-fun x1 () (Array Int Int)) (declare-fun x2 () (Array Int Int))
(declare-fun pc0 () (Array Int Int)) (declare-fun pc1 () (Array Int Int)) (declare-fun pc2 () (Array Int Int))
(declare-fun bs () (Array Int Int)) (declare-fun bi () (Array Int Int))
(assert (= pc0 (store (store bs 1 0) 2 0)))
(assert (= x0 (store (store bi 1 0) 2 0)))
(assert (or
  (and (= 0 (select pc0 1)) (= x1 (store x0 1 1)) (= pc1 (store pc0 1 1)))
  (and (= (select pc0 1) 1) (= pc1 (store pc0 1 2)) (= x1 x0))
  (and (= 0 (select pc0 2)) (= x1 (store x0 2 1)) (= pc1 (store pc0 2 1)))
  (and (= (select pc0 2) 1) (= pc1 (store pc0 2 2)) (= x1 x0))))
(assert (or
  (and (= 0 (select pc1 1)) (= x2 (store x1 1 1)) (= pc2 (store pc1 1 1)))
  (and (= (select pc1 1) 1) (= pc2 (store pc1 1 2)) (= x2 x1))
  (and (= 0 (select pc1 2)) (= x2 (store x1 2 1)) (= pc2 (store pc1 2 1)))
  (and (= (select pc1 2) 1) (= pc2 (store pc1 2 2)) (= x2 x1))))
(assert (not (= 2 (select pc2 1))))
(check-sat)
"#;
    let mut ctx = Context::new();
    let out = ctx.execute_script(script).expect("executes");
    let verdict = out
        .iter()
        .rev()
        .find(|l| matches!(l.as_str(), "sat" | "unsat" | "unknown"))
        .cloned()
        .unwrap_or_else(|| "no-verdict".to_string());
    assert_eq!(verdict, "sat");
}

/// The bug's signature in isolation: the miss-case lemma
/// `i != j => select(var, j) = select(base, j)` read off a CONDITIONAL
/// alias simplifies, when `i` and `j` are distinct literals, to the bare
/// unguarded equality `select(x1, 2) = select(x2, 2)` – false in the
/// branch that stores at index 2 instead.  Z3 confirms the goal is sat;
/// this pins that our verdict agrees.
#[test]
fn conditional_alias_miss_case_lemma_is_guarded() {
    let mut tm = TermManager::new();
    let script = r#"
(declare-fun x1 () (Array Int Int)) (declare-fun x2 () (Array Int Int))
(assert (or (= x2 (store x1 1 1)) (= x2 (store x1 2 1))))
(assert (not (= (select x1 2) (select x2 2))))
(check-sat)
"#;
    let mut ctx = Context::new();
    let _ = &mut tm;
    let out = ctx.execute_script(script).expect("executes");
    let verdict = out
        .iter()
        .rev()
        .find(|l| matches!(l.as_str(), "sat" | "unsat" | "unknown"))
        .cloned()
        .unwrap_or_else(|| "no-verdict".to_string());
    assert_eq!(verdict, "sat");
}
