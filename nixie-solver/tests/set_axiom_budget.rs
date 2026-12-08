//! `set_axiom_budget` (`NIXIE_CAPS`): a reduction that would mint more
//! axioms than the budget stops and reports itself incomplete, and the
//! solver mints no more set axioms from then on. The verdict is `Unknown`
//! where it would have been decided on the full reduction – and never a
//! run out of memory, which is what the full reduction did on
//! `MC_LamportMutexTyped.tla` (550 000 axioms a pass, re-minted onto every
//! assertion).
use nixie_solver::Context;

fn run(script: &str) -> Vec<String> {
    let mut context = Context::new();
    context
        .execute_script(script)
        .expect("script executes")
        .into_iter()
        .map(|l| l.replace(' ', ""))
        .collect()
}

/// Two spellings of one set are equal on the full reduction; with a budget of
/// ten axioms the reduction stops before defining them, and the solver answers
/// `unknown` rather than `sat` on undefined membership atoms.
#[test]
fn over_the_budget_the_answer_is_unknown() {
    // nextest runs each test in its own process: the environment is ours.
    unsafe { std::env::set_var("NIXIE_CAPS", "set_axiom_budget=10") };
    let out = run("(set-logic ALL)\n\
         (declare-fun s () (Set Int))\n\
         (declare-fun t () (Set Int))\n\
         (assert (= s (set.union (set.singleton 1) (set.singleton 2))))\n\
         (assert (= t (set.union (set.singleton 2) (set.singleton 1))))\n\
         (assert (not (= s t)))\n\
         (check-sat)\n");
    assert_eq!(out[0], "unknown", "{out:?}");
}

/// With the budget high enough the same query is decided: `unsat`.
#[test]
fn under_the_budget_the_answer_stands() {
    unsafe { std::env::set_var("NIXIE_CAPS", "set_axiom_budget=100000") };
    let out = run("(set-logic ALL)\n\
         (declare-fun s () (Set Int))\n\
         (declare-fun t () (Set Int))\n\
         (assert (= s (set.union (set.singleton 1) (set.singleton 2))))\n\
         (assert (= t (set.union (set.singleton 2) (set.singleton 1))))\n\
         (assert (not (= s t)))\n\
         (check-sat)\n");
    assert_eq!(out[0], "unsat", "{out:?}");
}
