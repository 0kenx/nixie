//! The stack budget's end is a verdict (`nixie_base::stack`, issue #270).
//!
//! A recursive walker that is refused a level returns a stand-in and
//! unwinds; the check it served answers `unknown`, `(get-info
//! :reason-unknown)` names the budget, no model is published, and the
//! solver stays there until it is reset – a stand-in may sit in a cache no
//! later check can tell from the real thing.
//!
//! What the budget bounds on this path is stated plainly, because it was
//! measured: the walkers over a goal's Boolean structure run on explicit
//! stacks and spend none of it in proportion to their depth (a flat ~50 KiB
//! at 300 and at 3,000 levels, for `not`, `ite`, `and`, `bvadd`, `+`), so
//! what remains is the check's own bounded recursion.  The pins therefore
//! set a budget that admits no level below the frame that set it – refused
//! in every build, whatever its frames weigh – and the default budget,
//! which admits the walk.  Where depth drives a guarded walk, the
//! `nixie-tla-syntax` pin holds it: a PlusCal algorithm's statements.

use nixie_core::stack::{DEFAULT_LIMIT, RESERVE, StackBudget};
use nixie_solver::Context;

/// A goal with a term a few hundred levels deep: `(concat x (concat x … x))`,
/// its lowest bit equated with `x`.
fn script(depth: usize) -> String {
    let mut term = String::from("x");
    for _ in 0..depth {
        term = format!("(concat x {term})");
    }
    format!(
        "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 1))\n(assert (= ((_ extract 0 0) {term}) x))\n(check-sat)\n"
    )
}

/// A bit-vector adder chain `depth` levels deep, `(bvadd x (bvadd x … x))`:
/// its ring-polynomial rewrite recurses with the chain's depth, at about
/// 200 bytes a level natively and 290 on `wasm32` – the one walk measured
/// to overflow a small stack (2 MiB at 5,000 levels, before the budget).
fn adder_script(depth: usize) -> String {
    let mut term = String::from("x");
    for _ in 0..depth {
        term = format!("(bvadd x {term})");
    }
    format!(
        "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 8))\n(assert (= {term} x))\n(check-sat)\n"
    )
}

/// The thread the checks run on: 8 MiB, so that a refusal is the budget's
/// and never the stack's.
fn on_thread<R: Send + 'static>(body: impl FnOnce() -> R + Send + 'static) -> R {
    on_stack(8 << 20, body)
}

fn on_stack<R: Send + 'static>(stack: usize, body: impl FnOnce() -> R + Send + 'static) -> R {
    std::thread::Builder::new()
        .stack_size(stack)
        .name("stack-budget".to_string())
        .spawn(body)
        .expect("an 8 MiB test thread should spawn")
        .join()
        .expect("a check under the stack budget must not panic")
}

#[test]
fn a_check_whose_walk_fits_the_budget_is_answered() {
    on_thread(|| {
        StackBudget::set_limit(DEFAULT_LIMIT);
        let mut ctx = Context::new();
        let out = ctx
            .execute_script(&script(300))
            .expect("a check within the default budget must execute");
        assert_eq!(out, vec!["sat".to_string()]);
        assert!(!StackBudget::exhausted());
    });
}

#[test]
fn a_check_that_spends_the_budget_answers_unknown_and_names_it() {
    on_thread(|| {
        // No level below the frame that set the budget: the first recursive
        // walker the check enters is refused.
        StackBudget::set_limit(RESERVE);
        StackBudget::reset_high_water();
        let mut ctx = Context::new();
        let out = ctx
            .execute_script(&script(300))
            .expect("a check under the budget must execute");
        assert_eq!(
            out,
            vec!["unknown".to_string()],
            "a verdict computed over stand-ins is not published"
        );
        let reason = ctx
            .execute_script("(get-info :reason-unknown)")
            .expect("get-info must execute");
        assert_eq!(
            reason,
            vec!["(:reason-unknown \"stack budget exhausted\")".to_string()],
            "the reason names the budget"
        );
        let model = ctx
            .execute_script("(get-model)")
            .expect("get-model must execute");
        assert!(
            model[0].starts_with("(error"),
            "no model is published over stand-ins: {model:?}"
        );
        assert!(StackBudget::refusals() > 0, "a level was refused");
        assert!(!StackBudget::exhausted(), "the check took the refusal");
    });
}

#[test]
fn a_solver_that_spent_its_budget_stays_unknown_until_it_is_reset() {
    on_thread(|| {
        StackBudget::set_limit(RESERVE);
        let mut ctx = Context::new();
        let out = ctx
            .execute_script(&(script(300) + "(check-sat)\n(check-sat)\n"))
            .expect("the checks must execute");
        assert_eq!(out, vec!["unknown"; 3], "every check after the refusal");
        let mut fresh = Context::new();
        let out = fresh
            .execute_script(&script(4))
            .expect("a shallow goal must execute");
        assert_eq!(
            out,
            vec!["unknown".to_string()],
            "a new solver on the thread is held by the budget, not by another's refusal: the budget is the thread's"
        );
        StackBudget::set_limit(DEFAULT_LIMIT);
        let mut fresh = Context::new();
        let out = fresh
            .execute_script(&script(300))
            .expect("a check must execute");
        assert_eq!(
            out,
            vec!["sat".to_string()],
            "and with the budget lifted again a new solver is answered"
        );
    });
}

#[test]
fn an_adder_chain_that_overflowed_a_small_stack_now_ends_in_unknown() {
    // Lifted: the chain is answered, on a thread with room for it.
    on_stack(64 << 20, || {
        StackBudget::set_limit(usize::MAX / 4);
        let mut ctx = Context::new();
        let out = ctx
            .execute_script(&adder_script(10_000))
            .expect("the chain must execute on a roomy thread");
        assert_eq!(out, vec!["sat".to_string()]);
    });
    // A 1 MiB budget on a thread with room for it: 10,000 levels of the
    // rewrite are several MiB in any build, and the walk is refused where
    // before the budget 5,000 of them ran past a 2 MiB stack and aborted
    // the process.
    on_stack(16 << 20, || {
        StackBudget::set_limit(1 << 20);
        StackBudget::reset_high_water();
        let mut ctx = Context::new();
        let out = ctx
            .execute_script(&adder_script(10_000))
            .expect("a check under the budget must execute, not abort");
        assert_eq!(out, vec!["unknown".to_string()]);
        let reason = ctx
            .execute_script("(get-info :reason-unknown)")
            .expect("get-info must execute");
        assert_eq!(
            reason,
            vec!["(:reason-unknown \"stack budget exhausted\")".to_string()],
        );
        assert!(
            StackBudget::refusals() > 0 && StackBudget::high_water() >= (1 << 20) - RESERVE,
            "the ring-polynomial walk was stopped by the budget"
        );
    });
}
