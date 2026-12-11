//! The caller's handle on a running check – [`Context::set_interrupt`] and
//! [`Context::set_search_poll`], the two halves of issue #144 – pinned at the
//! script surface.
//!
//! * A raised flag ends `check-sat` with `unknown`; it can do nothing else to
//!   a verdict, and an UNSAT instance under it is never answered `sat`.
//! * The `unknown` a raised flag produced is the cancel's, not the goal's: a
//!   later check searches for real, with no announcement of the lowering.
//! * The flag reaches the engines a `reset` rebuilt, and it is the poll hook
//!   that shows a caller the live search.
//!
//! The hard instances are pigeonhole (`pigeons > holes`, UNSAT) – as plain
//! Boolean clauses, and over the integers with cardinality constraints, which
//! puts the search behind theory callbacks.  Both are deterministic, and each
//! is big enough that the search is still under way when the flag is raised.

use nixie_sat::SearchPoll;
use nixie_solver::{Context, SolverResult};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};

/// A satisfiable QF_LIA goal that needs a decision.
const SAT_GOAL: &str = "
(set-logic QF_LIA)
(declare-const x Int)
(assert (and (>= x 3) (<= x 10)))
(assert (= (mod x 3) 2))
";

/// The goal declared, asserted, `(reset-assertions)`-ed and asserted again,
/// as one script: `execute_script` resolves each call's symbols against that
/// call's own declarations, so `x` has to be declared in the same string.
const SAT_GOAL_RESET_AND_ASSERTED_AGAIN: &str = "
(set-logic QF_LIA)
(declare-const x Int)
(assert (and (>= x 3) (<= x 10)))
(assert (= (mod x 3) 2))
(reset-assertions)
(assert (and (>= x 3) (<= x 10)))
(assert (= (mod x 3) 2))
";

/// Raise the flag, once and only once, from the search's own poll, after the
/// search has spent `after` conflicts; the hook itself never refuses.
fn arm(ctx: &mut Context, after: u64) -> (Arc<AtomicBool>, Arc<AtomicU64>) {
    let flag = Arc::new(AtomicBool::new(false));
    let seen = Arc::new(AtomicU64::new(0));
    ctx.set_interrupt(Arc::clone(&flag));
    ctx.set_search_poll(Some(SearchPoll::new({
        // The hook gets its own handles; the ones returned below are the
        // test's, on the same flag and counter.
        let flag = Arc::clone(&flag);
        let seen = Arc::clone(&seen);
        move |progress| {
            let conflicts = progress.stats.conflicts;
            seen.fetch_max(conflicts, Ordering::SeqCst);
            if conflicts >= after {
                flag.store(true, Ordering::SeqCst);
            }
            false
        }
    })));
    (flag, seen)
}

/// Pigeonhole as a QF_UF goal: one Boolean per (pigeon, hole), plain clauses.
fn boolean_pigeonhole(pigeons: usize, holes: usize) -> String {
    let mut script = String::from("(set-logic QF_UF)\n");
    for p in 0..pigeons {
        for h in 0..holes {
            script.push_str(&format!("(declare-const p{p}_{h} Bool)\n"));
        }
    }
    for p in 0..pigeons {
        let some: Vec<String> = (0..holes).map(|h| format!("p{p}_{h}")).collect();
        script.push_str(&format!("(assert (or {}))\n", some.join(" ")));
    }
    for h in 0..holes {
        for p1 in 0..pigeons {
            for p2 in (p1 + 1)..pigeons {
                script.push_str(&format!("(assert (or (not p{p1}_{h}) (not p{p2}_{h})))\n"));
            }
        }
    }
    script
}

/// Pigeonhole as a QF_LIA goal: pigeon `p` sits at an integer position in
/// `0..holes`, and no two pigeons share one – all-different over the
/// integers, where the conflicts are theory conflicts (disequality splits).
fn integer_pigeonhole(pigeons: usize, holes: usize) -> String {
    let mut script = String::from("(set-logic QF_LIA)\n");
    for p in 0..pigeons {
        script.push_str(&format!("(declare-const pos{p} Int)\n"));
        script.push_str(&format!(
            "(assert (and (>= pos{p} 0) (< pos{p} {holes})))\n"
        ));
    }
    for a in 0..pigeons {
        for b in (a + 1)..pigeons {
            script.push_str(&format!("(assert (not (= pos{a} pos{b})))\n"));
        }
    }
    script
}

/// Run `script` and hold it to the clean run a fixture needs: no `Err`, no
/// `(error …)` line.  A script that stops at an error keeps whatever it had
/// asserted so far, and an empty goal answers `sat` with no search at all –
/// so a broken fixture passes for a working one for as long as the `Err` is
/// not looked at.
fn run(ctx: &mut Context, script: &str) -> Vec<String> {
    let result = ctx.execute_script(script);
    assert!(
        result.is_ok(),
        "the script must run; it stopped with: {}",
        result
            .as_ref()
            .err()
            .map_or(String::new(), ToString::to_string)
    );
    let out = result.unwrap_or_default();
    assert!(
        !out.iter().any(|line| line.starts_with("(error")),
        "the script must run cleanly: {out:?}"
    );
    out
}

fn load(script: &str) -> Context {
    let mut ctx = Context::new();
    run(&mut ctx, script);
    ctx
}

/// A flag raised before the check ends it with `unknown` at the script
/// surface; lowered behind the solver's back, the next `(check-sat)` searches
/// and answers for the goal.
#[test]
fn a_raised_flag_ends_check_sat_with_unknown_and_a_lowered_one_searches_again() {
    let mut ctx = load(SAT_GOAL);
    assert_eq!(ctx.check_sat(), SolverResult::Sat, "the control");

    let flag = Arc::new(AtomicBool::new(false));
    ctx.set_interrupt(Arc::clone(&flag));
    flag.store(true, Ordering::SeqCst);
    assert_eq!(
        run(&mut ctx, "(check-sat)"),
        vec!["unknown".to_string()],
        "a check that starts cancelled answers unknown"
    );

    // No setter hears of the lowering. The cancel's `unknown` must not come
    // back for a check nobody cancelled.
    flag.store(false, Ordering::SeqCst);
    assert_eq!(
        ctx.check_sat(),
        SolverResult::Sat,
        "the unknown belonged to the cancel, not to the goal"
    );
    assert_eq!(ctx.check_sat(), SolverResult::Sat);
}

/// `clear_interrupt` takes the flag back entirely: a flag raised afterwards
/// changes nothing.
#[test]
fn a_taken_back_flag_is_no_longer_read() {
    let mut ctx = load(SAT_GOAL);
    let flag = Arc::new(AtomicBool::new(false));
    ctx.set_interrupt(Arc::clone(&flag));
    ctx.clear_interrupt();
    flag.store(true, Ordering::SeqCst);
    assert_eq!(ctx.check_sat(), SolverResult::Sat);
}

/// The flag is re-armed on the engines at every check entry, so it still ends
/// a check that `(reset-assertions)` precedes: the reset rebuilt the search
/// around it.
#[test]
fn the_flag_is_still_read_after_reset_assertions() {
    let mut ctx = Context::new();
    let flag = Arc::new(AtomicBool::new(false));
    ctx.set_interrupt(Arc::clone(&flag));
    run(&mut ctx, SAT_GOAL_RESET_AND_ASSERTED_AGAIN);
    assert_eq!(
        ctx.get_assertions().len(),
        2,
        "the goal is back after the reset"
    );
    flag.store(true, Ordering::SeqCst);
    assert_eq!(ctx.check_sat(), SolverResult::Unknown);
    flag.store(false, Ordering::SeqCst);
    assert_eq!(ctx.check_sat(), SolverResult::Sat);
}

/// The poll hook is shown the live search and can raise the flag from a poll:
/// the search ends with `unknown` soon after the moment it was asked to.
#[test]
fn a_flag_raised_from_the_poll_ends_the_search_with_unknown() {
    let mut ctx = load(&boolean_pigeonhole(8, 7));
    let (flag, seen) = arm(&mut ctx, 30);
    assert_eq!(ctx.check_sat(), SolverResult::Unknown);
    assert!(flag.load(Ordering::SeqCst), "the hook raised the flag");
    assert!(
        seen.load(Ordering::SeqCst) >= 30,
        "the hook reads the solver's own counters"
    );

    flag.store(false, Ordering::SeqCst);
    ctx.set_search_poll(None);
    assert_eq!(
        ctx.check_sat(),
        SolverResult::Unsat,
        "lowered and detached, the same goal is refuted"
    );
}

/// Behind theory callbacks the flag counts as much as the deadline: an UNSAT
/// integer instance interrupted mid-search is `unknown` – its conflicts are
/// simply no longer reported – and never `sat`.
#[test]
fn an_interrupted_integer_instance_is_never_answered_sat() {
    let mut ctx = load(&integer_pigeonhole(5, 4));
    let (flag, seen) = arm(&mut ctx, 30);
    assert_eq!(ctx.check_sat(), SolverResult::Unknown);
    assert!(
        seen.load(Ordering::SeqCst) >= 30,
        "the search was under way"
    );

    flag.store(false, Ordering::SeqCst);
    ctx.set_search_poll(None);
    assert_eq!(
        ctx.check_sat(),
        SolverResult::Unsat,
        "uninterrupted, the goal is refuted: the unknown above was the cancel's"
    );
}
