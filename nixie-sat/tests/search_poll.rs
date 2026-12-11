//! The search's poll hook ([`Solver::set_poll`]): what it is shown, how often
//! it is called, and the two things it may do to the search.
//!
//! 1. **It is called before any work, then at most once per 256 polls.**
//! 2. **It sees the live search** – the counters are the solver's own, read
//!    at the call, and they never go backwards.
//! 3. **Returning `true` ends the search with `Unknown`** – never a verdict –
//!    at the poll it is returned from.
//! 4. **Waiting holds the search still** and lets it finish correctly once
//!    released: a pause is a hook that does not return.
//!
//! Every count below comes from a deterministic search on pigeonhole
//! `pigeons > holes` (UNSAT), so an unhooked solve of the same instance is
//! the yardstick a cut short one is measured against.

use nixie_sat::{SearchPoll, SearchProgress, Solver, SolverResult};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, mpsc};
use std::thread;
use std::time::Duration;

/// Pigeonhole `pigeons > holes` (UNSAT): a deterministic search of a few
/// thousand conflicts at (8,7) – enough for the throttle to show, small
/// enough to finish in well under a second without optimisation.
fn add_pigeonhole(solver: &mut Solver, pigeons: usize, holes: usize) {
    for _ in 0..pigeons * holes {
        solver.new_var();
    }
    let var = |p: usize, h: usize| (p * holes + h + 1) as i32;
    for p in 0..pigeons {
        let clause: Vec<i32> = (0..holes).map(|h| var(p, h)).collect();
        solver.add_clause_dimacs(&clause);
    }
    for h in 0..holes {
        for p1 in 0..pigeons {
            for p2 in (p1 + 1)..pigeons {
                solver.add_clause_dimacs(&[-var(p1, h), -var(p2, h)]);
            }
        }
    }
}

/// The conflicts an unhooked solve of the yardstick instance spends.
fn unhooked_conflicts() -> u64 {
    let mut solver = Solver::new();
    add_pigeonhole(&mut solver, 8, 7);
    assert_eq!(solver.solve(), SolverResult::Unsat);
    solver.stats().conflicts
}

/// A hook that returns `true` on its very first poll ends the search before
/// it starts: `Unknown`, not one conflict, and exactly one call.
#[test]
fn a_hook_that_refuses_at_its_first_poll_ends_the_search_before_any_work() {
    let calls = Arc::new(AtomicUsize::new(0));
    let mut solver = Solver::new();
    add_pigeonhole(&mut solver, 8, 7);
    let seen = Arc::clone(&calls);
    solver.set_poll(Some(SearchPoll::new(move |_| {
        seen.fetch_add(1, Ordering::SeqCst);
        true
    })));
    assert_eq!(solver.solve(), SolverResult::Unknown);
    assert_eq!(
        solver.stats().conflicts,
        0,
        "the first poll precedes the search: a hook that refuses there must \
         not cost a conflict"
    );
    assert_eq!(calls.load(Ordering::SeqCst), 1);
}

/// The hook is shown the live counters and may end the search from a poll:
/// `Unknown`, with a fraction of the search an unhooked solve spends.
#[test]
fn the_hook_sees_the_live_search_and_can_end_it_from_a_poll() {
    let seen = Arc::new(std::sync::Mutex::new(Vec::new()));
    let mut solver = Solver::new();
    add_pigeonhole(&mut solver, 8, 7);
    let record = Arc::clone(&seen);
    solver.set_poll(Some(SearchPoll::new(move |progress: &SearchProgress| {
        record
            .lock()
            .expect("the test's own record is never held elsewhere")
            .push((progress.stats.conflicts, progress.decision_level));
        progress.stats.conflicts >= 40
    })));
    assert_eq!(solver.solve(), SolverResult::Unknown);
    let seen = seen
        .lock()
        .expect("the test's own record is never held elsewhere");
    let full = unhooked_conflicts();
    assert!(
        full > 400,
        "the yardstick must be a real search for the cut below to mean anything \
         (got {full} conflicts)"
    );
    assert_eq!(
        seen.first().copied(),
        Some((0, 0)),
        "the first poll precedes the search"
    );
    let (last, _) = seen.last().copied().unwrap_or((0, 0));
    assert!(
        (40..=full / 4).contains(&last),
        "the search ends at the poll that refused: at least the 40 conflicts asked \
         for, at most a quarter of the {full} an unhooked solve spends (saw {last})"
    );
    assert!(
        seen.windows(2).all(|w| w[0].0 <= w[1].0),
        "the counters are the solver's own, read at the call: never backwards"
    );
    assert!(
        seen.iter().skip(1).any(|&(_, level)| level > 0),
        "the decision level is the trail's: a search under way sits above the root"
    );
}

/// The throttle: over a whole search, the hook is called far less often than
/// the loop iterates.
#[test]
fn the_hook_is_called_at_most_once_per_256_polls() {
    let calls = Arc::new(AtomicUsize::new(0));
    let mut solver = Solver::new();
    add_pigeonhole(&mut solver, 8, 7);
    let count = Arc::clone(&calls);
    solver.set_poll(Some(SearchPoll::new(move |_| {
        count.fetch_add(1, Ordering::SeqCst);
        false
    })));
    assert_eq!(solver.solve(), SolverResult::Unsat);
    let stats = solver.stats();
    let polls_at_least = stats.decisions + stats.conflicts;
    let calls = calls.load(Ordering::SeqCst) as u64;
    assert!(
        calls * 100 < polls_at_least,
        "a hook that never refuses leaves the verdict alone, and is heard rarely: \
         {calls} calls for at least {polls_at_least} polls"
    );
}

/// A hook that does not return holds the search still, and the search then
/// finishes correctly: a pause is a hook that waits.
#[test]
fn a_hook_that_waits_holds_the_search_and_lets_it_finish() {
    let go = Arc::new(AtomicBool::new(false));
    let calls = Arc::new(AtomicUsize::new(0));
    let paused_at = Arc::new(AtomicU64::new(0));
    let (paused_tx, paused_rx) = mpsc::channel::<()>();
    let (done_tx, done_rx) = mpsc::channel::<SolverResult>();

    let mut solver = Solver::new();
    add_pigeonhole(&mut solver, 8, 7);
    let (count, held, release) = (Arc::clone(&calls), Arc::clone(&paused_at), Arc::clone(&go));
    solver.set_poll(Some(SearchPoll::new(move |progress: &SearchProgress| {
        if count.fetch_add(1, Ordering::SeqCst) == 0 {
            held.store(progress.stats.conflicts, Ordering::SeqCst);
            let _ = paused_tx.send(());
            while !release.load(Ordering::SeqCst) {
                thread::yield_now();
            }
        }
        false
    })));

    let worker = thread::spawn(move || {
        let result = solver.solve();
        let _ = done_tx.send(result);
        solver.stats().conflicts
    });

    // The search is held at its first poll until the test says otherwise.
    paused_rx.recv().expect("the hook signals its first poll");
    // Longer than the whole unhooked search takes: were the hook not holding
    // the search, it would have finished and reported by now.
    thread::sleep(Duration::from_millis(100));
    assert_eq!(
        calls.load(Ordering::SeqCst),
        1,
        "the search is still inside the hook: no second poll while it waits"
    );
    assert!(
        done_rx.try_recv().is_err(),
        "the search cannot finish while the hook holds it"
    );
    assert_eq!(
        paused_at.load(Ordering::SeqCst),
        0,
        "it was held before any conflict"
    );

    go.store(true, Ordering::SeqCst);
    assert_eq!(
        done_rx.recv().expect("the search reports once released"),
        SolverResult::Unsat,
        "a held search finishes with the right verdict once it goes on"
    );
    let spent = worker.join().expect("the solver thread must not panic");
    assert_eq!(
        spent,
        unhooked_conflicts(),
        "the pause costs the search nothing"
    );
}

/// Detaching the hook takes it off entirely: the search runs unhooked, to
/// its verdict, and the hook is not called again.
#[test]
fn a_detached_hook_is_not_called() {
    let calls = Arc::new(AtomicUsize::new(0));
    let mut solver = Solver::new();
    add_pigeonhole(&mut solver, 8, 7);
    let count = Arc::clone(&calls);
    solver.set_poll(Some(SearchPoll::new(move |_| {
        count.fetch_add(1, Ordering::SeqCst);
        true
    })));
    assert_eq!(solver.solve(), SolverResult::Unknown);
    let before = calls.load(Ordering::SeqCst);
    solver.set_poll(None);
    assert_eq!(solver.solve(), SolverResult::Unsat);
    assert_eq!(
        calls.load(Ordering::SeqCst),
        before,
        "a detached hook is silent"
    );
}
