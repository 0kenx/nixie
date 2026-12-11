//! The flag a poll hook is read under when the caller attached none: it is
//! the engine's own, never raised, and never mistaken for a caller's. These
//! are the crate's own tests because what they read – `control` – is
//! `pub(crate)`; what the hook does is pinned from outside in
//! `tests/search_poll.rs`.

use super::*;

/// A caller's flag, raised or not: a fresh `Arc<AtomicBool>`.
fn caller_flag() -> Arc<AtomicBool> {
    Arc::new(AtomicBool::new(false))
}

/// A hook that refuses at once, so a solve under it ends immediately.
fn refusing_hook() -> SearchPoll {
    SearchPoll::new(|_| true)
}

#[test]
fn a_hook_with_no_flag_of_the_callers_is_read_under_one_of_the_engines_own() {
    let mut solver = Solver::new();
    assert!(
        solver.control.interrupt.is_none(),
        "a fresh search reads no flag"
    );
    solver.set_poll(Some(refusing_hook()));
    assert!(
        solver.reading_own_flag(),
        "the hook is read where a flag is, so the engine puts one there"
    );
    assert_eq!(
        solver.solve(),
        SolverResult::Unknown,
        "and the hook is heard"
    );
}

#[test]
fn detaching_the_hook_takes_the_engines_own_flag_back() {
    let mut solver = Solver::new();
    solver.set_poll(Some(refusing_hook()));
    solver.set_poll(None);
    assert!(
        solver.control.interrupt.is_none(),
        "detached means nothing left to read"
    );
    assert!(solver.control.own_flag.is_none());
}

#[test]
fn a_callers_flag_replaces_the_engines_own_and_outlives_the_hook() {
    let mut solver = Solver::new();
    solver.set_poll(Some(refusing_hook()));
    let flag = caller_flag();
    solver.set_interrupt(Arc::clone(&flag));
    assert!(
        !solver.reading_own_flag(),
        "the caller's flag is the one read now"
    );
    assert!(
        solver
            .control
            .interrupt
            .as_ref()
            .is_some_and(|read| Arc::ptr_eq(read, &flag))
    );

    // Detaching the hook must not take a caller's flag with it.
    solver.set_poll(None);
    assert!(
        solver
            .control
            .interrupt
            .as_ref()
            .is_some_and(|read| Arc::ptr_eq(read, &flag)),
        "a caller's flag is the caller's"
    );
}

#[test]
fn taking_the_flag_back_leaves_a_hook_one_to_be_read_under() {
    let mut solver = Solver::new();
    solver.set_interrupt(caller_flag());
    solver.set_poll(Some(refusing_hook()));
    solver.clear_interrupt();
    assert!(
        solver.reading_own_flag(),
        "a hook with the caller's flag taken back is still read"
    );
    solver.set_poll(None);
    assert!(solver.control.interrupt.is_none());
}

#[test]
fn taking_the_flag_back_with_no_hook_takes_it_back() {
    let mut solver = Solver::new();
    solver.set_interrupt(caller_flag());
    solver.clear_interrupt();
    assert!(solver.control.interrupt.is_none());
    assert!(solver.control.own_flag.is_none());
}

/// Re-arming a `None` hook at every check entry, as `nixie-solver` does,
/// leaves a caller's flag alone and never installs one.
#[test]
fn re_arming_no_hook_changes_nothing() {
    let mut solver = Solver::new();
    solver.set_poll(None);
    assert!(
        solver.control.interrupt.is_none(),
        "no hook, no flag of the engine's"
    );
    let flag = caller_flag();
    solver.set_interrupt(Arc::clone(&flag));
    solver.set_poll(None);
    solver.set_poll(None);
    assert!(
        solver
            .control
            .interrupt
            .as_ref()
            .is_some_and(|read| Arc::ptr_eq(read, &flag))
    );
}
