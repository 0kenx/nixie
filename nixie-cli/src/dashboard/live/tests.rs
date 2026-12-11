//! `tests`: tests for `dashboard::live`, kept in a file of their own so the
//! production module holds no test code (issue #64). They are the module's
//! own (`use super::*`): what they pin is the poll's body, which is private.

use super::*;

/// What a search shows the poll: its counters at decision level `level`.
fn progress(stats: &SolverStats, level: u32) -> SearchProgress<'_> {
    SearchProgress {
        stats,
        decision_level: level,
    }
}

fn conflicts(n: u64) -> SolverStats {
    SolverStats {
        conflicts: n,
        ..Default::default()
    }
}

#[test]
fn pause_and_resume_are_flags_the_page_hears_of_at_once() {
    let state = DashboardState::new();
    assert!(!state.is_paused());
    state.pause();
    assert!(state.is_paused());
    assert!(
        state.snapshot(None).paused,
        "the page is told without waiting for a poll"
    );
    state.resume();
    assert!(!state.is_paused());
    assert!(!state.snapshot(None).paused);
}

/// A pause is the poll not returning, until resumed.
#[test]
fn the_poll_waits_out_a_pause() {
    let state = DashboardState::new();
    state.begin(&SolverStats::default());
    let seen = conflicts(7);
    assert!(
        !state.tick(&progress(&seen, 0)),
        "unpaused, the poll lets the search go on"
    );
    assert_eq!(state.snapshot(None).conflicts, 7);

    state.pause();
    let (done_tx, done_rx) = std::sync::mpsc::channel::<()>();
    let waiter = {
        let state = Arc::clone(&state);
        std::thread::spawn(move || {
            let seen = conflicts(9);
            let _ = state.tick(&progress(&seen, 0));
            let _ = done_tx.send(());
        })
    };
    assert!(
        done_rx.recv_timeout(Duration::from_millis(80)).is_err(),
        "the poll is still waiting: the search behind it stands still"
    );
    assert_eq!(
        state.snapshot(None).conflicts,
        7,
        "nothing new reached the page while the search waited"
    );
    state.resume();
    done_rx
        .recv_timeout(Duration::from_secs(5))
        .expect("resumed, the poll returns");
    waiter
        .join()
        .expect("the paused poll's thread must not panic");
    assert_eq!(
        state.snapshot(None).conflicts,
        9,
        "the poll right after a resume publishes, throttle or no throttle"
    );
}

/// A cancel is the poll refusing: the search ends with `unknown`.
#[test]
fn the_poll_refuses_on_a_cancel() {
    let state = DashboardState::new();
    state.begin(&SolverStats::default());
    let seen = conflicts(1);
    state.cancel();
    assert!(
        state.tick(&progress(&seen, 0)),
        "a cancelled search is told to stop"
    );
}

/// A cancel during a pause ends both.
#[test]
fn a_cancel_ends_a_pause() {
    let state = DashboardState::new();
    state.begin(&SolverStats::default());
    state.pause();
    let (refused_tx, refused_rx) = std::sync::mpsc::channel::<bool>();
    let waiter = {
        let state = Arc::clone(&state);
        std::thread::spawn(move || {
            let seen = conflicts(0);
            let _ = refused_tx.send(state.tick(&progress(&seen, 0)));
        })
    };
    assert!(refused_rx.recv_timeout(Duration::from_millis(50)).is_err());
    state.cancel();
    assert_eq!(
        refused_rx.recv_timeout(Duration::from_secs(5)),
        Ok(true),
        "a paused search that is cancelled is told to stop, not left waiting"
    );
    waiter
        .join()
        .expect("the paused poll's thread must not panic");
}

/// A cancel is final for the solve it cut short and ends a one-shot run; the
/// next solve – in a session that has one – starts uncancelled.
#[test]
fn a_cancelled_solve_ends_the_run_and_the_next_solve_starts_clean() {
    let state = DashboardState::new();
    assert!(!state.run_cancelled());
    state.begin(&SolverStats::default());
    state.pause();
    state.cancel();
    assert!(
        state.finish(&SolverStats::default()),
        "finish reports the cancel"
    );
    assert!(
        state.run_cancelled(),
        "no later script of a one-shot run is started"
    );
    assert!(!state.is_paused(), "a cancelled solve is not left paused");
    assert_eq!(state.snapshot(None).phase, "cancelled");

    state.begin(&SolverStats::default());
    assert!(
        !state.is_cancelled(),
        "the next solve does not inherit the cancel"
    );
    assert!(!state.finish(&SolverStats::default()));
    assert_eq!(state.snapshot(None).phase, "done");
    assert!(
        state.run_cancelled(),
        "what the run already lost stays lost"
    );
}

/// A `--timeout` watchdog raises the same flag as a cancel on the DIMACS
/// paths; it is a timeout, and the run goes on.
#[test]
fn a_timeout_is_not_a_cancel() {
    let state = DashboardState::new();
    state.begin(&SolverStats::default());
    state.cancel();
    state.timed_out.store(true, Ordering::Relaxed);
    assert!(!state.finish(&SolverStats::default()));
    assert!(!state.run_cancelled());
    assert_eq!(state.snapshot(None).phase, "done");
}

/// The page counts a solve from where it began: a session that already spent
/// conflicts shows the new solve's own, and its clock stops with it.
#[test]
fn the_page_counts_a_solve_from_its_baseline_and_stops_its_clock_at_its_end() {
    let state = DashboardState::new();
    let baseline = SolverStats {
        conflicts: 10,
        learned_clauses: 2,
        total_lbd: 7,
        ..Default::default()
    };
    state.begin(&baseline);
    let live = SolverStats {
        conflicts: 15,
        decisions: 4,
        learned_clauses: 4,
        total_lbd: 13,
        ..Default::default()
    };
    assert_eq!(
        state.snapshot(None).phase,
        "loading",
        "until the search polls"
    );
    assert!(
        !state.tick(&progress(&live, 3)),
        "the search's poll lets it go on"
    );
    let shown = state.snapshot(None);
    assert_eq!(shown.conflicts, 5);
    assert_eq!(shown.decisions, 4);
    assert_eq!(shown.learned_clauses, 2);
    assert_eq!(shown.avg_lbd, 3.0, "13 - 7 LBD over 4 - 2 clauses");
    assert_eq!(shown.decision_level, 3);
    assert_eq!(
        shown.phase, "solving",
        "the search's first poll is where loading ends"
    );

    state.finish(&live);
    assert_eq!(
        state.snapshot(None).conflicts,
        5,
        "the end publishes the search's last counters"
    );
    std::thread::sleep(Duration::from_millis(15));
    let frozen = state.elapsed_ms();
    std::thread::sleep(Duration::from_millis(15));
    assert_eq!(state.elapsed_ms(), frozen, "the clock stops with the solve");
}

/// A watchdog that outlives its solve is disarmed: it must not raise the
/// cancel flag of the next one.
#[test]
fn a_finished_solve_disarms_its_watchdog() {
    let state = DashboardState::new();
    let mut sat = nixie_sat::Solver::new();
    state.arm_sat(&mut sat, Some(Instant::now() + Duration::from_millis(60)));
    let flag = state.cancel_flag();
    // The solve ends long before the deadline...
    state.begin(&SolverStats::default());
    state.finish(&SolverStats::default());
    std::thread::sleep(Duration::from_millis(150));
    assert!(
        !flag.load(Ordering::Relaxed),
        "a watchdog outlived its solve and raised its flag"
    );
    assert!(!state.run_cancelled());
}

/// The same watchdog, with its solve still under way, does fire – and is
/// read as the timeout it is.
#[test]
fn a_live_watchdog_fires_and_is_read_as_a_timeout() {
    let state = DashboardState::new();
    let mut sat = nixie_sat::Solver::new();
    state.arm_sat(&mut sat, Some(Instant::now() + Duration::from_millis(40)));
    let flag = state.cancel_flag();
    state.begin(&SolverStats::default());
    let give_up = Instant::now() + Duration::from_secs(5);
    while !flag.load(Ordering::Relaxed) {
        assert!(Instant::now() < give_up, "the watchdog never fired");
        std::thread::sleep(Duration::from_millis(5));
    }
    assert!(
        state.is_cancelled(),
        "the SAT engine's interrupt is the dashboard's flag"
    );
    assert!(
        !state.finish(&SolverStats::default()),
        "a timeout is not a cancel"
    );
    assert_eq!(state.snapshot(None).phase, "done");
}
