//! `tests`: tests for `lib`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

/// Holds on both branches: a deadline built from `now()` is always in the
/// future, so `now() >= deadline` is false right after construction. On
/// the frozen clock it stays false forever – which is exactly why
/// `:timeout` is documented as a no-op there.
#[test]
fn a_fresh_deadline_has_not_expired() {
    let start = Instant::now();
    let deadline = start
        .checked_add(Duration::from_secs(3600))
        .expect("an hour past now is representable");
    assert!(deadline > start);
    assert!(Instant::now() < deadline);
}

#[test]
fn system_time_is_at_or_after_the_epoch() {
    let since_epoch = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("the wall clock is at or after the Unix epoch");
    // Frozen builds read exactly zero here; real ones read decades.
    assert_eq!(since_epoch == Duration::ZERO, IS_FROZEN);
}

/// The real-clock branch. Gated on exactly the cfg that selects it, so
/// `--no-default-features` and wasm builds do not run these.
#[cfg(all(
    feature = "std",
    not(all(target_arch = "wasm32", target_os = "unknown"))
))]
mod real_clock {
    use super::*;

    /// Requirement: off `wasm32-unknown-unknown`, Nixie keeps the real
    /// clock. The workspace's test runs are native, so this is the branch
    /// under test; the frozen branch is covered by the wasm build gate.
    #[test]
    fn native_builds_use_the_real_clock() {
        const {
            assert!(
                !IS_FROZEN,
                "a native `nixie-time` build must not select the frozen stub clock"
            )
        };
    }

    #[test]
    fn now_is_monotonic_and_elapsed_is_measurable() {
        let start = Instant::now();
        // Busy-wait rather than sleep: `Duration::ZERO` also satisfies a
        // `>=` test, so spin until the clock actually moves.
        let mut spins: u64 = 0;
        while start.elapsed() == Duration::ZERO {
            spins = spins.wrapping_add(1);
            assert!(spins < 1_000_000_000, "the clock never advanced");
        }
        let later = Instant::now();
        assert!(later > start);
        assert!(later.duration_since(start) > Duration::ZERO);
        assert!(later.checked_duration_since(start).is_some());
        assert!(start.checked_duration_since(later).is_none());
    }
}

/// The frozen branch. Not reachable from a native `cargo test`; kept so
/// the semantics are pinned wherever it *is* compiled.
#[cfg(any(
    not(feature = "std"),
    all(target_arch = "wasm32", target_os = "unknown")
))]
mod frozen_clock {
    use super::*;

    #[test]
    fn the_clock_never_advances() {
        let start = Instant::now();
        const {
            assert!(IS_FROZEN);
        };
        assert_eq!(start.elapsed(), Duration::ZERO);
        assert_eq!(Instant::now(), start);
        assert_eq!(Instant::now().duration_since(start), Duration::ZERO);
    }
}
