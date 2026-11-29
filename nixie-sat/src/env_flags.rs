//! Process-start-cached switches that gate behaviour (not diagnostics).
//!
//! History. The `NIXIE_*_TRACE` probes used to be `eprintln!`s gated on a
//! raw `std::env::var` at per-propagation / per-decision / per-bump call
//! sites, and the *unarmed* common case paid a full `getenv` walk every
//! time: measured 2026-09-15 on `s38584.cnf` (16 s solve), the round-13
//! probe set issued **~108 M `getenv` calls** – ~2/3 of the whole run's
//! cycles (perf: `getenv` 50%, `strncmp` 14%), a ~3× geomean solving-cost
//! regression on the SATCOMP 2025 30-instance sample. Two changes since:
//!
//! * the diagnostics are `tracing` events now (issue #56) – the subscriber's
//!   level is the switch, and no `NIXIE_*_TRACE` variable is read at all;
//! * every remaining read goes through `nixie_base::env`'s process-start
//!   snapshot (issue #55), so even an uncached lookup is a hash probe.
//!
//! What is left here are switches that *change what the solver does*
//! (an A/B arm, a schedule), cached once per process. No test toggles them
//! mid-process (verified: no test references them), so caching cannot change
//! observable behaviour beyond the cost. `agent/memory/guides/environment.md` lists them.

#![cfg(feature = "std")]
#![cfg_attr(not(test), allow(unused))]

use crate::prelude::OnceLock;

macro_rules! env_flag_fn {
    ($(#[$meta:meta])* $name:ident, $env:expr) => {
        $(#[$meta])*
        pub(crate) fn $name() -> bool {
            static FLAG: OnceLock<bool> = OnceLock::new();
            *FLAG.get_or_init(|| crate::env::get($env).is_ok())
        }
    };
}

env_flag_fn!(
    /// `NIXIE_PICK_TRACE` – decision-variable picks (decide/vmtf/search).
    pick_trace,
    "NIXIE_PICK_TRACE"
);
env_flag_fn!(
    /// `NIXIE_AWALK_TRACE` – conflict-analysis walks (per conflict and
    /// per minimization candidate).
    awalk_trace,
    "NIXIE_AWALK_TRACE"
);
// Gated to the same configuration as its only caller (the decision-point
// diagnostic in `solver/search_ext.rs`, `#[cfg(all(feature = "std",
// debug_assertions))]`): in a release build the call site compiles away and
// the probe would otherwise be dead code – which fails the `-D warnings`
// clippy bar on a clean tree.
#[cfg(all(feature = "std", debug_assertions))]
env_flag_fn!(
    /// `NIXIE_CHECK_FIXPOINT` – assignment-fixpoint re-check. The only
    /// caller is `debug_assertions`-gated; keep the release build of the
    /// probe link-dead without tripping `-D warnings` (it must stay
    /// reachable for release debugging, and the cfg is exactly the
    /// use/no-use split, so the expectation is always fulfilled where it
    /// exists).
    #[cfg_attr(not(all(feature = "std", debug_assertions)), expect(dead_code))]
    check_fixpoint,
    "NIXIE_CHECK_FIXPOINT"
);

/// `NIXIE_DB_DIGEST=<step>` – periodic clause-DB digest (numeric value).
pub(crate) fn db_digest_step() -> Option<u64> {
    static FLAG: OnceLock<Option<u64>> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_DB_DIGEST")
            .ok()
            .and_then(|v| v.parse::<u64>().ok())
    })
}

/// `NIXIE_CWRITE=<var>` – clause-write watch trace for one variable.
pub(crate) fn cwrite_target() -> Option<u32> {
    static FLAG: OnceLock<Option<u32>> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_CWRITE")
            .ok()
            .and_then(|v| v.parse::<u32>().ok())
    })
}
