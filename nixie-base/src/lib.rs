//! Nixie's base: the pieces every library crate needs and none of the term
//! language – the environment snapshot, the `no_std` shims, the profiling
//! counters and the error type (ADR 0026). `nixie-core` re-exports all of it,
//! so a crate that reaches the term language sees no difference; a crate that
//! needs only these – the SAT core, the proof crate – depends on this crate
//! and no longer compiles the SMT-LIB front end for the sake of a `Result`.

#![deny(clippy::print_stdout, clippy::print_stderr)]
#![cfg_attr(not(feature = "std"), no_std)]
#![deny(unsafe_code)]
#![warn(missing_docs)]
// Without `std`, every item whose only users are `std`-gated (the environment
// probes) is unused by construction; the configuration is still compiled
// warning-clean otherwise.
#![cfg_attr(
    not(feature = "std"),
    allow(dead_code, unused_variables, unused_assignments, unused_mut)
)]

#[cfg(not(feature = "std"))]
extern crate alloc;

// Native builds must never silently end up on nixie-time's frozen stub clock
// (the `nixie-time/std` feature in this crate's manifest is what selects the
// real one; see nixie-time/src/lib.rs). The frozen clock is *by design* in
// the two configurations the cfg excludes: `no_std` (`--no-default-features`)
// and `wasm32-unknown-unknown`, which has no clock.
#[cfg(all(
    feature = "std",
    not(all(target_arch = "wasm32", target_os = "unknown"))
))]
const _: () = assert!(!nixie_time::IS_FROZEN, "nixie-time/std must be forwarded");

pub mod knobs;
pub mod prelude;
pub mod stack;

/// The process environment, read once per process and served from a snapshot.
///
/// This module is the library crates' one environment-parsing entry point
/// (issue #55). The `NIXIE_*` knobs are rows of the crates' knob tables
/// ([`crate::knobs`]), read by each table's `from_env` through
/// [`env::get_str`], which answers from a
/// [`env::snapshot`] captured the first time anything asks – a single pass over
/// the process environment, after which no call site performs a `getenv`:
/// a probe consulted per propagation costs a hash lookup, not a walk (the
/// uncached form measured ~108 M `getenv` calls, two thirds of a run's
/// cycles, on `s38584.cnf`). A variable set after the first read is not
/// seen: set knobs before the first solve, as every test that sets one
/// already does.
///
/// Without an operating system the snapshot is empty and every lookup
/// answers [`env::VarError::NotPresent`] / `None`, so a `no_std` build compiles
/// the same call sites and every knob table is its typed default – exactly
/// as on `wasm32-unknown-unknown`, where there is no environment either:
/// that target has `std`, but `std::env` panics there ("not supported on
/// this platform"), so the snapshot is gated on having an environment –
/// `std` on a target that is not `wasm32-unknown-unknown` – not on `std`.
/// The typed `Config` structs are the public interface and carry the tables;
/// the knobs are diagnostics and experiment switches, listed in
/// `agent/memory/guides/environment.md`.
pub mod env {
    /// The string a lookup returns where there is no environment, whichever
    /// way `alloc` is reached: through `std` (on `wasm32-unknown-unknown`),
    /// or directly in a `no_std` build.
    #[cfg(all(feature = "std", all(target_arch = "wasm32", target_os = "unknown")))]
    type LookupString = std::string::String;
    /// The string a lookup returns in a `no_std` build.
    #[cfg(not(feature = "std"))]
    type LookupString = alloc::string::String;

    /// Why a [`get`] lookup failed.
    #[cfg(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    ))]
    pub use std::env::VarError;

    /// Why a [`get`] lookup failed. Without an operating system every lookup
    /// is [`VarError::NotPresent`].
    #[cfg(not(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    )))]
    #[derive(Debug, Clone, PartialEq, Eq)]
    pub enum VarError {
        /// The variable is not set (always, without an operating system).
        NotPresent,
        /// Kept for signature parity with `std::env::VarError`; never produced.
        NotUnicode,
    }

    #[cfg(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    ))]
    use std::ffi::OsStr;
    /// The platform string [`get_os`] returns.
    #[cfg(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    ))]
    pub use std::ffi::OsString;

    /// The platform string [`get_os`] returns: a type with no values, since
    /// there is no environment to read one from.
    #[cfg(not(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    )))]
    pub type OsString = core::convert::Infallible;

    /// The environment as it stood at the first lookup of the process.
    ///
    /// The one place the library crates touch the operating system's
    /// environment: a single `vars_os` pass, kept as a map so that a lookup
    /// is a hash probe. Captured lazily, so a test that sets a knob as its
    /// first statement is honoured.
    #[cfg(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    ))]
    pub struct Snapshot {
        vars: std::collections::HashMap<OsString, OsString>,
    }

    #[cfg(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    ))]
    impl Snapshot {
        fn capture() -> Self {
            Self {
                vars: std::env::vars_os().collect(),
            }
        }
    }

    #[cfg(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    ))]
    static SNAPSHOT: std::sync::OnceLock<Snapshot> = std::sync::OnceLock::new();

    /// The process's environment snapshot, capturing it on first use.
    #[cfg(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    ))]
    pub fn snapshot() -> &'static Snapshot {
        SNAPSHOT.get_or_init(Snapshot::capture)
    }

    /// The process's environment snapshot: there is no environment to
    /// snapshot without an operating system, and nothing to return.
    #[cfg(not(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    )))]
    pub fn snapshot() {}

    /// The environment variable `key`, as it stood at the first lookup of the
    /// process ([`snapshot`]). `Err(VarError::NotPresent)` when unset,
    /// `Err(VarError::NotUnicode(_))` when set but not Unicode.
    #[cfg(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    ))]
    #[inline]
    pub fn get<K: AsRef<OsStr>>(key: K) -> Result<std::string::String, VarError> {
        match snapshot().vars.get(key.as_ref()) {
            Some(value) => value.clone().into_string().map_err(VarError::NotUnicode),
            None => Err(VarError::NotPresent),
        }
    }

    /// The environment variable `key`: never set, without an operating system.
    #[cfg(not(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    )))]
    #[inline]
    pub fn get<K: AsRef<str>>(_key: K) -> Result<LookupString, VarError> {
        Err(VarError::NotPresent)
    }

    /// The environment variable `key` as a platform string, as it stood at the
    /// first lookup of the process ([`snapshot`]).
    #[cfg(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    ))]
    #[inline]
    pub fn get_os<K: AsRef<OsStr>>(key: K) -> Option<OsString> {
        snapshot().vars.get(key.as_ref()).cloned()
    }

    /// The environment variable `key` as a platform string: there is none
    /// without an operating system.
    #[cfg(not(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    )))]
    #[inline]
    pub fn get_os<K: AsRef<str>>(_key: K) -> Option<OsString> {
        None
    }

    /// The environment variable `key` as UTF-8, borrowed from the snapshot:
    /// `None` when unset or not Unicode. The knob tables' read
    /// ([`crate::knobs`]): no allocation, so a table of a hundred rows
    /// costs a hundred hash probes once.
    #[cfg(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    ))]
    #[inline]
    pub fn get_str<K: AsRef<OsStr>>(key: K) -> Option<&'static str> {
        snapshot()
            .vars
            .get(key.as_ref())
            .and_then(|value| value.to_str())
    }

    /// The environment variable `key`: none, without an operating system.
    #[cfg(not(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    )))]
    #[inline]
    pub fn get_str<K: AsRef<str>>(_key: K) -> Option<&'static str> {
        None
    }

    /// Whether `key` is set in the snapshot (a bare on/off knob).
    #[cfg(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    ))]
    #[inline]
    pub fn is_set<K: AsRef<OsStr>>(key: K) -> bool {
        snapshot().vars.contains_key(key.as_ref())
    }

    /// Whether `key` is set: never, without an operating system.
    #[cfg(not(all(
        feature = "std",
        not(all(target_arch = "wasm32", target_os = "unknown"))
    )))]
    #[inline]
    pub fn is_set<K: AsRef<str>>(_key: K) -> bool {
        false
    }

    #[cfg(all(test, feature = "std"))]
    mod tests {
        use super::*;

        #[test]
        fn an_unset_variable_is_not_present_and_a_set_one_reads_back() {
            // `PATH` is set on every development machine; a `NIXIE_TEST_*`
            // name is not.
            assert!(get("PATH").is_ok(), "PATH is in the snapshot");
            assert_eq!(get("NIXIE_TEST_UNSET_PROBE"), Err(VarError::NotPresent));
            assert!(!is_set("NIXIE_TEST_UNSET_PROBE"));
        }

        #[test]
        fn the_snapshot_is_captured_once() {
            assert!(core::ptr::eq(snapshot(), snapshot()));
        }
    }
}

/// The pieces the workspace's `no_std` builds use in place of `std` ones.
///
/// Present only without the `std` feature: under `std` the originals are used
/// and a call site is written once either way (the crate preludes pick).
#[cfg(not(feature = "std"))]
pub mod no_std {
    /// [`std::sync::OnceLock`]'s shape: a cell a `static` can hold, which the
    /// first `get_or_init` initializes and every later one reads.
    ///
    /// `core` has no `Sync` once-cell, and this crate and the ones above it
    /// forbid `unsafe`, so the storage is `spin::once::Once` – `Sync` for
    /// `T: Send + Sync` through its own atomics, which this newtype inherits.
    /// As with `std`'s, the initializing closure may run more than once if two
    /// threads race; only one result is kept.
    pub struct OnceLock<T> {
        inner: spin::once::Once<T>,
    }

    impl<T> OnceLock<T> {
        /// A cell with no value yet.
        pub const fn new() -> Self {
            Self {
                inner: spin::once::Once::new(),
            }
        }

        /// The value, if initialized.
        pub fn get(&self) -> Option<&T> {
            self.inner.get()
        }

        /// The value, initializing it with `f` on the first call.
        pub fn get_or_init<F: FnOnce() -> T>(&self, f: F) -> &T {
            self.inner.call_once(f)
        }
    }

    impl<T: Default> Default for OnceLock<T> {
        fn default() -> Self {
            Self::new()
        }
    }

    impl<T: core::fmt::Debug> core::fmt::Debug for OnceLock<T> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.debug_struct("OnceLock")
                .field("value", &self.get())
                .finish()
        }
    }

    /// [`std::sync::Mutex`]'s shape over `spin::mutex::Mutex`: a lock an
    /// `Arc` can share across threads, `Sync` for `T: Send` through the
    /// spin lock's own atomics. `lock` keeps the original's `Result`, so a
    /// poison-aware call site (`if let Ok(g) = m.lock()`) is written once;
    /// the `Err` is a [`PoisonError`] that is never produced.
    pub struct Mutex<T: ?Sized> {
        inner: spin::mutex::Mutex<T>,
    }

    impl<T> Mutex<T> {
        /// A lock holding `value`.
        pub const fn new(value: T) -> Self {
            Self {
                inner: spin::mutex::Mutex::new(value),
            }
        }

        /// The value, consuming the lock.
        pub fn into_inner(self) -> T {
            self.inner.into_inner()
        }
    }

    impl<T: ?Sized> Mutex<T> {
        /// The lock's guard, which dereferences to the value.
        ///
        /// The `Err` arm exists for the poison-aware call sites; a spin lock
        /// cannot be poisoned, so it is never produced.
        pub fn lock(&self) -> Result<MutexGuard<'_, T>, PoisonError> {
            Ok(self.inner.lock())
        }
    }

    /// `std::sync::PoisonError`'s shape: the `Err` of [`Mutex::lock`], never
    /// produced (kept as a distinct, inhabited type so the call sites' `Err`
    /// arms stay refutable rather than dead).
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct PoisonError;

    impl<T: Default> Default for Mutex<T> {
        fn default() -> Self {
            Self::new(T::default())
        }
    }

    impl<T: ?Sized + core::fmt::Debug> core::fmt::Debug for Mutex<T> {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            f.debug_struct("Mutex")
                .field("value", &self.inner.lock())
                .finish()
        }
    }

    /// The guard [`Mutex::lock`] returns.
    pub type MutexGuard<'a, T> = spin::mutex::MutexGuard<'a, T>;

    /// The stand-in for a `thread_local!` `Cell<T>` in a build without threads:
    /// the one thread there is shares one cell, with the same `get`/`set`/
    /// `replace` and a `with` that hands out `&self`. One type per primitive,
    /// so that `new` is `const` and a `static` can hold one.
    macro_rules! local_cell {
        ($name:ident, $t:ty, $atomic:ty) => {
            /// A shared cell holding a primitive.
            pub struct $name($atomic);

            impl $name {
                /// A cell holding `value`.
                pub const fn new(value: $t) -> Self {
                    Self(<$atomic>::new(value))
                }

                /// The value.
                pub fn get(&self) -> $t {
                    self.0.load(core::sync::atomic::Ordering::Relaxed)
                }

                /// Sets the value.
                pub fn set(&self, value: $t) {
                    self.0.store(value, core::sync::atomic::Ordering::Relaxed);
                }

                /// Sets the value and returns the old one.
                pub fn replace(&self, value: $t) -> $t {
                    self.0.swap(value, core::sync::atomic::Ordering::Relaxed)
                }

                /// `thread_local!`'s `with`, for the call sites written against it.
                pub fn with<R>(&self, f: impl FnOnce(&Self) -> R) -> R {
                    f(self)
                }
            }
        };
    }
    local_cell!(LocalBool, bool, core::sync::atomic::AtomicBool);
    local_cell!(LocalU32, u32, core::sync::atomic::AtomicU32);
    local_cell!(LocalU64, u64, core::sync::atomic::AtomicU64);
    local_cell!(LocalUsize, usize, core::sync::atomic::AtomicUsize);
}

pub mod error;
#[cfg(feature = "profiling")]
pub mod profiling;
