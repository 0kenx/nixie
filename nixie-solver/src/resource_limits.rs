//! Resource limits and monitoring for the SMT solver.
//!
//! This module provides comprehensive resource limit support including:
//! - Wall-clock timeout
//! - Conflict budget for the SAT solver
//! - Decision budget
//! - Restart budget
//! - Memory limits
//! - Theory check budget
//!
//! # Example
//!
//! ```
//! use nixie_solver::resource_limits::{ResourceLimits, ResourceMonitor};
//! use core::time::Duration;
//!
//! let limits = ResourceLimits::new()
//!     .with_timeout(Duration::from_secs(30))
//!     .with_max_conflicts(10_000)
//!     .with_max_decisions(100_000);
//!
//! let monitor = ResourceMonitor::new(limits);
//! ```

/// Which resource limit was exhausted
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ResourceExhausted {
    /// Wall-clock timeout was reached
    Timeout,
    /// Maximum number of SAT conflicts was reached
    MaxConflicts,
    /// Maximum memory usage was reached
    MaxMemory,
    /// Maximum number of decisions was reached
    MaxDecisions,
    /// Maximum number of restarts was reached
    MaxRestarts,
    /// Maximum number of theory checks was reached
    MaxTheoryChecks,
    /// The thread's stack budget was spent (`nixie_core::stack`): a recursive
    /// walker was refused a level, and the check it served answers `unknown`
    StackBudget,
}

impl core::fmt::Display for ResourceExhausted {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ResourceExhausted::Timeout => write!(f, "timeout"),
            ResourceExhausted::MaxConflicts => write!(f, "max conflicts reached"),
            ResourceExhausted::MaxMemory => write!(f, "max memory reached"),
            ResourceExhausted::MaxDecisions => write!(f, "max decisions reached"),
            ResourceExhausted::MaxRestarts => write!(f, "max restarts reached"),
            ResourceExhausted::MaxTheoryChecks => write!(f, "max theory checks reached"),
            ResourceExhausted::StackBudget => write!(f, "stack budget exhausted"),
        }
    }
}

/// Configuration for resource limits on solver execution.
///
/// All limits are optional. When a limit is `None`, that resource is unlimited.
#[derive(Debug, Clone, Default)]
pub struct ResourceLimits {
    /// Wall-clock timeout duration
    pub timeout: Option<core::time::Duration>,
    /// Maximum number of SAT conflicts before giving up
    pub max_conflicts: Option<u64>,
    /// Maximum memory in megabytes
    pub max_memory_mb: Option<u64>,
    /// Maximum number of decisions before giving up
    pub max_decisions: Option<u64>,
    /// Maximum number of restarts before giving up
    pub max_restarts: Option<u64>,
    /// Maximum number of theory consistency checks
    pub max_theory_checks: Option<u64>,
}

impl ResourceLimits {
    /// Create a new `ResourceLimits` with no limits set.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Set a wall-clock timeout.
    #[must_use]
    pub fn with_timeout(mut self, timeout: core::time::Duration) -> Self {
        self.timeout = Some(timeout);
        self
    }

    /// Set the maximum number of SAT conflicts.
    #[must_use]
    pub fn with_max_conflicts(mut self, max: u64) -> Self {
        self.max_conflicts = Some(max);
        self
    }

    /// Set the maximum memory in megabytes.
    #[must_use]
    #[cfg(test)]
    pub(crate) fn with_max_memory_mb(mut self, max: u64) -> Self {
        self.max_memory_mb = Some(max);
        self
    }

    /// Set the maximum number of decisions.
    #[must_use]
    pub fn with_max_decisions(mut self, max: u64) -> Self {
        self.max_decisions = Some(max);
        self
    }

    /// Set the maximum number of restarts.
    #[must_use]
    #[cfg(test)]
    pub(crate) fn with_max_restarts(mut self, max: u64) -> Self {
        self.max_restarts = Some(max);
        self
    }

    /// Set the maximum number of theory checks.
    #[must_use]
    #[cfg(test)]
    pub(crate) fn with_max_theory_checks(mut self, max: u64) -> Self {
        self.max_theory_checks = Some(max);
        self
    }

    /// Check if any limits are set.
    #[must_use]
    #[cfg(test)]
    pub(crate) fn has_any_limit(&self) -> bool {
        self.timeout.is_some()
            || self.max_conflicts.is_some()
            || self.max_memory_mb.is_some()
            || self.max_decisions.is_some()
            || self.max_restarts.is_some()
            || self.max_theory_checks.is_some()
    }
}

/// Tracks resource usage and checks whether limits have been exceeded.
///
/// The monitor is created from a [`ResourceLimits`] configuration and then
/// updated as the solver progresses. Call [`check`](ResourceMonitor::check) to
/// see if any limit has been hit.
#[derive(Debug, Clone)]
pub struct ResourceMonitor {
    /// The configured limits
    limits: ResourceLimits,
    /// Number of conflicts observed so far
    pub conflicts: u64,
    /// Number of decisions observed so far
    pub decisions: u64,
    /// Number of restarts observed so far
    pub restarts: u64,
    /// Number of theory checks observed so far
    pub theory_checks: u64,
    /// Start time (only meaningful with std)
    #[cfg(feature = "std")]
    start_time: Option<nixie_time::Instant>,
}

impl ResourceMonitor {
    /// Create a new monitor with the given limits and reset all counters.
    #[must_use]
    pub fn new(limits: ResourceLimits) -> Self {
        Self {
            #[cfg(feature = "std")]
            start_time: if limits.timeout.is_some() {
                Some(nixie_time::Instant::now())
            } else {
                None
            },
            limits,
            conflicts: 0,
            decisions: 0,
            restarts: 0,
            theory_checks: 0,
        }
    }

    /// Reset counters and restart the timer.
    #[cfg(test)]
    pub fn reset(&mut self) {
        self.conflicts = 0;
        self.decisions = 0;
        self.restarts = 0;
        self.theory_checks = 0;
        #[cfg(feature = "std")]
        {
            self.start_time = if self.limits.timeout.is_some() {
                Some(nixie_time::Instant::now())
            } else {
                None
            };
        }
    }

    /// Record one conflict.
    #[cfg(test)]
    pub fn record_conflict(&mut self) {
        self.conflicts += 1;
    }

    /// Record one decision.
    #[cfg(test)]
    pub(crate) fn record_decision(&mut self) {
        self.decisions += 1;
    }

    /// Record one restart.
    #[cfg(test)]
    pub(crate) fn record_restart(&mut self) {
        self.restarts += 1;
    }

    /// Record one theory check.
    #[cfg(test)]
    pub(crate) fn record_theory_check(&mut self) {
        self.theory_checks += 1;
    }

    /// Check whether any resource limit has been exceeded.
    ///
    /// Returns `Some(reason)` if a limit was hit, or `None` if all limits are
    /// still satisfied.
    #[must_use]
    pub fn check(&self) -> Option<ResourceExhausted> {
        // Check timeout (std only)
        #[cfg(feature = "std")]
        if let (Some(timeout), Some(start)) = (self.limits.timeout, self.start_time) {
            if start.elapsed() >= timeout {
                return Some(ResourceExhausted::Timeout);
            }
        }

        // Check conflicts
        if let Some(max) = self.limits.max_conflicts {
            if self.conflicts >= max {
                return Some(ResourceExhausted::MaxConflicts);
            }
        }

        // Check decisions
        if let Some(max) = self.limits.max_decisions {
            if self.decisions >= max {
                return Some(ResourceExhausted::MaxDecisions);
            }
        }

        // Check restarts
        if let Some(max) = self.limits.max_restarts {
            if self.restarts >= max {
                return Some(ResourceExhausted::MaxRestarts);
            }
        }

        // Check theory checks
        if let Some(max) = self.limits.max_theory_checks {
            if self.theory_checks >= max {
                return Some(ResourceExhausted::MaxTheoryChecks);
            }
        }

        // Check memory (std only, best-effort)
        #[cfg(feature = "std")]
        if let Some(max_mb) = self.limits.max_memory_mb {
            // Use a simple heuristic: check process memory via /proc on Linux
            // or fallback to allocated heap estimation
            if let Some(current_mb) = Self::estimate_memory_mb() {
                if current_mb >= max_mb {
                    return Some(ResourceExhausted::MaxMemory);
                }
            }
        }

        None
    }

    /// Check limits and return a `Result`.
    ///
    /// Convenience wrapper: returns `Ok(())` when no limit is hit, or
    /// `Err(ResourceExhausted)` when one is.
    #[cfg(test)]
    pub fn check_result(&self) -> core::result::Result<(), ResourceExhausted> {
        match self.check() {
            Some(reason) => Err(reason),
            None => Ok(()),
        }
    }

    /// Get elapsed time (std only).
    #[cfg(feature = "std")]
    #[must_use]
    #[cfg(test)]
    pub fn elapsed(&self) -> Option<core::time::Duration> {
        self.start_time.map(|s| s.elapsed())
    }

    /// Estimate current process memory usage in megabytes (best-effort).
    #[cfg(feature = "std")]
    fn estimate_memory_mb() -> Option<u64> {
        // Try reading /proc/self/statm on Linux
        #[cfg(target_os = "linux")]
        {
            if let Ok(contents) = std::fs::read_to_string("/proc/self/statm") {
                // statm fields: size resident shared text lib data dt (in pages)
                let mut parts = contents.split_whitespace();
                if let Some(resident_str) = parts.nth(1) {
                    if let Ok(pages) = resident_str.parse::<u64>() {
                        let page_size = 4096u64; // typical page size
                        return Some(pages * page_size / (1024 * 1024));
                    }
                }
            }
            None
        }

        #[cfg(target_os = "macos")]
        {
            // On macOS, use mach task_info to get resident memory
            // Fallback: rough estimate based on allocator stats is not portable,
            // so return None to skip the memory limit check.
            None
        }

        #[cfg(not(any(target_os = "linux", target_os = "macos")))]
        {
            None
        }
    }
}

#[cfg(test)]
mod tests;
