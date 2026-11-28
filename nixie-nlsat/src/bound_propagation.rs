// NLSAT status (0.3.0): pub(crate), DEFERRED – retained-unwired (candidate for a
// future flag). Interval bound propagation is a sound over-approximation ONLY as
// an infeasibility detector: an empty interval is a genuine conflict, but it must
// never be used to claim feasibility or fix a value, and its conflicts still need
// sound blame literals. Needs that careful scoping before wiring.
//! Bound propagation for polynomial constraints.
//!
//! This module implements interval-based bound propagation for polynomial
//! constraints, enabling early conflict detection and search space reduction.
//!
//! Key features:
//! - **Interval Arithmetic**: Track upper and lower bounds for variables
//! - **Constraint Propagation**: Propagate bounds through polynomial constraints
//! - **Conflict Detection**: Detect empty intervals (conflicts) early
//! - **Monotonicity Analysis**: Use polynomial monotonicity for tighter bounds
//!
//! Reference: Z3's bound propagation in theory solvers

// ========  ========
// Interval arithmetic helpers (module-private)
// ========  ========

#[cfg(test)]
mod tests {

    // ========  ========
    // Tests for propagate_polynomial
    // ========  ========
}
