//! Linear Integer Arithmetic (LIA) Solver
//!
//! Extends the Simplex-based LRA solver with integer-specific reasoning:
//! - Branch-and-bound for integer feasibility
//! - Gomory cuts, MIR cuts, and CG cuts
//! - GCD-based infeasibility detection
//! - Integer bound propagation

mod branching;
mod constraints;
mod constructors;
mod cuts;
mod helpers;
mod heuristics;
mod hnf;
mod pb;
mod presolve;
mod scope;
mod types;
mod utils;

// Re-export public types
pub use hnf::{EqSolution, HermiteNormalForm, solve_integer_eq_system};
pub use pb::PseudoBooleanSolver;
pub use types::LiaSolver;

// Default impl
impl Default for LiaSolver {
    fn default() -> Self {
        Self::new()
    }
}
#[cfg(test)]
mod tests;
