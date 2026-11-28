//! # Nixie - Next-Generation SMT Solver in Pure Rust
//!
//! **Nixie** is a high-performance SMT (Satisfiability Modulo Theories) solver written entirely in Pure Rust,
//! designed to achieve feature parity with Z3 while leveraging Rust's safety, performance, and concurrency features.
//!
//! ## Key Features
//!
//! - **Pure Rust Implementation**: No C/C++ dependencies, no FFI, complete memory safety
//! - **Z3-Compatible**: Extensive theory support and familiar API patterns
//! - **High Performance**: Optimized SAT core with advanced heuristics (VSIDS, LRB, CHB)
//! - **Modular Design**: Use only what you need via feature flags
//! - **SMT-LIB2 Support**: Full parser and printer for standard format
//! - **no_std Support**: The solver core builds without `std` (see below)
//!
//! ## Module Overview
//!
//! ### Core Infrastructure (always available)
//!
//! | Module | Description |
//! |--------|-------------|
//! | [`core`] | Term management, sorts, and SMT-LIB2 parsing |
//! | [`math`] | Mathematical utilities (polynomials, rationals, CAD) |
//! | `sat` | CDCL SAT solver with advanced heuristics |
//! | `theories` | Theory solvers (EUF, LRA, LIA, Arrays, BV, etc.) |
//! | `solver` | Main SMT solver with DPLL(T) |
//!
//! ### Advanced Features (require `std`)
//!
//! | Module | Feature Flag | Description |
//! |--------|--------------|-------------|
//! | `nlsat` | `nlsat` | Nonlinear real arithmetic solver |
//! | `opt` | `optimization` | MaxSAT over CNF/WCNF (`nixie --maxsat`) |
//! | `spacer` | `spacer` | CHC solver for program verification |
//! | `proof` | `proof` | Proof generation and checking |
//!
//! ## Quick Start
//!
//! ### Installation
//!
//! Add Nixie to your `Cargo.toml`:
//!
//! ```toml
//! [dependencies]
//! nixie = "0.3.2"  # Default: std + core solver
//! ```
//!
//! Without `std` (a hosted `no_std` target, a zkVM, a kernel):
//!
//! ```toml
//! [dependencies]
//! nixie = { version = "0.3.2", default-features = false }
//! ```
//!
//! # The `no_std` configuration
//!
//! `default-features = false` turns the `std` feature off in every library
//! crate: they build as `no_std` + `alloc`, and the solver core – `Solver`,
//! `TermManager`, the theories – is the same code as under `std` (`just
//! verify` compiles it with warnings denied and runs `nixie-nostd-smoke`
//! through it). What the configuration does not have, because it needs an
//! operating system:
//!
//! * the environment: every `NIXIE_*` knob reads as unset, so each gated
//!   path takes its "off" branch (on `wasm32-unknown-unknown` the same holds,
//!   there being no environment there either);
//! * a clock: `nixie-time` is frozen without its `std` feature, so
//!   `(set-option :timeout N)` never fires – bound a search with
//!   `:max-conflicts` instead (see `nixie-time`'s docs);
//! * files and threads: the DRAT/LRAT file tracers (`Context::enable_*`
//!   to a path), `Context::execute_script`, the `TimeoutTactic` and
//!   `ParallelTactic` combinators, the `z3_compat` module, and
//!   the nonlinear search's large-stack worker thread (it runs on the
//!   caller's stack instead).
//!
//! SMT-LIB text still parses and prints without `std` through
//! `nixie_core::smtlib`; drive `Context` through its typed methods
//! (`assert`, `check_sat`, ...) rather than `execute_script`.
//!
//! With additional features:
//!
//! ```toml
//! [dependencies]
//! nixie = { version = "0.3.2", features = ["nlsat", "optimization"] }
//! ```
//!
//! Or use all features:
//!
//! ```toml
//! [dependencies]
//! nixie = { version = "0.3.2", features = ["full"] }
//! ```
//!
//! ### Basic SMT Solving
//!
//! ```rust
//! use nixie::{Solver, TermManager, SolverResult};
//! use num_bigint::BigInt;
//!
//! let mut solver = Solver::new();
//! let mut tm = TermManager::new();
//!
//! // Create variables
//! let x = tm.mk_var("x", tm.sorts.int_sort);
//! let y = tm.mk_var("y", tm.sorts.int_sort);
//!
//! // x + y = 10
//! let sum = tm.mk_add([x, y]);
//! let ten = tm.mk_int(BigInt::from(10));
//! let eq1 = tm.mk_eq(sum, ten);
//!
//! // x > 5
//! let five = tm.mk_int(BigInt::from(5));
//! let gt = tm.mk_gt(x, five);
//!
//! // Assert constraints
//! solver.assert(eq1, &mut tm);
//! solver.assert(gt, &mut tm);
//!
//! // Check satisfiability
//! match solver.check(&mut tm) {
//!     SolverResult::Sat => {
//!         println!("SAT");
//!         if let Some(model) = solver.model() {
//!             println!("Model: {:?}", model);
//!         }
//!     }
//!     SolverResult::Unsat => println!("UNSAT"),
//!     SolverResult::Unknown => println!("Unknown"),
//! }
//! ```
//!
//! ### SMT-LIB2 Format
//!
//! ```rust
//! # fn main() -> Result<(), Box<dyn std::error::Error>> {
//! use nixie::solver::Context;
//!
//! let mut ctx = Context::new();
//!
//! // Parse and execute an SMT-LIB2 script
//! let script = r#"
//!     (declare-const x Int)
//!     (declare-const y Int)
//!     (assert (= (+ x y) 10))
//!     (assert (> x 5))
//!     (check-sat)
//! "#;
//!
//! let output = ctx.execute_script(script)?;
//! assert_eq!(output.last().map(String::as_str), Some("sat"));
//! # Ok(())
//! # }
//! ```
//!
//! ## Feature Flags
//!
//! | Feature | Description | Default |
//! |---------|-------------|---------|
//! | `std` | Standard library support | Yes |
//! | `nlsat` | Nonlinear real arithmetic (implies std) | |
//! | `optimization` | MaxSAT (`nixie-opt`; implies std) – OMT is always there, in `nixie_solver::optimization` | |
//! | `spacer` | CHC solver (implies std) | |
//! | `proof` | Proof generation (implies std) | |
//! | `standard` | All common features except SPACER | |
//! | `full` | All features | |
//!
//! ## Theory Support
//!
//! - **EUF**: Equality and uninterpreted functions
//! - **LRA**: Linear real arithmetic (simplex)
//! - **LIA**: Linear integer arithmetic (branch-and-bound, cuts)
//! - **NRA**: Nonlinear real arithmetic (NLSAT, CAD)
//! - **Arrays**: Theory of arrays with extensionality
//! - **BitVectors**: Bit-precise reasoning
//! - **Strings**: String operations with regex
//! - **Datatypes**: Algebraic data types
//! - **Floating-Point**: IEEE 754 semantics

#![cfg_attr(not(feature = "std"), no_std)]
#![warn(missing_docs)]
#![cfg_attr(docsrs, feature(doc_cfg))]

#[cfg(not(feature = "std"))]
extern crate alloc;

// Re-export core modules (always available)
pub use nixie_core as core;
pub use nixie_math as math;

// Re-export solver components (always available now)
pub use nixie_sat as sat;
pub use nixie_solver as solver;
pub use nixie_solver::{Solver, SolverResult};
pub use nixie_theories as theories;

// Re-export core types for convenience
pub use nixie_core::{Sort, SortId, Term, TermId, TermManager};

#[cfg(feature = "std")]
#[cfg_attr(docsrs, doc(cfg(feature = "std")))]
pub mod easy;

pub use nixie_solver::resource_limits;

// Re-export advanced features (require std)
#[cfg(feature = "nlsat")]
#[cfg_attr(docsrs, doc(cfg(feature = "nlsat")))]
pub use nixie_nlsat as nlsat;

#[cfg(feature = "optimization")]
#[cfg_attr(docsrs, doc(cfg(feature = "optimization")))]
pub use nixie_opt as opt;

#[cfg(feature = "spacer")]
#[cfg_attr(docsrs, doc(cfg(feature = "spacer")))]
pub use nixie_spacer as spacer;

/// Proof logging and checking (DRAT, LRAT, …). Part of `std`: the solver
/// compiles it whenever it has an operating system to write a proof to.
#[cfg(feature = "std")]
#[cfg_attr(docsrs, doc(cfg(feature = "std")))]
pub use nixie_proof as proof;

/// Current version of Nixie
pub const VERSION: &str = env!("CARGO_PKG_VERSION");

#[cfg(test)]
mod tests {
    #[test]
    fn test_version() {
        assert!(!super::VERSION.is_empty());
    }
}
