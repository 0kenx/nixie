//! Nixie Theory Solvers
//!
//! This crate provides theory solvers for the CDCL(T) framework:
//! - **EUF** (Equality with Uninterpreted Functions) using E-graphs
//! - **LRA/LIA** (Linear Real/Integer Arithmetic) using Simplex
//! - **BV** (BitVectors) using bit-blasting and word-level propagation
//! - **Arrays** (Extensional Arrays) using read-over-write axioms
//! - **FP** (Floating-Point) IEEE 754 using bit-blasting
//! - **Datatypes** (Algebraic Data Types) for lists, trees, enums
//! - **Strings** (Word Equations + Regular Expressions) using Brzozowski derivatives
//! - **Sets** (Set Theory) with union, intersection, membership, cardinality, and powerset
//! - **Difference Logic** (DL) for constraints x - y ≤ c using Bellman-Ford
//! - **UTVPI** (Unit Two-Variable Per Inequality) for constraints ±x ± y ≤ c
//! - **Pseudo-Boolean** (PB) for cardinality and weighted constraints
//! - **Special Relations** for partial/total orders, transitive closure
//! - **Finite Graphs** for reified directed reachability and acyclicity over
//!   fixed vertex universes (explained user-propagator integration)
//!
//! # Architecture
//!
//! Each theory solver implements the [`Theory`] trait: `can_handle` says
//! which terms the theory decides, `assert_true`/`assert_false` hand it the
//! atoms the search has assigned, `check` answers `Sat`, `Unsat` with the
//! refuting terms, `Propagate` with explained literals, or `Unknown`, and
//! `push`, `pop` and `reset` keep its state scope-consistent. The theories
//! are combined by the orchestrator (`nixie_solver::TheoryManager`); this
//! crate holds no combination procedure of its own.
//!
//! # Examples
//!
//! ## User Propagator
//!
//! ```ignore
//! use nixie_theories::user_propagator::{UserPropagator, PropagatorCallback};
//!
//! struct MyPropagator;
//!
//! impl PropagatorCallback for MyPropagator {
//!     fn on_push(&mut self) {}
//!     fn on_pop(&mut self, _num_scopes: u32) {}
//!     fn on_fixed(&mut self, _term: TermId, _value: bool) -> Vec<TermId> {
//!         vec![]
//!     }
//! }
//! ```

// A library crate writes to no standard stream (issue #56): diagnostics are
// `tracing` events and the binary picks the subscriber, so a stray `println!`
// can never interleave with an SMT-LIB response on stdout. Applies to this
// target only; tests and examples print as they please.
#![deny(clippy::print_stdout, clippy::print_stderr)]
#![cfg_attr(not(feature = "std"), no_std)]
#![forbid(unsafe_code)]
#![warn(missing_docs)]
// Without `std`, every item whose only users are `std`-gated (file tracers,
// thread-backed combinators, environment probes behind them) is unused by
// construction; the configuration is still compiled warning-clean otherwise.
#![cfg_attr(
    not(feature = "std"),
    allow(dead_code, unused_variables, unused_assignments, unused_mut)
)]

// Native builds must never silently end up on nixie-time's frozen stub clock
// (the `nixie-time/std` feature in this crate's manifest is what selects the
// real one; see nixie-time/src/lib.rs). The frozen clock is *by design* in the
// two configurations the cfg excludes: `no_std` (`--no-default-features`) and
// `wasm32-unknown-unknown`, which has no clock.
#[cfg(all(
    feature = "std",
    not(all(target_arch = "wasm32", target_os = "unknown"))
))]
const _: () = assert!(!nixie_time::IS_FROZEN, "nixie-time/std must be forwarded");

#[cfg(not(feature = "std"))]
extern crate alloc;

pub mod knobs;

mod prelude;

// ======== Always-available modules (no_std compatible) ========
pub mod arithmetic;
pub mod array;
/// The finite-bag (multiset) theory: an eager count reduction (`bag.rs`),
/// the model side of which (`bag_model.rs`) the solver drives.
pub mod bag;
pub mod bv;
pub mod config;
pub mod cp;
pub mod datatype;
pub mod diff_logic;
pub mod euf;
pub(crate) mod ff_euf;
pub mod ff_theory;
pub mod fp;
pub mod fsm;
pub mod goal;
pub mod graph;
pub mod pb;
#[cfg(feature = "std")]
pub mod quantifier;
pub mod set;
pub(crate) mod special_relations;
pub mod string;
mod theory;
pub mod trans;
pub mod user_propagator;
pub mod utvpi;

// ======== std-only modules ========
#[cfg(feature = "nlsat")]
pub mod ania_ground;
#[cfg(feature = "std")]
pub mod checking;
#[cfg(feature = "nlsat")]
pub mod nia_cdcl;
#[cfg(feature = "nlsat")]
pub(crate) mod nl_dispatch;
#[cfg(feature = "nlsat")]
pub mod nl_dpll;
/// Exact BigRational re-verification of a candidate nonlinear witness against
/// the untouched assertions (std-only).
pub mod nl_eval;
#[cfg(feature = "nlsat")]
pub(crate) mod nl_model_search;
#[cfg(feature = "nlsat")]
pub(crate) mod nl_preprocess;
/// Exact-value language for nonlinear witnesses (rational or `root-obj`
/// algebraic). Ungated data: only its *population* is feature-dependent.
pub mod nl_witness;
#[cfg(feature = "nlsat")]
pub mod nlsat;

// ======== Always-available exports ========
pub use config::{BranchingHeuristic, BvConfig, LiaConfig, SimplexConfig};
pub use datatype::{Constructor, DatatypeDecl, DatatypeSolver, DatatypeSort, Field, Selector};
pub use fp::{FpFormat, FpRoundingMode, FpSolver, FpValue};
pub use knobs::{Knobs, NiaCdcl};
pub use string::{Regex, RegexOp, StringSolver};
pub use theory::{
    EqualityNotification, Theory, TheoryCombination, TheoryId, TheoryResult as TheoryCheckResult,
};

// User propagator exports
pub use user_propagator::{
    Consequence, PropagatorContext, PropagatorResult, UserPropagator, UserPropagatorManager,
    UserPropagatorStats,
};

// Special relations exports
pub use special_relations::{
    RelationDef, RelationEdge, RelationKind, RelationProperties, SpecialRelationSolver,
    SpecialRelationStats,
};

// Pseudo-Boolean exports
pub use pb::{PbConfig, PbConstraint, PbConstraintKind, PbSolver, PbStats, WeightedLiteral};

// Difference Logic exports
pub use diff_logic::{
    ConstraintGraph, DenseDlCore, DiffConstraint, DiffEdge, DiffLogicConfig, DiffLogicResult,
    DiffLogicSolver, DiffLogicStats, DiffVar, DlAssert, DlPropagation, NegativeCycle,
};

// UTVPI exports
pub use utvpi::{
    DetectedConstraint, DoubledGraph, DoubledNode, Sign, UtConstraint, UtConstraintKind, UtEdge,
    UtvpiConfig, UtvpiDetector, UtvpiDetectorStats, UtvpiResult, UtvpiSolver, UtvpiStats,
};

// Weighted MaxSAT exports

// Character theory exports

// Set theory exports
pub use set::{
    CardConstraintKind, EnumSet, MemberConstraint, MemberDomain, MemberPropagator, MemberResult,
    MemberStats, MemberVar, SetBinOp, SetComplement, SetConfig, SetConstraint, SetExpr, SetOp,
    SetSolver, SetSort, SetStats, SetUnion, SetVar, SetVarId, SubsetConstraint, SubsetDomain,
    SubsetGraph, SubsetPropagator, SubsetResult, SubsetStats,
};

// ======== std-only exports ========

// Theory checking exports
#[cfg(feature = "std")]
#[cfg(feature = "std")]
pub use checking::{
    ArrayChecker, BvChecker, CheckResult, CheckerStats, Literal, ProofChecker, ProofStep,
    ProofStepKind,
};

// SLS theory exports
