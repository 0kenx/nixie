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
//! - Nelson-Oppen theory combination
//!
//! # Architecture
//!
//! Each theory solver implements the [`Theory`] trait which provides:
//! - `assert_literal`: Process a new assignment
//! - `propagate`: Perform theory propagation
//! - `check`: Check consistency and produce conflicts
//! - `explain`: Generate explanations for propagated literals
//! - `backtrack`: Handle backtracking
//!
//! # Examples
//!
//! ## Theory Combination
//!
//! ```ignore
//! use nixie_theories::{TheoryCombiner, CombinationConfig};
//! use nixie_theories::euf::EufSolver;
//! use nixie_theories::arithmetic::LraSolver;
//!
//! // Create a combiner with EUF and LRA
//! let config = CombinationConfig::default();
//! let combiner = TheoryCombiner::new(config);
//! ```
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

mod env;

mod prelude;

// ======== Always-available modules (no_std compatible) ========
pub mod arithmetic;
pub mod array;
pub mod array_eager_expand;
/// The finite-bag (multiset) theory: an eager count reduction (`bag.rs`),
/// the model side of which (`bag_model.rs`) the solver drives.
pub mod bag;
pub mod bv;
pub mod character;
pub mod combination;
pub mod config;
pub mod cp;
pub mod datatype;
pub mod diff_logic;
pub mod error;
pub mod euf;
pub mod ff_euf;
pub mod ff_theory;
pub mod fp;
pub mod fp_interval_prop;
pub mod fsm;
pub mod graph;
pub mod hashcons;
pub(crate) mod lru_cache;
pub mod pb;
pub mod propagation;
#[cfg(feature = "std")]
pub mod quantifier;
pub mod quantifier_code_tree;
pub mod recfun;
pub mod set;
pub mod simplify;
pub mod special_relations;
pub mod string;
pub mod string_length_prop;
mod theory;
pub mod trans;
pub mod user_propagator;
pub mod utvpi;
pub mod watched;
pub mod wmaxsat;

// ======== std-only modules ========
pub mod ania_ground;
#[cfg(feature = "std")]
pub mod checking;
pub mod nia_cdcl;
pub mod nl_dispatch;
#[cfg(feature = "nlsat")]
pub mod nl_dpll;
/// Exact BigRational re-verification of a candidate nonlinear witness against
/// the untouched assertions (std-only).
pub mod nl_eval;
pub mod nl_model_search;
pub mod nl_preprocess;
/// Exact-value language for nonlinear witnesses (rational or `root-obj`
/// algebraic). Ungated data: only its *population* is feature-dependent.
pub mod nl_witness;
#[cfg(feature = "nlsat")]
pub mod nlsat;
#[cfg(feature = "std")]
pub mod sls;

// ======== Always-available exports ========
pub use combination::{Purifier, SharedVar, TheoryCombiner};
pub use config::{
    BranchingHeuristic, BvConfig, CombinationConfig, CombinationMode, LiaConfig, SimplexConfig,
    TheoryConfig,
};
pub use datatype::{Constructor, DatatypeDecl, DatatypeSolver, DatatypeSort, Field, Selector};
pub use error::{ConflictInfo, ResourceLimit, SolverStats, TheoryError, TheoryResult};
pub use fp::{FpFormat, FpRoundingMode, FpSolver, FpValue};
pub use hashcons::{HashConsTable, HcTerm};
pub use propagation::{Propagation, PropagationPriority, PropagationQueue, PropagationStats};
pub use simplify::{SimplifyContext, SimplifyResult, SimplifyStats};
pub use string::{Regex, RegexOp, StringSolver};
pub use theory::{
    EqualityNotification, Theory, TheoryCombination, TheoryId, TheoryResult as TheoryCheckResult,
};
pub use watched::{WatchList, WatchStats, WatchedConstraint};

// Array eager expansion exports
pub use array_eager_expand::{
    EagerArrayExpander, EagerExpandConfig, EagerExpandStats, ExpandedArray,
};

// Floating-point interval propagation exports
pub use fp_interval_prop::{
    FpInterval, FpIntervalPropagator, FpIntervalStats, RoundingMode as FpIntervalRoundingMode,
};

// String length propagation exports
pub use string_length_prop::{LengthConstraint, LengthDomain, LengthPropStats, LengthPropagator};

// Quantifier solver exports
#[cfg(feature = "std")]
pub use quantifier::{
    InstantiationLemma, QuantifierConfig, QuantifierSolver, QuantifierStats, TrackedQuantifier,
};
pub use quantifier_code_tree::{
    CodeTree, CodeTreeInstr, CodeTreeStats, CompiledPattern, Match, PatternVar,
};

// Recursive function solver exports
pub use recfun::{CaseDef, RecFunConfig, RecFunDef, RecFunId, RecFunSolver, RecFunStats};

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
    BellmanFord, ConstraintGraph, DenseDlCore, DiffConstraint, DiffEdge, DiffLogicConfig,
    DiffLogicResult, DiffLogicSolver, DiffLogicStats, DiffVar, DlAssert, DlPropagation,
    NegativeCycle,
};

// UTVPI exports
pub use utvpi::{
    DetectedConstraint, DoubledGraph, DoubledNode, Sign, UtConstraint, UtConstraintKind, UtEdge,
    UtvpiConfig, UtvpiDetector, UtvpiDetectorStats, UtvpiResult, UtvpiSolver, UtvpiStats,
};

// Weighted MaxSAT exports
pub use wmaxsat::{
    SoftClause, WMaxSatConfig, WMaxSatResult, WMaxSatSolver, WMaxSatStats, Weight as WMaxWeight,
};

// Character theory exports
pub use character::{
    AdvancedCharSolver, CaseFoldMode, CaseFolder, CharClass, CharConfig, CharConstraint,
    CharDomain, CharNormalizer, CharResult, CharSolver, CharStats, CharValue, CharVar, CharWidth,
    CodePoint, NormalizationForm, UnicodeBlock, UnicodeCategory, UnicodeScript,
};

// Set theory exports
pub use set::{
    CardConstraint, CardConstraintKind, CardDomain, CardPropagator, CardResult, CardStats, EnumSet,
    FiniteSetEnumerator, MemberConstraint, MemberDomain, MemberPropagator, MemberResult,
    MemberStats, MemberVar, PowersetBuilder, PowersetConstraint, PowersetIter, PowersetResult,
    PowersetStats, SetBinOp, SetComplement, SetConfig, SetConstraint, SetDifference, SetElement,
    SetEnumConfig, SetEnumResult, SetEnumStats, SetExpr, SetIntersection, SetOp, SetOpBuilder,
    SetOpResult, SetOpStats, SetResult, SetSolver, SetSort, SetStats, SetUnion, SetVar, SetVarId,
    SubsetConstraint, SubsetDomain, SubsetGraph, SubsetPropagator, SubsetResult, SubsetStats,
};

// ======== std-only exports ========

// Theory checking exports
#[cfg(feature = "std")]
pub use checking::{
    ArithCheckConfig, ArithChecker, ArrayChecker, BvChecker, CheckResult, CheckerStats,
    CombinedChecker, Literal, ProofChecker, ProofStep, ProofStepKind, QuantChecker, TheoryChecker,
    TheoryKind,
};

// SLS theory exports
#[cfg(feature = "std")]
pub use sls::{
    // Backbone detection
    BackboneDetector,
    // BMS selector
    BmsConfig,
    BmsSelector,
    // CCAnr enhancements
    CcanrConfig,
    CcanrEnhancer,
    // Core SLS
    ClauseId,
    // Clause importance
    ClauseImportance,
    // Clause simplification
    ClauseSimplifier,
    ClauseWeightManager,
    // DDFW weights
    DdfwConfig,
    DdfwManager,
    // Diversification
    DiversificationManager,
    DiversificationStrategy,
    FocusedWalk,
    FocusedWalkConfig,
    // Hybrid SLS-CDCL
    HybridSlsInterface,
    // Novelty heuristics
    NoveltyConfig,
    NoveltySelector,
    PhaseMode,
    PhaseSaver,
    // Portfolio SLS
    PortfolioConfig,
    PortfolioSls,
    // Restart strategies
    RestartManager,
    RestartStrategy,
    SlsAlgorithm,
    SlsConfig,
    SlsResult,
    SlsSolver,
    SlsStats,
    // Solution learning
    SolutionLearner,
    // Solution verification
    SolutionVerifier,
    // Sparrow algorithm
    SparrowConfig,
    SparrowSelector,
    VarActivity,
    VarSelectHeuristic,
    VerificationResult,
    WeightedSlsConfig,
    WeightedSlsSolver,
    WeightedSlsStats,
    WeightingScheme,
    // YalSAT
    YalsatConfig,
    YalsatSolver,
};
