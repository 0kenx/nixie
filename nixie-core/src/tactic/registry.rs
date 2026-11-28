//! Tactic Registry for Nixie.
//!
//! Provides a string-keyed factory map for all concrete tactic implementations
//! in `nixie-core`. Any crate that can access `nixie-core` can call
//! [`default_registry`] to obtain a fully populated registry and then call
//! [`TacticRegistry::create`] by name, without knowing the concrete types.
//!
//! # Design
//!
//! - [`TacticRegistry`] is a plain `HashMap`-backed struct – no
//!   `lazy_static`/`once_cell` global state.  Each call to
//!   [`default_registry`] produces an independent instance, which is cheap
//!   because the factories are function pointers wrapped in `Box<dyn Fn>`.
//! - Factories that require a `TermManager` (stateful tactics) are represented
//!   by their *stateless* Newtype wrappers, which implement
//!   [`crate::tactic::core::Tactic`] and honestly return
//!   [`TacticResult::NotApplicable`] (or an unchanged goal) from `apply`,
//!   since [`Tactic::apply`] has no
//!   `TermManager` parameter to allocate fresh terms with.
//! - Tactics whose *real* transformation genuinely requires `&mut
//!   TermManager` access (currently `ArithBoundsTactic::analyze` and
//!   `BitBlaster::blast_goal`) are additionally exposed through a second,
//!   parallel by-name dispatch path: [`ManagedTactic`] /
//!   [`TacticRegistry::create_managed`]. This is the *real, working*
//!   implementation – callers that hold a `&mut TermManager` (e.g. a
//!   tactic-pipeline driver that owns the goal's term manager) should
//!   prefer `create_managed` over `create` for these names to get an actual
//!   transformation instead of a honest no-op/`NotApplicable`.
//! - Tactics that have no zero-argument constructor (e.g. `DerTactic`,
//!   `MbpTactic`) are excluded and documented below.
//!
//! # Excluded tactics
//!
//! | Tactic | Reason |
//! |--------|--------|
//! | `DerTactic` / `StatelessDerTactic` | `StatelessDerTactic` does not implement `Tactic`; its `apply` requires a `&mut TermManager` argument. |
//! | `MbpTactic` | No `Tactic` impl; requires a `&mut TermManager` and `MbpEngine` at construction. |
//! | `ScriptableTactic` | Requires a Rhai script string at construction time. |
//! | `CondTactic` / `WhenTactic` / `FailIfTactic` | Require combinator sub-tactics at construction. |
//! | `TseitinCnfTactic` / `NnfTactic` (stateful) | Require `&mut TermManager`. |
//! | `SkolemizationTactic` / `QuantifierInstantiationTactic` / `UniversalEliminationTactic` | Require `&mut TermManager`. |
//! | `FactorTactic` | Registered as "factor" using `Default`. |
//! | `BvArray2UfTactic` | Registered as "bvarray2uf" using `Default`. |
//!
//! `ArithBoundsTactic` ("arith-bounds") and the bit-blasting engine
//! (`BitBlaster`, "bit-blast") are registered on *both* paths: the plain
//! [`Tactic`]-only path (honest `NotApplicable`/detection-only, for callers
//! without manager access) and the [`ManagedTactic`] path (the real
//! analysis/blasting, for callers with manager access).

use crate::prelude::HashMap;
use crate::prelude::*;

use crate::ast::TermManager;
use crate::error::Result;
use crate::tactic::core::{Goal, Tactic, TacticResult};

// ======== Type aliases ========

/// Type alias for a boxed tactic factory closure.
type TacticFactory = Box<dyn Fn() -> Box<dyn Tactic> + Send + Sync>;

/// Type alias for a boxed [`ManagedTactic`] factory closure.
type ManagedTacticFactory = Box<dyn Fn() -> Box<dyn ManagedTactic> + Send + Sync>;

// ======== Concrete tactic imports ========

// Top-level stateless tactics
use super::ackermann::StatelessAckermannizeTactic;
use super::aggressive_simplify::StatelessAggressiveSimplifyTactic;
use super::bitblast::{BitBlaster, StatelessBitBlastTactic};
use super::ctx_simplify::StatelessCtxSolverSimplifyTactic;
use super::eliminate::StatelessEliminateUnconstrainedTactic;
use super::pb2bv::StatelessPb2BvTactic;
use super::propagate::StatelessPropagateValuesTactic;
use super::simplify::StatelessSimplifyTactic;
use super::solve_eqs::{
    StatelessCnfTactic, StatelessFourierMotzkinTactic, StatelessNnfTactic, StatelessSolveEqsTactic,
};
use super::split::StatelessSplitTactic;

// Arith tactics
use super::arith::arith_bounds::{ArithBoundsConfig, ArithBoundsTactic};
use super::arith::factor::{FactorTactic, FactorTacticConfig};

// BV tactics
use super::bv::bvarray2uf::{BvArray2UfConfig, BvArray2UfTactic};

// Sub-module tactics with Tactic impl
use super::lia2card::StatelessLia2CardTactic;
use super::nla2bv::StatelessNla2BvTactic;

// ======== ManagedTactic ========

/// A tactic whose real transformation requires mutable access to the
/// [`TermManager`] that owns the goal's terms (to allocate fresh Boolean
/// variables, circuit terms, etc.).
///
/// This exists alongside [`Tactic`] rather than replacing it because
/// [`Tactic::apply`] intentionally has no `TermManager` parameter (many
/// tactics are genuinely stateless and manager-free). Implementors that
/// *also* implement [`Tactic`] must keep that impl honest – e.g. by
/// returning [`TacticResult::NotApplicable`] or the goal unchanged – since
/// [`Tactic::apply`] structurally cannot perform the real transformation.
pub trait ManagedTactic: Send + Sync {
    /// The canonical registry name of this tactic.
    fn name(&self) -> &str;

    /// Apply the tactic to `goal`, allocating any new terms it needs in
    /// `manager`.
    fn apply_with_manager(
        &mut self,
        goal: &Goal,
        manager: &mut TermManager,
    ) -> Result<TacticResult>;

    /// Get a description of the tactic.
    fn description(&self) -> &str {
        ""
    }
}

impl ManagedTactic for ArithBoundsTactic {
    fn name(&self) -> &str {
        "arith-bounds"
    }

    fn apply_with_manager(
        &mut self,
        goal: &Goal,
        manager: &mut TermManager,
    ) -> Result<TacticResult> {
        // `analyze` only reads the manager (it never allocates terms), so
        // the `&mut TermManager` is implicitly reborrowed as `&TermManager`
        // here.
        self.analyze(goal, manager)
    }

    fn description(&self) -> &str {
        "Extracts literal variable bounds, detects inconsistencies as early UNSAT, \
         and drops assertions provably implied by the surviving bounds"
    }
}

impl ManagedTactic for BitBlaster {
    fn name(&self) -> &str {
        "bit-blast"
    }

    fn apply_with_manager(
        &mut self,
        goal: &Goal,
        manager: &mut TermManager,
    ) -> Result<TacticResult> {
        self.blast_goal(goal, manager)
    }

    fn description(&self) -> &str {
        "Bit-blasts quantifier-free BitVector/Boolean formulas into pure Boolean circuits \
         (ripple-carry arithmetic, shift-and-add multiplier, restoring divider, barrel \
         shifter, MSB-to-LSB comparators); bails out honestly via NotApplicable on any \
         unsupported construct"
    }
}

// ======== TacticRegistry ========

/// A registry mapping string names to zero-argument tactic constructor closures.
///
/// Call [`default_registry`] to obtain a pre-populated instance.
pub struct TacticRegistry {
    factories: HashMap<&'static str, TacticFactory>,
    managed_factories: HashMap<&'static str, ManagedTacticFactory>,
}

impl TacticRegistry {
    /// Create an empty registry.
    #[must_use]
    pub fn new() -> Self {
        Self {
            factories: HashMap::new(),
            managed_factories: HashMap::new(),
        }
    }

    /// Register a tactic factory under the given canonical name.
    ///
    /// Subsequent calls with the same name overwrite the previous registration.
    pub fn register<F>(&mut self, name: &'static str, factory: F)
    where
        F: Fn() -> Box<dyn Tactic> + Send + Sync + 'static,
    {
        self.factories
            .insert(name, Box::new(factory) as TacticFactory);
    }

    /// Register a [`ManagedTactic`] factory under the given canonical name.
    ///
    /// Subsequent calls with the same name overwrite the previous registration.
    pub fn register_managed<F>(&mut self, name: &'static str, factory: F)
    where
        F: Fn() -> Box<dyn ManagedTactic> + Send + Sync + 'static,
    {
        self.managed_factories
            .insert(name, Box::new(factory) as ManagedTacticFactory);
    }

    /// Create a fresh tactic instance by name.
    ///
    /// Returns `None` if `name` is not registered.
    #[must_use]
    pub fn create(&self, name: &str) -> Option<Box<dyn Tactic>> {
        self.factories.get(name).map(|f| f())
    }

    /// Create a fresh [`ManagedTactic`] instance by name.
    ///
    /// Returns `None` if `name` has no manager-aware registration – either
    /// because the tactic doesn't need `TermManager` access at all (use
    /// [`create`](Self::create) instead), or because it isn't registered.
    #[must_use]
    pub fn create_managed(&self, name: &str) -> Option<Box<dyn ManagedTactic>> {
        self.managed_factories.get(name).map(|f| f())
    }

    /// Returns a sorted list of all registered tactic names.
    #[must_use]
    pub fn names(&self) -> Vec<&'static str> {
        let mut v: Vec<_> = self.factories.keys().copied().collect();
        v.sort_unstable();
        v
    }

    /// Returns a sorted list of all registered [`ManagedTactic`] names.
    #[must_use]
    pub fn managed_names(&self) -> Vec<&'static str> {
        let mut v: Vec<_> = self.managed_factories.keys().copied().collect();
        v.sort_unstable();
        v
    }

    /// Returns `true` if `name` is registered in this registry.
    #[must_use]
    pub fn contains(&self, name: &str) -> bool {
        self.factories.contains_key(name)
    }

    /// Returns `true` if `name` has a manager-aware registration.
    #[must_use]
    pub fn contains_managed(&self, name: &str) -> bool {
        self.managed_factories.contains_key(name)
    }
}

impl Default for TacticRegistry {
    fn default() -> Self {
        Self::new()
    }
}

// ======== SkipTactic ========

/// A no-op tactic that always returns `SubGoals` with the goal unchanged.
///
/// Used as the `"skip"` entry in the default registry.
#[derive(Debug, Clone, Default)]
struct SkipTactic;

impl Tactic for SkipTactic {
    fn name(&self) -> &str {
        "skip"
    }

    fn apply(&self, goal: &Goal) -> Result<TacticResult> {
        Ok(TacticResult::SubGoals(vec![goal.clone()]))
    }

    fn description(&self) -> &str {
        "A no-op tactic that returns the goal unchanged"
    }
}

// ======== Manager-backed wrappers for the stateful tactics ========
//
// Each stateful tactic (`SimplifyTactic`, `SolveEqsTactic`, …) borrows a
// `&mut TermManager` at construction and performs its real transformation in
// `apply_mut`. Their `Tactic`-only newtypes cannot do this (the manager-free
// `Tactic::apply` returns an honest `NotApplicable`). These zero-sized
// [`ManagedTactic`] wrappers construct the stateful tactic with the caller's
// manager and delegate to `apply_mut`, so `create_managed(name)` performs the
// actual work (P4-1107).
macro_rules! managed_stateful_wrapper {
    ($wrapper:ident, $name:literal, $ctor:path, $desc:literal) => {
        struct $wrapper;

        impl ManagedTactic for $wrapper {
            fn name(&self) -> &str {
                $name
            }

            fn apply_with_manager(
                &mut self,
                goal: &Goal,
                manager: &mut TermManager,
            ) -> Result<TacticResult> {
                $ctor(manager).apply_mut(goal)
            }

            fn description(&self) -> &str {
                $desc
            }
        }
    };
}

managed_stateful_wrapper!(
    ManagedSimplify,
    "simplify",
    super::simplify::SimplifyTactic::new,
    "Simplifies boolean and arithmetic expressions"
);
managed_stateful_wrapper!(
    ManagedPropagateValues,
    "propagate-values",
    super::propagate::PropagateValuesTactic::new,
    "Propagates constant values through the formula"
);
managed_stateful_wrapper!(
    ManagedCtxSolverSimplify,
    "ctx-solver-simplify",
    super::ctx_simplify::CtxSolverSimplifyTactic::new,
    "Simplifies assertions using other assertions as context"
);
managed_stateful_wrapper!(
    ManagedAggressiveSimplify,
    "aggressive-simplify",
    super::aggressive_simplify::AggressiveSimplifyTactic::new,
    "Applies aggressive Boolean and arithmetic simplifications"
);
managed_stateful_wrapper!(
    ManagedElimUncnstr,
    "elim-uncnstr",
    super::eliminate::EliminateUnconstrainedTactic::new,
    "Eliminates unconstrained variables from the formula"
);
managed_stateful_wrapper!(
    ManagedSolveEqs,
    "solve-eqs",
    super::solve_eqs::SolveEqsTactic::new,
    "Gaussian elimination for linear equations - solves x = expr and substitutes"
);
managed_stateful_wrapper!(
    ManagedFourierMotzkin,
    "fm",
    super::solve_eqs::FourierMotzkinTactic::new,
    "Fourier-Motzkin variable elimination for linear arithmetic"
);
managed_stateful_wrapper!(
    ManagedNnf,
    "nnf",
    super::solve_eqs::NnfTactic::new,
    "Convert formulas to Negation Normal Form"
);
managed_stateful_wrapper!(
    ManagedTseitinCnf,
    "tseitin-cnf",
    super::solve_eqs::TseitinCnfTactic::new,
    "Convert formulas to Conjunctive Normal Form using the Tseitin transformation"
);
managed_stateful_wrapper!(
    ManagedAckermannize,
    "ackermannize",
    super::ackermann::AckermannizeTactic::new,
    "Eliminates uninterpreted functions by adding functional consistency constraints"
);
managed_stateful_wrapper!(
    ManagedSplit,
    "split",
    super::split::SplitTactic::new,
    "Performs case splitting on boolean subterms"
);

// ======== default_registry ========

/// Build and return the default registry with all known zero-argument tactics
/// registered under their canonical names.
///
/// This is a free function (not a global singleton) so that callers always
/// get an independent, freshly constructed registry – useful for testing and
/// for avoiding `Send`/`Sync` complexity of globals.
#[must_use]
pub fn default_registry() -> TacticRegistry {
    let mut reg = TacticRegistry::new();

    // ======== Core simplification tactics ========
    reg.register("simplify", || Box::new(StatelessSimplifyTactic));
    reg.register("propagate-values", || {
        Box::new(StatelessPropagateValuesTactic)
    });
    reg.register("ctx-solver-simplify", || {
        Box::new(StatelessCtxSolverSimplifyTactic)
    });
    reg.register("aggressive-simplify", || {
        Box::new(StatelessAggressiveSimplifyTactic)
    });

    // ======== Bit-blasting and bitvector tactics ========
    reg.register("bit-blast", || Box::new(StatelessBitBlastTactic));
    reg.register("bvarray2uf", || {
        Box::new(BvArray2UfTactic::new(BvArray2UfConfig::default()))
    });

    // ======== UF (uninterpreted functions) ========
    reg.register("ackermannize", || Box::new(StatelessAckermannizeTactic));

    // ======== Variable elimination and equation solving ========
    reg.register("elim-uncnstr", || {
        Box::new(StatelessEliminateUnconstrainedTactic)
    });
    reg.register("solve-eqs", || Box::new(StatelessSolveEqsTactic));

    // ======== Normal forms and CNF ========
    reg.register("nnf", || Box::new(StatelessNnfTactic));
    reg.register("tseitin-cnf", || Box::new(StatelessCnfTactic));

    // ======== Arithmetic tactics ========
    reg.register("fm", || Box::new(StatelessFourierMotzkinTactic));
    reg.register("arith-bounds", || {
        Box::new(ArithBoundsTactic::new(ArithBoundsConfig::default()))
    });
    reg.register("factor", || {
        Box::new(FactorTactic::new(FactorTacticConfig::default()))
    });

    // ======== Pseudo-boolean and cardinality ========
    reg.register("pb2bv", || Box::new(StatelessPb2BvTactic));
    reg.register("lia2card", || Box::new(StatelessLia2CardTactic::new()));

    // ======== Non-linear arithmetic ========
    reg.register("nla2bv", || Box::new(StatelessNla2BvTactic::new()));

    // ======== Goal splitting ========
    reg.register("split", || Box::new(StatelessSplitTactic));

    // ======== Utility ========
    reg.register("skip", || Box::new(SkipTactic));

    // ======== Manager-aware tactics (real, TermManager-backed implementations) ========
    //
    // These duplicate the "arith-bounds" / "bit-blast" names on the
    // `create_managed` path with the *working* implementation: unlike their
    // `Tactic`-only counterparts above (which are structurally limited to
    // NotApplicable / detection-only, since `Tactic::apply` has no manager
    // parameter), these call the real `ArithBoundsTactic::analyze` /
    // `BitBlaster::blast_goal` entry points.
    reg.register_managed("arith-bounds", || {
        Box::new(ArithBoundsTactic::new(ArithBoundsConfig::default()))
    });
    reg.register_managed("bit-blast", || Box::new(BitBlaster::new()));

    // Manager-backed wrappers for the remaining stateful tactics. Their
    // `Tactic`-only counterparts registered above are honest `NotApplicable`
    // no-ops (they have no manager to transform with); these `create_managed`
    // entries run the real `apply_mut` transformation (P4-1107).
    reg.register_managed("simplify", || Box::new(ManagedSimplify));
    reg.register_managed("propagate-values", || Box::new(ManagedPropagateValues));
    reg.register_managed("ctx-solver-simplify", || Box::new(ManagedCtxSolverSimplify));
    reg.register_managed("aggressive-simplify", || {
        Box::new(ManagedAggressiveSimplify)
    });
    reg.register_managed("elim-uncnstr", || Box::new(ManagedElimUncnstr));
    reg.register_managed("solve-eqs", || Box::new(ManagedSolveEqs));
    reg.register_managed("fm", || Box::new(ManagedFourierMotzkin));
    reg.register_managed("nnf", || Box::new(ManagedNnf));
    reg.register_managed("tseitin-cnf", || Box::new(ManagedTseitinCnf));
    reg.register_managed("ackermannize", || Box::new(ManagedAckermannize));
    reg.register_managed("split", || Box::new(ManagedSplit));

    reg
}

// ======== Tests ========

#[cfg(test)]
mod tests;
