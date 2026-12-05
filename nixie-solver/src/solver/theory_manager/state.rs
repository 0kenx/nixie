//! The inputs of a [`TheoryManager`](super::TheoryManager), in four named
//! groups (issue #128, ADR 0029): the round used to take thirty-five
//! positional parameters, unreadable at every call and at the macro that
//! builds it.

use super::super::types::{Constraint, ParsedArithConstraint, Polarity, Statistics, TheoryMode};
use super::derived_reasons::DerivedReasons;
use crate::prelude::*;
use nixie_core::TermId;
use nixie_sat::{Lit, Var};
use nixie_theories::arithmetic::ArithSolver;
use nixie_theories::bv::BvSolver;
use nixie_theories::euf::EufSolver;

/// The solver's theory solvers, borrowed for the round.
pub(crate) struct TheoryHandles<'a> {
    pub(crate) euf: &'a mut EufSolver,
    pub(crate) arith: &'a mut ArithSolver,
    pub(crate) bv: &'a mut BvSolver,
    pub(crate) diff: &'a mut nixie_theories::DiffLogicSolver,
    pub(crate) registered_theories: &'a mut Vec<Box<dyn nixie_theories::Theory>>,
    pub(crate) array_theory: &'a mut super::super::array_theory::ArrayTheory,
}

/// The orchestrator's view of the solver's atoms: the tables the encoder
/// built, borrowed for the round.
pub(crate) struct AtomTables<'a> {
    /// Bitvector terms (for identifying BV variables)
    pub(crate) bv_terms: &'a FxHashSet<TermId>,
    /// Mapping from SAT variables to constraints
    pub(crate) var_to_constraint: &'a FxHashMap<Var, Constraint>,
    /// Mapping from SAT variables to parsed arithmetic constraints
    pub(crate) var_to_parsed_arith: &'a FxHashMap<Var, ParsedArithConstraint>,
    /// The solver's `reason term → atom var` cache over that table (`reason_to_var`).
    pub(crate) aprop_reason_to_var: &'a core::cell::RefCell<(usize, FxHashMap<TermId, Var>)>,
    /// Mapping from terms to SAT variables (for conflict clause generation)
    pub(crate) term_to_var: &'a FxHashMap<TermId, Var>,
    /// Reverse mapping from SAT variables to terms (for EUF merge reasons)
    pub(crate) var_to_term: &'a Vec<TermId>,
    /// `const TermId -> proxy TermId` map from `purify_numeric_uf_args`.  Because
    /// that pass uses a *global* substitute, a constant abstracted out of one
    /// UF application is replaced *everywhere* – including in arithmetic like
    /// `(+ x 1)` -> `(+ x __nixie_numarg)`, which destroys difference-logic
    /// shape.  Inverting this map lets the DL-primary path fold those proxies
    /// back into the atom's constant, restoring DL shape.
    pub(crate) numarg_proxies: &'a FxHashMap<TermId, TermId>,
    /// Numeric constants to pin into arithmetic as interface terms each
    /// combine round – un-purified functions' arguments and `select`/`store`
    /// indices alike; see the Solver field of the same name for why these
    /// exist and why the pin is re-asserted here.
    pub(crate) interface_const_pins: &'a FxHashMap<TermId, num_rational::Rational64>,
    /// Canonical `IntConst(0)` term – the DL solver's zero reference for
    /// absolute single-variable bounds (`x ≤ k` is fed as the edge
    /// `zero → x` of weight `k`).  Registered as an ordinary DL variable; a
    /// free zero gives correct feasibility (bounds `x ≤ k`, `x ≥ k'` form a
    /// `zero→x→zero` cycle of weight `k − k'`, infeasible iff `k < k'`) and
    /// never introduces spurious infeasibility.  Used as the second endpoint
    /// of single-variable bounds on the dense-core path (`x ≤ k` ≡ edge
    /// `zero → x`, weight `k` – Z3's dense solver internalises numerals the
    /// same way).  The sparse engine still defers 1-var bounds to the simplex
    /// (the zero hub inflated the seeded-SPFA check; see `diff_primary_check`).
    pub(crate) zero_term: TermId,
    /// Fresh `ite`-result constants (`__nixie_ite_*`) axiomatized against
    /// constants (z3-style triangle).  Used by `final_check` to theory-propagate
    /// the `le`/`ge` atoms deterministically when arithmetic fixes such a term
    /// to a constant, so the equality is shared to EUF without CDCL search and
    /// without fragile model-based merging.
    pub(crate) ite_result_terms: &'a FxHashSet<TermId>,
    pub(crate) boolean_encodings: Option<&'a FxHashMap<TermId, (Lit, Polarity)>>,
    /// A large-`distinct` injective-map encoding is live (borrowed from the
    /// `Solver`).  Gates the co-located care-split proposals in
    /// [`Self::nelson_oppen_combine`]: without an injective encoding in the
    /// clause set, co-located-but-unmerged UF arguments are none of this
    /// round's business, and proposing splits for them would perturb input
    /// families whose search the tentative-arrangement rounds were gated
    /// away from for cause (see `arrange_model_equal_pairs`'s DL-family
    /// gate and the wisas note there).
    pub(crate) has_injective_distinct: bool,
    /// `(result term, arguments)` of the live injective-map `distinct`
    /// encodings (borrowed from the `Solver`).  The co-located proposal
    /// block consults the *result literals*: separation is the encoding's
    /// business only in models where a `distinct` term is actually TRUE –
    /// a negated `distinct` collides its arguments by design, and
    /// proposing splits for it manufactures phantom work (measured: a
    /// bare ¬distinct over 33 free Int variables burned ~2500 final-check
    /// arith refutations fighting its own witness before this gate).
    pub(crate) injective_specs: &'a [(TermId, Vec<TermId>)],
}

/// How this round is configured: the solver's settings and the routing the
/// round was started with. The manager keeps the group whole; the facts it
/// derives from the routing (`is_dl_family`, `dl_pure`, `bv_pure`, the
/// embedded-check ceiling) are the manager's own fields, as they always were.
pub(crate) struct Round<'a> {
    /// Theory checking mode
    pub(crate) theory_mode: TheoryMode,
    /// The orchestrator's experiment switches the solver carries (ADR 0028).
    pub(crate) knobs: crate::knobs::SolverKnobs,
    /// Maximum conflicts allowed (0 = unlimited)
    pub(crate) max_conflicts: u64,
    /// The ceiling on embedded BV checks before the round gives up on them.
    pub(crate) max_bv_embedded_checks: u64,
    pub(crate) has_array_ops: bool,
    pub(crate) deadline: Option<nixie_time::Instant>,
    /// The benchmark's declared logic, if any.
    pub(crate) logic: Option<&'a str>,
    /// The round's routing: pure difference logic, and the sparse DL engine.
    pub(crate) pure_dl: bool,
    pub(crate) sparse_dl: bool,
    /// Whether the goal has set or bag terms (arms their element propagation).
    pub(crate) has_set_or_bag_terms: bool,
}

/// What the round reports back to the solver: the statistics it counts in
/// and the derived-equality explanations it records.
pub(crate) struct Accounting<'a> {
    /// Reference to solver statistics (for tracking)
    pub(crate) statistics: &'a mut Statistics,
    /// Explanations for reason terms that stand for a *derived* equality
    /// propagated between theories.
    ///
    /// `ArithSolver` records a single `TermId` per assertion, so an equality
    /// propagated out of congruence closure (`f(a) = f(b)` because `a = b`) can
    /// only be tagged with one of its own operands – a term that names no
    /// literal.  The EUF explanation of that equality is kept here, keyed by the
    /// tag, and [`Self::terms_to_conflict_clause`] expands the tag into those
    /// literals.  Without this the conflict clause would blame only the
    /// arithmetic atoms and refute a satisfiable formula at level 0.
    ///
    /// The table is **owned by the `Solver`**, not by this manager, because the
    /// arithmetic solver it explains is: `Solver::check` builds a fresh manager
    /// for every MBQI round while deliberately keeping the theory solvers'
    /// state.  A per-manager map started empty in front of a tableau that still
    /// held the previous round's derived equalities.  See
    /// [`DerivedReasons`] for the scope-depth pruning rule.
    pub(crate) derived_reasons: &'a mut DerivedReasons,
}
