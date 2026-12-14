//! The inputs of a [`TheoryManager`](super::TheoryManager), in four named
//! groups (issue #128, ADR 0029): the round used to take thirty-five
//! positional parameters, unreadable at every call and at the macro that
//! builds it.

use super::super::types::{Constraint, ParsedArithConstraint, Polarity, Statistics, TheoryMode};
use super::TrailAtom;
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

/// What can end a round on the caller's account.
pub(crate) struct Limits {
    /// Wall-clock deadline for this solve, derived from `timeout_ms`.  `None`
    /// means no timeout.  Checked in the theory callbacks so a single
    /// uninterruptible `solve_with_theory` call cannot run past the budget:
    /// once the deadline passes we set `resource_exhausted` and stop reporting
    /// conflicts, forcing the search to terminate; the owning `Solver` then
    /// answers `Unknown`.
    pub(crate) deadline: Option<nixie_time::Instant>,
    /// The caller's interrupt flag, read wherever the deadline is and to the
    /// same effect: a raised flag sets `resource_exhausted` here too, so a
    /// cancel does not wait for a theory callback to finish.
    pub(crate) interrupt: Option<Arc<core::sync::atomic::AtomicBool>>,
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
    /// What can end this round on the caller's account: `None` when neither
    /// a deadline nor an interrupt flag is set, which leaves a round with
    /// nothing to read one branch for neither.
    pub(crate) limits: Option<Limits>,
    /// The benchmark's declared logic, if any.
    pub(crate) logic: Option<&'a str>,
    /// The round's routing: pure difference logic, and the sparse DL engine.
    pub(crate) pure_dl: bool,
    pub(crate) sparse_dl: bool,
    /// Whether the goal has set or bag terms (arms their element propagation).
    pub(crate) has_set_or_bag_terms: bool,
    /// Whether theory lemmas must be logged (certified or proof-producing mode,
    /// issue #146). When `false`, the search skips per-propagation lemma
    /// recording and computes EUF equality-atom explanations on demand.
    pub(crate) record_lemmas: bool,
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

/// The SAT assignment as the theory layer saw it: the deduplicated shadow
/// trail with its levels and index, the polarity map and the current
/// decision level.
pub(crate) struct SatAssignment {
    /// Latest SAT-assignment polarity of each theory-atom variable
    /// (`true` = atom assigned true, `false` = assigned false).  Recorded in
    /// `on_assignment` / lazy `final_check` so that `terms_to_conflict_clause`
    /// can emit, for each reason atom, the literal that is currently *false*
    /// (the negation of its assignment).  Without this a negatively-assigned
    /// atom would contribute a currently-*true* literal, violating the
    /// all-literals-false convention `analyze_theory_conflict` relies on and
    /// yielding an unsound lemma.
    ///
    /// Stored as two generation-stamped `Vec`s indexed by `Var` rather than a
    /// `HashMap`: `on_assignment` fires per atom-assignment during SAT
    /// propagation, and the per-access hashing was a measurable cost.  This
    /// map is deliberately *not* pruned on backtrack (`assigned_level` is the
    /// liveness authority), so `assigned_pol_cur` never changes within a
    /// manager's lifetime and the stamp check reduces to "was this var ever
    /// set" -- identical to the previous `HashMap::get` semantics.  A fresh
    /// `TheoryManager` per `Solver::check` re-initialises all three.
    pub(super) assigned_pol_gen: Vec<u32>,
    pub(super) assigned_pol_val: Vec<bool>,
    pub(super) assigned_pol_cur: u32,
    /// Current SAT decision level, mirrored from `on_new_level` / `on_backtrack`.
    /// Used to stamp shadow-trail entries with the level they hold at.
    pub(super) current_level: u32,
    /// Deduplicated shadow of every theory-relevant SAT assignment, in the
    /// order asserted.  Each variable appears at most once.  See [`TrailAtom`]
    /// for why this exists: it lets us detect an in-place polarity flip by the
    /// SAT core and rebuild theory state soundly rather than trust the stale
    /// incremental state.
    pub(super) assignment_trail: Vec<TrailAtom>,
    /// Per-entry levels of `assignment_trail` in lockstep (same indices) –
    /// a parallel u32 array so `on_backtrack`'s "first entry above level"
    /// scan reads contiguous u32s instead of striding through 12-byte
    /// atoms.  Measured on the ASP class (duthen-50): 5.7G scan units per
    /// run made on_backtrack the top theory-layer block (17.7 %).
    pub(super) assignment_trail_levels: Vec<u32>,
    /// Upper bound on the highest level in `assignment_trail` (raised on
    /// push/refresh, tightened to the prune target on backtrack) so the
    /// 38 % of backtracks with nothing above the target are O(1).
    pub(super) assignment_trail_max_level: u32,
    /// Map from a theory variable to its index in `assignment_trail`, for O(1)
    /// flip detection.  Rebuilt whenever the trail is truncated on backtrack.
    ///
    /// Stored as a dense `Vec<u32>` indexed by `Var::index()` (sentinel
    /// `u32::MAX` = absent) rather than a `HashMap`: `on_assignment` fires per
    /// atom-assignment during SAT propagation and the per-access hashing was a
    /// measurable cost on QF_UF.  Grown lazily to cover the variable seen.
    pub(super) trail_index: Vec<u32>,
    /// Decision level at which each entry of the polarity map currently
    /// holds, pruned on backtrack.  Unlike `assignment_trail` this is
    /// maintained in *both* eager and lazy theory modes, because it backs
    /// [`super::TheoryManager::full_assignment_conflict_clause`] – the sound fallback used
    /// when a theory reason cannot be justified.
    ///
    /// Dense `Vec<u32>` indexed by `Var::index()` storing `level + 1` (so `0`
    /// means "unassigned"): same rationale as [`Self::trail_index`].  Pruned
    /// on backtrack by walking only the shadow-trail entries above the
    /// rollback level (its key set is exactly the set of trail vars), which is
    /// O(pruned) instead of a full `HashMap::retain`.
    pub(super) assigned_level: Vec<u32>,
}

impl SatAssignment {
    /// Empty, at level 0, its polarity generation at 1 – the values the
    /// flat manager always started with.
    pub(super) fn new() -> Self {
        Self {
            assigned_pol_gen: Vec::new(),
            assigned_pol_val: Vec::new(),
            assigned_pol_cur: 1,
            current_level: 0,
            assignment_trail: Vec::new(),
            assignment_trail_levels: Vec::new(),
            assignment_trail_max_level: 0,
            trail_index: Vec::new(),
            assigned_level: Vec::new(),
        }
    }
}

/// What has been processed at the current theory scope – the constraint
/// literals, the EUF-derived arithmetic equalities – and the scope markers
/// that rewind them.
pub(crate) struct ScopeMemos {
    /// Current decision level stack for backtracking
    pub(super) level_stack: Vec<usize>,
    /// Constraint literals already processed at the *current* theory scope.
    ///
    /// [`super::TheoryManager::process_constraint`] applies each asserted literal to every
    /// theory solver (EUF merge, tableau rows, DL edges, BV encodings).
    /// EUF merging is idempotent, but the arithmetic/DL/BV sides are
    /// *additive*: the SAT core re-sends an already-assigned literal (the
    /// documented same-polarity idempotent re-send, and propagation
    /// replays), and every re-send used to add a fresh pair of tableau
    /// rows for an equality whose rows were still live.  On
    /// QF_AUFLIA/swap that ballooned a ~100-row tableau past 13,000 rows,
    /// and every subsequent simplex check/pivot/pop paid for the
    /// duplicates.
    ///
    /// A literal processed at a scope is *still in effect* at that scope
    /// (the scope pop that removes its rows also removes its guard entry),
    /// so skipping the re-process is sound: it suppresses a duplicate of
    /// work whose effect is already present.
    pub(super) processed_lit_trail: Vec<(Var, bool)>,
    /// Scope markers into `processed_lit_trail`, parallel to `level_stack`.
    pub(super) processed_lit_marks: Vec<usize>,
    /// O(1) membership mirror of `processed_lit_trail`.
    pub(super) processed_lits: FxHashSet<(Var, bool)>,
    /// Number of processed assignments
    pub(super) processed_count: usize,
    /// EUF-derived equalities already asserted into the arithmetic tableau
    /// at the *current* theory scope.
    ///
    /// [`super::TheoryManager::propagate_euf_equalities_to_arith`] re-runs on every Nelson-
    /// Oppen round and every `final_check`, and without this memo it would
    /// re-`add_eq` every same-class term pair as *fresh tableau rows* each
    /// time – the tableau bloated from ~56 rows to 14k+ rows on
    /// QF_AUFLIA/swap, and every subsequent `Simplex::check`/pivot paid
    /// O(rows) over duplicated constraints.  A pair asserted at a scope is
    /// still implied at that scope (its EUF merge is popped by the same
    /// scope pop that removes the rows), so skipping the re-assertion is
    /// sound: it removes a redundant restatement of a fact the tableau
    /// already holds.
    ///
    /// Trail discipline: `asserted_arith_eqs` gives O(1) membership; the
    /// `asserted_arith_eq_trail` vector records insertion order so a scope
    /// pop can retract exactly the pairs asserted inside it.  Cleared by
    /// [`Self::resync_theory_state`], which resets the arithmetic solver and
    /// therefore wipes the rows this memo claims exist.
    pub(super) asserted_arith_eqs: FxHashSet<(TermId, TermId)>,
    /// Insertion-ordered trail backing `asserted_arith_eqs`; entry `i` is
    /// the scope marker (number of live pairs) when the trail had `i`
    /// entries at `push_theory_scope` time.
    pub(super) asserted_arith_eq_trail: Vec<(TermId, TermId)>,
    /// Scope markers into `asserted_arith_eq_trail`, parallel to
    /// `level_stack`.
    pub(super) asserted_arith_eq_marks: Vec<usize>,
    /// Direct-indexed on-demand justifications for lazily propagated EUF
    /// equality atoms (`Var::index() -> Option<(Lit, LazyEqJustification)>`,
    /// issue #146). Rewound on backtrack via `lazy_eq_trail` / `lazy_eq_marks`.
    pub(super) lazy_eq_reasons: Vec<Option<(Lit, LazyEqJustification)>>,
    /// Undo trail for `lazy_eq_reasons` mutations: `(var, previous_slot)`.
    pub(super) lazy_eq_trail: Vec<(Var, Option<(Lit, LazyEqJustification)>)>,
    /// Scope checkpoints into `lazy_eq_trail`, parallel to `level_stack`.
    pub(super) lazy_eq_marks: Vec<usize>,
}

/// On-demand justification stored for a lazily propagated EUF equality atom
/// (Nieuwenhuis & Oliveras, RTA 2005; issue #146).
#[derive(Debug, Clone)]
pub(super) enum LazyEqJustification {
    /// `a` and `b` are equal in the EUF proof forest.
    Equal { a: u32, b: u32 },
    /// `a` and `b` are separated by the captured disequality (`a == side_a`,
    /// `b == side_b`, and `diseq_reason` asserts `side_a != side_b`).
    Diseq {
        a: u32,
        b: u32,
        side_a: u32,
        side_b: u32,
        diseq_reason: TermId,
    },
    /// `a` and `b` belong to classes carrying distinct ground value witnesses
    /// (`a == wa` and `b == wb`, with `value(wa) != value(wb)`).
    ValueApart { a: u32, wa: u32, b: u32, wb: u32 },
    /// Pre-materialized antecedents captured before `euf.reset()` inside
    /// `resync_theory_state` so live explanations survive a mid-search reset.
    Materialized(smallvec::SmallVec<[Lit; 8]>),
}

/// Event-driven occurrence index for [`super::TheoryManager::derive_arith_bound_propagations`]
/// (issue #149): maps each arithmetic term to the undecided inequality atoms
/// mentioning it so each call visits only the atoms of variables whose bounds
/// actually changed, in the original `var_to_parsed_arith` iteration order.
pub(super) struct ArithBoundPropIndex<'a> {
    /// Non-`eq_placeholder` arithmetic atoms in `var_to_parsed_arith` iteration
    /// order. Dense index `i` identifies atom `i` across `occ`, `atom_ver`, and
    /// `seen_gen`.
    pub(super) atoms: Vec<(Var, &'a ParsedArithConstraint)>,
    /// Occurrence lists: arithmetic `TermId` → dense atom indices mentioning
    /// that term.  Decided atoms (`assigned_pol_of.is_some()`, monotonic within
    /// a `TheoryManager`) are lazily `swap_remove`d when visited.
    pub(super) occ: FxHashMap<TermId, Vec<u32>>,
    /// Per-atom memoized `ArithSolver::expr_bound_version` (`None` until first
    /// evaluated or after a full theory resync).  Direct-indexed by atom index
    /// (zero hash probes).
    pub(super) atom_ver: Vec<Option<u64>>,
    /// Monotonic cursor: every atom below `first_undecided` already has
    /// `assigned_pol_of.is_some()`.
    pub(super) first_undecided: usize,
    /// Per-call deduplication stamps (generation-stamped, indexed by atom idx).
    pub(super) seen_gen: Vec<u32>,
    pub(super) seen_cur: u32,
    /// Reusable scratch buffer of dirty atom indices for the current call.
    pub(super) candidates: Vec<u32>,
    /// Reusable scratch buffer of drained dirty arithmetic `TermId`s.
    pub(super) dirty_terms: Vec<TermId>,
}

impl<'a> ArithBoundPropIndex<'a> {
    /// Build the occurrence index once from the frozen `var_to_parsed_arith` map.
    pub(super) fn build(var_to_parsed_arith: &'a FxHashMap<Var, ParsedArithConstraint>) -> Self {
        let mut atoms: Vec<(Var, &'a ParsedArithConstraint)> = Vec::new();
        let mut occ: FxHashMap<TermId, Vec<u32>> = FxHashMap::default();
        for (&var, parsed) in var_to_parsed_arith.iter() {
            if parsed.eq_placeholder {
                continue;
            }
            let idx = atoms.len() as u32;
            atoms.push((var, parsed));
            for &(term, _) in &parsed.terms {
                let list = occ.entry(term).or_default();
                if list.last() != Some(&idx) {
                    list.push(idx);
                }
            }
        }
        let n = atoms.len();
        Self {
            atoms,
            occ,
            atom_ver: vec![None; n],
            first_undecided: 0,
            seen_gen: vec![0; n],
            seen_cur: 0,
            candidates: Vec::new(),
            dirty_terms: Vec::new(),
        }
    }
}

impl ScopeMemos {
    /// Empty, with one scope marker each – the values the flat manager
    /// always started with.
    pub(super) fn new() -> Self {
        Self {
            level_stack: vec![0],
            processed_lit_trail: Vec::new(),
            processed_lit_marks: vec![0],
            processed_lits: FxHashSet::default(),
            processed_count: 0,
            asserted_arith_eqs: FxHashSet::default(),
            asserted_arith_eq_trail: Vec::new(),
            asserted_arith_eq_marks: vec![0],
            lazy_eq_reasons: Vec::new(),
            lazy_eq_trail: Vec::new(),
            lazy_eq_marks: vec![0],
        }
    }
}
