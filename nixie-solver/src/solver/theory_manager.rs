//! Theory manager that bridges the SAT solver with theory solvers

use crate::prelude::*;
use nixie_core::ast::{RoundingMode, TermId, TermKind, TermManager};
use nixie_sat::{Lit, TheoryCallback, TheoryCheckResult, Var};
use nixie_theories::arithmetic::ArithSolver;
use nixie_theories::bv::BvSolver;
use nixie_theories::euf::EufSolver;
use nixie_theories::{EqualityNotification, Theory};
use num_rational::Rational64;
use num_traits::ToPrimitive;
use smallvec::SmallVec;

use super::theory_bv_encode::debug_verify_bv_circuits;
use super::types::{
    ArithConstraintType, Constraint, ParsedArithConstraint, Polarity, Statistics, TheoryMode,
};
use registry::TheoryRegistry;

/// `NIXIE_NO_RESTART_RESYNC` – opts out of the restart theory rebuild
/// (`TheoryManager::on_backtrack`'s root-level `resync_theory_state`; an A/B
/// and emergency switch). Read once per process: the probe site is every
/// backtrack to level 0, i.e. every restart.
/// `NIXIE_APROP_CENSUS` – read-only yield census for the z3-shaped LP bound
/// propagation (see `ArithSolver::debug_implied_atom_polarities`): at every
/// FEASIBLE arithmetic final check, one stderr line with the atom polarities
/// the current bound store forces and whether each is already assigned that
/// way. Read once per process.
#[cfg(feature = "std")]
fn aprop_census_enabled() -> bool {
    use std::sync::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| crate::env::get("NIXIE_APROP_CENSUS").is_ok())
}

/// Census event counters (see `aprop_census_enabled`): where the
/// arithmetic search's conflicts come from and how often a FEASIBLE final
/// check is reached at all. `0` final-check entries, `1` feasible arithmetic
/// checks, `2` arithmetic conflicts at final check, `3` crossed-bound
/// conflicts at assertion time. One summary line per 2 000th event.
#[cfg(feature = "std")]
fn aprop_tick(event: usize) {
    thread_local! {
        // stateless: diagnostic counters of the theory manager's checks.
        static COUNTS: std::cell::RefCell<[u64; 4]> =
            const { std::cell::RefCell::new([0; 4]) };
    }
    COUNTS.with(|c| {
        let mut c = c.borrow_mut();
        c[event] += 1;
        if c[event].is_multiple_of(2000) {
            tracing::debug!(
                "[aprop-tick] final_checks={} arith_feasible={} arith_conflicts={} assert_bound_conflicts={}",
                c[0], c[1], c[2], c[3]
            );
        }
    });
}

/// `NIXIE_APROP_ROW=1` – study arm: the row-driven atom propagation
/// (`TheoryManager::arith_row_propagations`; z3
/// `propagate_bounds_with_lp_solver`'s bound half) after every arithmetic
/// atom assertion. Default off: bit-identical to the unarmed search. Read
/// once per process.
#[cfg(feature = "std")]
fn aprop_row_enabled() -> bool {
    use std::sync::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| crate::env::get("NIXIE_APROP_ROW").is_ok_and(|v| v == "1"))
}

/// `NIXIE_APROP_ROW_VERIFY=1` – re-prove every row-driven propagation with
/// the LP (`ArithSolver::verify_implied`) before it is learned; an
/// unjustified one is dropped and reported. A different trajectory from the
/// un-oracled arm (the probe's pivots persist). Read once per process.
/// `NIXIE_APROP_ROW_VERIFY` level: `0` off, `1` the LP oracle, `2` an
/// SMT-LIB dump of the first propagation clauses for an external z3 check
/// (antecedents asserted with their assigned polarity, the forced literal
/// negated – `sat` from the checker is an invalid clause), `3` both. The dump
/// covers `NIXIE_APROP_ROW_DUMP_N` clauses (default 500).
#[cfg(feature = "std")]
fn aprop_row_verify_level() -> u8 {
    use std::sync::OnceLock;
    static FLAG: OnceLock<u8> = OnceLock::new();
    *FLAG.get_or_init(
        || match crate::env::get("NIXIE_APROP_ROW_VERIFY").as_deref() {
            Ok("3") => 3,
            Ok("2") => 2,
            Ok("1") | Ok("on") | Ok("true") => 1,
            _ => 0,
        },
    )
}

/// `NIXIE_THEORY_CONFLICT_DUMP` – set to a clause cap (e.g. `50000`) to dump
/// every theory conflict's antecedents for an external z3 check (see
/// `TheoryManager::dump_theory_conflict`). Read once per process.
#[cfg(feature = "std")]
fn theory_conflict_dump_limit() -> Option<u32> {
    use std::sync::OnceLock;
    static FLAG: OnceLock<Option<u32>> = OnceLock::new();
    *FLAG.get_or_init(|| {
        crate::env::get("NIXIE_THEORY_CONFLICT_DUMP")
            .ok()
            .and_then(|v| v.parse().ok())
    })
}

#[cfg(feature = "std")]
fn theory_conflict_dump_enabled() -> bool {
    theory_conflict_dump_limit().is_some()
}

/// Diagnostic: a propagation was dropped because an antecedent bound
/// outlived its asserting atom (`NIXIE_APROP_ROW` arm). Counted and reported
/// on the first occurrence and every 1000th; a non-zero count is a scope
/// bug elsewhere.
#[cfg(feature = "std")]
fn aprop_row_note_stale(stale: &TermId) {
    thread_local! {
        // stateless: a diagnostic counter of feasible arithmetic checks.
        static N: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    }
    N.with(|n| {
        n.set(n.get() + 1);
        if n.get() == 1 || n.get().is_multiple_of(1000) {
            tracing::debug!(
                "[aprop-row] stale antecedent dropped (count {}), e.g. {stale:?}",
                n.get()
            );
        }
    });
}

fn restart_resync_disabled() -> bool {
    use crate::prelude::OnceLock;
    static FLAG: OnceLock<bool> = OnceLock::new();
    *FLAG.get_or_init(|| crate::env::get("NIXIE_NO_RESTART_RESYNC").is_ok())
}

/// Incremental arithmetic bound-propagation mode, set from `NIXIE_BOUND_PROP`
/// (read once and cached).  The z3 `:arith-bound-prop` analogue – see
/// [`TheoryManager::derive_arith_bound_propagations`].
///
/// **Default-on for QF_UFIDL** (validated net-positive: closes the vhard
/// family, +1 on the differential suite).  The mode only takes effect where
/// the `is_dl_family` (QF_UFIDL) gate and the matching `set_branching_vsids`
/// gate fire, so non-QF_UFIDL logics are unaffected by the default.
///
/// * unset (default) – `Tighten` (on; the recommended mode for QF_UFIDL).
/// * `"0"` / `"off"` / `"false"` – `Off` (escape hatch: disables even for
///   QF_UFIDL).
/// * `"tight"` – `Tighten` (explicit; same as default).
/// * any other non-empty value (e.g. `"1"`, `"on"`) – `Direct` (cheaper;
///   catches only the first propagation level).
#[cfg(feature = "std")]
pub(crate) fn arith_bound_prop_mode() -> BoundPropMode {
    use std::sync::OnceLock;
    static FLAG: OnceLock<BoundPropMode> = OnceLock::new();
    *FLAG.get_or_init(|| {
        match crate::env::get("NIXIE_BOUND_PROP") {
            Ok(v)
                if v.eq_ignore_ascii_case("off") || v == "0" || v.eq_ignore_ascii_case("false") =>
            {
                BoundPropMode::Off
            }
            Ok(v) if v.eq_ignore_ascii_case("tight") => BoundPropMode::Tighten,
            Ok(v) if !v.is_empty() => BoundPropMode::Direct,
            _ => BoundPropMode::Tighten, // default-on
        }
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum BoundPropMode {
    Off,
    Direct,
    Tighten,
}

mod array_numeric_partition;
mod pin_propagation;
// The `impl TheoryManager` halves, split out so this file holds the struct
// and its construction only (issue #64).
mod combine;
mod conflict;
mod congruence;
mod constraints;
mod scope;

mod boolean_bridge;
mod bv_bridge;
mod bv_budget;
mod conflict_clause;
#[cfg(debug_assertions)]
mod debug_scan;
mod derived_reasons;
mod euf_propagate;
mod registry;
pub(crate) use derived_reasons::DerivedReasons;
use pin_propagation::PinAtom;

/// One entry of the theory manager's own deduplicated assignment trail.
///
/// The SAT core drives theory state incrementally through `on_assignment` /
/// `on_new_level` / `on_backtrack`, but its conflict analysis can (on some
/// formulas) compute a wrong backtrack level and *overwrite* a variable's
/// assignment in place – flipping a decision literal's polarity without ever
/// popping the theory scope that recorded the old polarity.  The incremental
/// EUF / arith / BV solvers only support level-scoped `pop`, not point removal
/// of a single mid-level assertion, so a flipped literal would otherwise leave
/// the theory state permanently reflecting the stale polarity and manufacture a
/// spurious conflict (observed as a wrong top-level UNSAT on satisfiable
/// disjunctive LIA chains).  We therefore shadow every theory-relevant
/// assignment here, keyed so a flip is detected in O(1), and rebuild theory
/// state from the corrected trail when one occurs.
#[derive(Debug, Clone, Copy)]
struct TrailAtom {
    /// The SAT variable that was assigned.
    var: Var,
    /// `true` when the atom was assigned true, `false` when assigned false.
    is_positive: bool,
    /// The SAT decision level at which the assignment currently holds.
    level: u32,
}

/// One difference-logic atom extracted from the arithmetic vocabulary.
pub(crate) struct DlAtom {
    var: Var,
    x: TermId,
    y: TermId,
    c: Rational64,
    is_eq: bool,
    ctype: ArithConstraintType,
}

/// A dense-core feeding plan for one DL atom at one polarity: the atom's
/// watch orientation (its TRUE-polarity integer reading `t − s ≤ k`) and the
/// edges to assert for the polarity being fed.
pub(crate) struct DenseFeed {
    /// Watch edge source (the subtrahend of `t − s ≤ k`).
    watch_s: TermId,
    /// Watch edge target (the minuend).
    watch_t: TermId,
    /// Watch bound `k` (already integer-tightened for strict atoms).
    watch_k: i64,
    /// Whether the atom is an equality.
    is_eq: bool,
    /// `(src, dst, weight)` edges to assert at the fed polarity.
    edges: Vec<(TermId, TermId, i64)>,
}

/// The TRUE-polarity integer watch of a difference atom, shared by the
/// assignment-time feed ([`DenseFeed`]) and the eager pre-search interning
/// ([`TheoryManager::intern_pure_dl_atoms`]): reading `t − s ≤ k`.
pub(crate) struct DlWatch {
    watch_s: TermId,
    watch_t: TermId,
    watch_k: i64,
    is_eq: bool,
}
/// Parsed arithmetic atom considered for SAT-level bound propagation.
type ArithPropCandidate = (Var, Vec<(TermId, Rational64)>, Rational64, bool, bool);

/// Outcome of feeding one arithmetic atom to the difference-logic engines.
/// `Consistent` means the atom was exactly representable as DL and the
/// updated graph/closure has no negative cycle; it is therefore safe to
/// defer the more expensive simplex feasibility pass until a non-DL atom or
/// final check.  `Propagated` additionally carries closure-derived theory
/// propagations from the dense core (Z3 `propagate_using_cell`).
pub(crate) enum DlPrimaryResult {
    /// The atom is outside the exact difference-logic fragment.
    NotApplicable,
    /// The atom was added and the complete incremental DL check accepted it.
    Consistent,
    /// Adding the atom produced a justified negative-cycle conflict.
    Conflict(TheoryCheckResult),
    /// The atom was added; the dense core derived new implied atoms.
    Propagated(Vec<(Lit, SmallVec<[Lit; 8]>)>),
}

/// Feed a DL atom using the INCREMENTAL add+check API (`add_*_check`, seeded
/// SPFA – O(affected) per edge), returning a conflict if the edge creates a
/// negative cycle.  This is the cheap DL-primary path (vs the on-demand
/// rebuild which was 97% of theory time).
fn feed_dl_atom_inc(
    dl: &mut nixie_theories::DiffLogicSolver,
    dla: &DlAtom,
    pol: bool,
    origin: TermId,
) -> nixie_theories::DiffLogicResult {
    use ArithConstraintType::*;
    use nixie_theories::DiffLogicResult;
    let (x, y, c) = (dla.x, dla.y, dla.c);
    if dla.is_eq {
        if pol {
            // x - y = c  <=>  two edges; the second may complete a cycle.
            if let r @ DiffLogicResult::Conflict(_) = dl.add_leq_check(x, y, c, origin) {
                return r;
            }
            return dl.add_leq_check(y, x, -c, origin);
        }
        return DiffLogicResult::Ok; // disequality: not representable
    }
    match (dla.ctype, pol) {
        (Le, true) => dl.add_leq_check(x, y, c, origin),
        (Lt, true) => dl.add_lt_check(x, y, c, origin),
        (Ge, true) => dl.add_leq_check(y, x, -c, origin),
        (Gt, true) => dl.add_lt_check(y, x, -c, origin),
        (Le, false) => dl.add_lt_check(y, x, -c, origin),
        (Lt, false) => dl.add_leq_check(y, x, -c, origin),
        (Ge, false) => dl.add_lt_check(x, y, c, origin),
        (Gt, false) => dl.add_leq_check(x, y, c, origin),
    }
}

/// True iff `t` is a plain numeric leaf (Var/IntConst/RealConst).  Difference
/// logic is complete only over plain numeric variables; compound/UF terms are
/// excluded so DL propagations never steer the search across a theory boundary
/// the DL fragment cannot model (defect 3).
fn is_plain_numeric_term(td: &nixie_core::ast::Term) -> bool {
    matches!(
        td.kind,
        TermKind::Var(_) | TermKind::IntConst(_) | TermKind::RealConst(_)
    )
}

/// Numeric value of a bare constant term (`IntConst`/`RealConst`), else `None`.
/// Used by the DL-primary path to fold constants out of an atom's linear form.
fn direct_const_value(manager: &nixie_core::ast::TermManager, t: TermId) -> Option<Rational64> {
    let td = manager.get(t)?;
    match &td.kind {
        TermKind::IntConst(n) => n.to_i64().map(Rational64::from_integer),
        TermKind::RealConst(r) => Some(Rational64::new(*r.numer(), *r.denom())),
        _ => None,
    }
}

/// If `(= lhs rhs)` is a GENUINE `term = constant` equality – `rhs` a numeric
/// constant and `lhs` a non-constant Int/Real-sorted term (a plain variable,
/// an uninterpreted-function application like `(Succ 0)`, an array select, an
/// `ite`, … – anything the linear parser treats as ONE opaque arithmetic
/// variable) – return the constant's value.  Such a bound is a direct,
/// unconditional consequence of the single asserted equality, so its
/// single-atom reason is sufficient and the cheap derived-reason propagator
/// stays sound.  Equalities whose `rhs` is itself a term (e.g. `(= a b)`, or
/// a term whose linear parse folded to a constant) record no bound – their
/// real justification may be an EUF/tableau chain the prop tracker cannot
/// summarize.
fn genuine_fixed_var(lhs: TermId, rhs: TermId, manager: &TermManager) -> Option<Rational64> {
    let rhs_td = manager.get(rhs)?;
    let value = match &rhs_td.kind {
        TermKind::IntConst(n) => Rational64::from_integer(n.to_i64()?),
        TermKind::RealConst(r) => *r,
        _ => return None, // rhs is not a numeric constant
    };
    let lhs_td = manager.get(lhs)?;
    // lhs must be a non-constant arithmetic term (so the equality pins one
    // opaque arithmetic variable to `value`).
    if matches!(
        lhs_td.kind,
        TermKind::IntConst(_) | TermKind::RealConst(_) | TermKind::BitVecConst { .. }
    ) {
        return None;
    }
    let sort = manager.sorts.get(lhs_td.sort)?;
    if !sort.is_int() && !sort.is_real() {
        return None;
    }
    Some(value)
}

/// One pending application of an iterative EUF interning walk
/// ([`TheoryManager::intern_term_deep`] and
/// [`TheoryManager::intern_term_for_congruence`]).
///
/// The frame owns the application's operand list and the EUF nodes of the
/// operands already interned, so the walk never needs the native call stack
/// and never needs to re-borrow a half-finished parent.
struct InternFrame {
    /// The application term whose operands are being interned.
    term: TermId,
    /// EUF function symbol of the application (`SELECT_FUNC_ID` for `select`).
    func_id: u32,
    /// The application's operands, in order.
    operands: SmallVec<[TermId; 4]>,
    /// Index of the next operand to descend into.
    next: usize,
    /// EUF nodes of the operands interned so far, in order.
    nodes: SmallVec<[u32; 4]>,
}

/// Theory manager that bridges the SAT solver with theory solvers
pub(crate) struct TheoryManager<'a> {
    /// Reference to the term manager
    manager: &'a TermManager,
    /// Every theory this manager drives, behind the one theory-solver trait
    /// (`nixie_theories::Theory`; see [`registry`]). The four built-in slots
    /// are the EUF, arithmetic, bit-vector and difference-logic solvers the
    /// combination is written against, reachable by concrete type through
    /// `self.theories.euf()` and kin; a theory registered through the trait
    /// alone takes part in the scope push/pop, the reset and the generic
    /// final check without any other line of this file changing.
    theories: TheoryRegistry<'a>,
    /// Bitvector terms (for identifying BV variables)
    bv_terms: &'a FxHashSet<TermId>,
    /// Mapping from SAT variables to constraints
    var_to_constraint: &'a FxHashMap<Var, Constraint>,
    /// Mapping from SAT variables to parsed arithmetic constraints
    var_to_parsed_arith: &'a FxHashMap<Var, ParsedArithConstraint>,
    /// The solver's `reason term → atom var` cache over that table (`reason_to_var`).
    aprop_reason_to_var: &'a core::cell::RefCell<(usize, FxHashMap<TermId, Var>)>,
    /// Mapping from terms to SAT variables (for conflict clause generation)
    term_to_var: &'a FxHashMap<TermId, Var>,
    /// Reverse mapping from SAT variables to terms (for EUF merge reasons)
    var_to_term: &'a Vec<TermId>,
    /// `const TermId -> proxy TermId` map from `purify_numeric_uf_args`.  Because
    /// that pass uses a *global* substitute, a constant abstracted out of one
    /// UF application is replaced *everywhere* – including in arithmetic like
    /// `(+ x 1)` -> `(+ x __nixie_numarg)`, which destroys difference-logic
    /// shape.  Inverting this map lets the DL-primary path fold those proxies
    /// back into the atom's constant, restoring DL shape.
    numarg_proxies: &'a FxHashMap<TermId, TermId>,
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
    zero_term: TermId,
    /// Fresh `ite`-result constants (`__nixie_ite_*`) axiomatized against
    /// constants (z3-style triangle).  Used by `final_check` to theory-propagate
    /// the `le`/`ge` atoms deterministically when arithmetic fixes such a term
    /// to a constant, so the equality is shared to EUF without CDCL search and
    /// without fragile model-based merging.
    ite_result_terms: &'a FxHashSet<TermId>,
    /// `(ite-result term, constant value) → (le_var, ge_var)` for the z3-style
    /// triangle axioms added at encode time.  Built once in [`new`] by scanning
    /// `var_to_constraint`; used by `final_check` to theory-propagate the `le`/
    /// `ge` atoms when arithmetic fixes an ite-result to a constant.
    ite_const_axioms: FxHashMap<(TermId, i64), (Var, Var)>,
    /// Current decision level stack for backtracking
    level_stack: Vec<usize>,
    /// EUF-derived equalities already asserted into the arithmetic tableau
    /// at the *current* theory scope.
    ///
    /// [`Self::propagate_euf_equalities_to_arith`] re-runs on every Nelson-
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
    asserted_arith_eqs: FxHashSet<(TermId, TermId)>,
    /// Constraint literals already processed at the *current* theory scope.
    ///
    /// [`Self::process_constraint`] applies each asserted literal to every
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
    processed_lit_trail: Vec<(Var, bool)>,
    /// Scope markers into `processed_lit_trail`, parallel to `level_stack`.
    processed_lit_marks: Vec<usize>,
    /// O(1) membership mirror of `processed_lit_trail`.
    processed_lits: FxHashSet<(Var, bool)>,
    /// Insertion-ordered trail backing `asserted_arith_eqs`; entry `i` is
    /// the scope marker (number of live pairs) when the trail had `i`
    /// entries at `push_theory_scope` time.
    asserted_arith_eq_trail: Vec<(TermId, TermId)>,
    /// Scope markers into `asserted_arith_eq_trail`, parallel to
    /// `level_stack`.
    asserted_arith_eq_marks: Vec<usize>,
    /// Number of processed assignments
    processed_count: usize,
    /// Theory checking mode
    theory_mode: TheoryMode,
    /// Pending equality notifications for Nelson-Oppen
    pending_equalities: Vec<EqualityNotification>,
    /// Processed equalities (to avoid duplicates)
    processed_equalities: FxHashMap<(TermId, TermId), bool>,
    /// Reference to solver statistics (for tracking)
    statistics: &'a mut Statistics,
    /// Maximum conflicts allowed (0 = unlimited)
    max_conflicts: u64,
    /// Whether the problem's logic is a family where the derived-reason
    /// bound propagator is armed.  Originally the difference-logic family
    /// only (QF_UFIDL; tracker bounds are single-atom consequences there, so
    /// reasons were complete by construction).  `derive_expr_bound_reasons`
    /// now contributes each bound's FULL antecedent set on the simplex
    /// fallback too (`all_reasons()`, the slice6-audited collection), so a
    /// future widening has sound reasons to build on.  **The 2026-11-12
    /// QF_IDL/QF_LIA widening attempt was REVERTED**: it flipped two
    /// convert-family instances to false `unsat` (z3 and the pre-widening
    /// binary both `sat`), and the `NIXIE_APROP_VERIFY` oracle (a scoped LP
    /// probe at push time) caught 198 invalid clauses on one instance -
    /// including single-reason one-term clauses the live rows cannot
    /// explain.  The hole is in the VALUE derivation's inputs on dense
    /// logics (conditional state read as global - ite-column pins and
    /// friends), not in reason collection.  Do not re-widen without first
    /// making the verify oracle run clean on the target family.  Two real
    /// defects found so far: the i64-wrapping accumulation (fixed below in
    /// `checked_scale_add`) and a remaining multi-term shape involving
    /// derived/transitive bounds (pinned vars with distinct per-side
    /// reasons; the `NIXIE_APROP_VERIFY=2` SMT reconstruction narrows each
    /// case - 50 of 229 flagged clauses on convert-1552 are genuinely
    /// invalid after the overflow fix).
    is_dl_family: bool,
    /// Whether the problem's logic is exactly `QF_BV`: no UF or array
    /// symbols can appear, so BV-sorted equality atoms have no congruence
    /// to maintain – their bit-blast comparators decide them completely,
    /// and the EUF interning+merge on assignment is redundant (the QF_BV
    /// scan measured the congruence walk at 62 % of the asp class's
    /// runtime).  Sliced to the declared logic string only: mixed or
    /// missing-logic inputs keep the full EUF treatment.
    bv_pure: bool,
    /// Whether the LP bound-propagation CHANNEL is armed for this logic
    /// (`is_dl_family` historically gated BOTH this channel and the
    /// tentative arrangement round; they widen independently – the
    /// arrangement round has its own shape coverage prerequisites, so a
    /// channel widening must not silently enable it).
    bound_prop_armed: bool,
    /// Issue #50: whether a problem carries set or bag terms, whose
    /// extensionality witnesses are integer element variables with
    /// equality-to-numeral and order atoms (the arithmetic search's
    /// "final-check storm" shape); the fixed-variable propagations are
    /// armed for them, as they are for QF_UFIDL's finite-domain variables.
    set_element_propagation: bool,
    /// The atoms a pin of `x` decides, by `x` – every `(= x c)` and every
    /// one-variable order atom `coef·x ◦ k` – built on first use, for the
    /// pin propagation of issue #50 ([`PinAtom`]).
    pin_index: Option<FxHashMap<TermId, SmallVec<[PinAtom; 4]>>>,
    /// A large-`distinct` injective-map encoding is live (borrowed from the
    /// `Solver`).  Gates the co-located care-split proposals in
    /// [`Self::nelson_oppen_combine`]: without an injective encoding in the
    /// clause set, co-located-but-unmerged UF arguments are none of this
    /// round's business, and proposing splits for them would perturb input
    /// families whose search the tentative-arrangement rounds were gated
    /// away from for cause (see `arrange_model_equal_pairs`'s DL-family
    /// gate and the wisas note there).
    has_injective_distinct: bool,
    has_array_ops: bool,
    /// `(result term, arguments)` of the live injective-map `distinct`
    /// encodings (borrowed from the `Solver`).  The co-located proposal
    /// block consults the *result literals*: separation is the encoding's
    /// business only in models where a `distinct` term is actually TRUE –
    /// a negated `distinct` collides its arguments by design, and
    /// proposing splits for it manufactures phantom work (measured: a
    /// bare ¬distinct over 33 free Int variables burned ~2500 final-check
    /// arith refutations fighting its own witness before this gate).
    injective_specs: &'a [(TermId, Vec<TermId>)],
    /// Pairs already proposed as co-located care splits by this manager
    /// (dedup across the final checks of one search; cross-round dedup is
    /// `Solver::colocated_split_done`).
    colocated_split_proposed: FxHashSet<(TermId, TermId)>,
    /// Co-located but e-graph-apart interface pairs proposed this search,
    /// drained by `Solver::refine_colocated_splits` (the *soft* refinement:
    /// trichotomy clauses added in-place, no from-scratch rebuild).  Kept
    /// separate from `arrangement_splits` so the DL-family tentative-
    /// arrangement channel is untouched.
    colocated_split_pairs: Vec<(TermId, TermId)>,
    /// Pairs whose tentative arrangement merge was refuted during the last
    /// [`Self::model_based_combination`] round (`C ⊢ x ≠ y` for then-true
    /// facts C).  Drained by `Solver::refine_arrangement_splits`, which
    /// internalizes `(= x y)` atoms for them so the next search can *decide*
    /// the arrangement (the refutation itself lives on search facts, so no
    /// clause can be asserted – only the branching dimension is added).
    arrangement_splits: Vec<(TermId, TermId)>,
    /// Pure integer difference logic end-to-end: every arithmetic atom is
    /// difference-shaped (Z3's structural `is_in_diff_logic(st)` gate, see
    /// `solver::static_features`) and integer-sorted without UF.  While this
    /// holds, the dense DL core is the ONLY arithmetic engine – atoms are not
    /// duplicated into the simplex tableau (Z3's `setup_QF_IDL` installs
    /// `theory_dense_diff_logic` in exactly this shape).  The first atom the
    /// DL engines reject (`NotApplicable`) breaks purity and replays every
    /// live arith assignment into the simplex, restoring the general path.
    dl_pure: bool,
    /// Whether the sparse difference engine may feed at all: the declared
    /// logic is a difference-logic family the dense core does not cover
    /// (QF_RDL / QF_UFIDL), or the pure integer route is still active.
    sparse_dl: bool,
    /// Canonical EUF node for each distinct integer constant value.
    ///
    /// Maps an integer literal value (i64) to the canonical EUF node that
    /// represents it.  When a new `IntConst(v)` term is first encountered for a
    /// value `v`, we create its EUF node, assert pairwise disequalities against
    /// every canonical node of a different value, and record it here.
    ///
    /// If the same value `v` appears again (e.g., as a fresh TermId created
    /// during MBQI instantiation), we merge the new node with the existing
    /// canonical node rather than appending another entry.  This keeps the
    /// number of distinct entries – and therefore the number of pairwise
    /// disequality edges – bounded by the number of *distinct* integer literal
    /// values in the original formula, not by the total number of term IDs
    /// created across all MBQI iterations (which grows without bound).
    /// Canonical EUF nodes for distinct bit-vector constant *values*, keyed by
    /// `(value, width)`.  Mirrors `interned_int_constants` but for the BV theory:
    /// EUF has no notion that `#x00 != #x01`, so without explicit disequality
    /// edges a congruence chain merging `g(a)` (= `#x00`) with `g(b)` (= `#x01`)
    /// when `a = b` would not produce a conflict.  We track one canonical node
    /// per distinct `(value, width)` pair and assert pairwise disequalities
    /// between same-width constants, bounding the edge count by the number of
    /// distinct BV literals in the formula.
    ///
    /// The value half of the key is the constant's *full* little-endian limb
    /// sequence, not a `u64` digest of it.  Keying on the low 64 bits merged
    /// two genuinely different wide constants – `0` and `2^64` at width 128
    /// share those bits – into one EUF class, which turned a satisfiable
    /// `(distinct (g a) (g b))` into `unsat`.
    interned_bv_constants: FxHashMap<(SmallVec<[u64; 2]>, u32), u32>,
    /// One distinguished-value id per distinct string literal, so that every
    /// spelling of `"a"` shares an id and `"a"` can never merge with `"b"`.
    interned_string_constants: FxHashMap<String, u32>,
    /// Canonical EUF nodes for Boolean true and false values.
    /// Used to track Bool-valued function applications in EUF:
    /// when `f(x)` is assigned true by the SAT solver, we merge its EUF node
    /// with `bool_true_node`; when assigned false, with `bool_false_node`.
    /// A disequality `true != false` is asserted so that congruence closure
    /// detects conflicts (e.g., f(a)=true, f(b)=false, but a=b).
    bool_true_node: Option<u32>,
    bool_false_node: Option<u32>,
    /// Set to `true` when a genuine theory conflict was detected but suppressed
    /// because the conflict limit (`max_conflicts`) had been reached.  On
    /// exhaustion the manager returns `TheoryCheckResult::Sat` to make the SAT
    /// solver stop searching; that `Sat` is a resource signal, not a model.
    /// The owning `Solver` reads this flag after `solve_with_theory` and, when
    /// set, answers `Unknown` instead of trusting the `Sat` – so a dropped
    /// conflict never turns into a fabricated satisfiability result.
    resource_exhausted: bool,
    bv_atom_unmodelled: bool,
    bv_relevant: bool,
    bv_euf_undecided: bool,
    /// Worklist of not-yet-assigned arithmetic atoms, in
    /// `var_to_parsed_arith` iteration order (see
    /// `derive_arith_bound_propagations`): entries BORROW the map (same
    /// `'a` as the manager's map reference), so the loop body reads them
    /// with no per-atom lookups.  `None` until the first derive call: the
    /// borrowed map is frozen for the manager's lifetime (a shared borrow
    /// – Solver can only insert/remove between manager generations), so
    /// the list is built exactly once and then only shrinks:
    /// `assigned_pol_of` has ever-set semantics (the polarity maps are
    /// deliberately never pruned on backtrack), so an assigned atom is
    /// skipped forever and is compacted out here on first observation.
    /// The full-map rescan this replaces was 75.6% of a QF_UFIDL profile
    /// (vlsat3_f77; 2026-11-12 profile split of the standing 77% derive
    /// share).
    undecided_arith_atoms: Option<Vec<(&'a Var, &'a ParsedArithConstraint)>>,
    /// Per-atom memoization stamp for the derive pass: the atom's
    /// `ArithSolver::expr_bound_version` at its last derivation.  A repeat
    /// call with an unchanged stamp reproduces the identical derivation
    /// (pure function of the versioned bounds), so the atom is skipped
    /// outright – same propagations out, no re-derivation work.
    atom_derive_ver: FxHashMap<Var, u64>,
    boolean_encodings: Option<&'a FxHashMap<TermId, (Lit, Polarity)>>,
    bv_embedded_check_ceiling: u64,
    /// Set to `true` when a theory reported a conflict whose justification this
    /// manager could not account for, so that no conflict clause could be built
    /// (see [`Self::conflict_from_terms`]).
    ///
    /// Read like [`Self::resource_exhausted`], and for the same reason: the
    /// conflict was *dropped*, so a subsequent `Sat` rests on an assignment the
    /// theories may already have refuted and the owning `Solver` must answer
    /// `Unknown`.  An `Unsat` reached from other conflicts stays sound –
    /// dropping a lemma only ever removes refutations.
    ///
    /// This is a bug channel, not a resource one: every path that sets it is
    /// guarded by a `debug_assert!` that fails the build's tests first.  It
    /// exists so that the *release* build degrades to `Unknown` instead of
    /// emitting the empty clause, which claims an unconditional refutation.
    unjustified_conflict: bool,
    /// Set to `true` ONLY at the arith-abstention arm of the check cascade
    /// (the theory returned `Unknown`: its internal search gave up, e.g.
    /// item 96's branch-walk ray).  Unlike [`Self::resource_exhausted`],
    /// this names the CAUSE: an abstention taints only its own assignment –
    /// a later candidate whose own check verifies cleanly is legitimate –
    /// while a dropped conflict (the conflict-limit arms) is a suppressed
    /// refutation that must keep poisoning `Sat` for the instance's life.
    /// Read by the LIA branch-lemma channel (`Solver::refine_lia_branch_requests`)
    /// to decide whether a reset-and-re-solve round may clear the sticky
    /// flags: only a pure abstention may.
    abstention_exhausted: bool,
    /// Wall-clock deadline for this solve, derived from `timeout_ms`.  `None`
    /// means no timeout.  Checked in the theory callbacks so a single
    /// uninterruptible `solve_with_theory` call cannot run past the budget:
    /// once the deadline passes we set `resource_exhausted` and stop reporting
    /// conflicts, forcing the search to terminate; the owning `Solver` then
    /// answers `Unknown`.
    #[cfg(feature = "std")]
    deadline: Option<nixie_time::Instant>,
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
    assigned_pol_gen: Vec<u32>,
    assigned_pol_val: Vec<bool>,
    assigned_pol_cur: u32,
    /// Current SAT decision level, mirrored from `on_new_level` / `on_backtrack`.
    /// Used to stamp shadow-trail entries with the level they hold at.
    current_level: u32,
    /// Deduplicated shadow of every theory-relevant SAT assignment, in the
    /// order asserted.  Each variable appears at most once.  See [`TrailAtom`]
    /// for why this exists: it lets us detect an in-place polarity flip by the
    /// SAT core and rebuild theory state soundly rather than trust the stale
    /// incremental state.
    assignment_trail: Vec<TrailAtom>,
    /// Per-entry levels of `assignment_trail` in lockstep (same indices) –
    /// a parallel u32 array so `on_backtrack`'s "first entry above level"
    /// scan reads contiguous u32s instead of striding through 12-byte
    /// atoms.  Measured on the ASP class (duthen-50): 5.7G scan units per
    /// run made on_backtrack the top theory-layer block (17.7 %).
    assignment_trail_levels: Vec<u32>,
    /// Upper bound on the highest level in `assignment_trail` (raised on
    /// push/refresh, tightened to the prune target on backtrack) so the
    /// 38 % of backtracks with nothing above the target are O(1).
    assignment_trail_max_level: u32,
    /// Map from a theory variable to its index in `assignment_trail`, for O(1)
    /// flip detection.  Rebuilt whenever the trail is truncated on backtrack.
    ///
    /// Stored as a dense `Vec<u32>` indexed by `Var::index()` (sentinel
    /// `u32::MAX` = absent) rather than a `HashMap`: `on_assignment` fires per
    /// atom-assignment during SAT propagation and the per-access hashing was a
    /// measurable cost on QF_UF.  Grown lazily to cover the variable seen.
    trail_index: Vec<u32>,
    /// Decision level at which each entry of the polarity map currently
    /// holds, pruned on backtrack.  Unlike `assignment_trail` this is
    /// maintained in *both* eager and lazy theory modes, because it backs
    /// [`Self::full_assignment_conflict_clause`] – the sound fallback used
    /// when a theory reason cannot be justified.
    ///
    /// Dense `Vec<u32>` indexed by `Var::index()` storing `level + 1` (so `0`
    /// means "unassigned"): same rationale as [`Self::trail_index`].  Pruned
    /// on backtrack by walking only the shadow-trail entries above the
    /// rollback level (its key set is exactly the set of trail vars), which is
    /// O(pruned) instead of a full `HashMap::retain`.
    assigned_level: Vec<u32>,
    /// Reason terms that are theory *tautologies*: facts the theory layer
    /// injects itself, true in every model and justified by no literal.
    ///
    /// The interned-constant machinery asserts `10 ≠ 20`, `#x00 ≠ #x01` and
    /// `true ≠ false`, and merges two term ids that denote the same constant.
    /// Those assertions carry the constant's own term id as their reason, and
    /// that term id has no SAT variable.  Registering them here is what lets
    /// [`Self::terms_to_conflict_clause`] tell "correctly contributes nothing
    /// to the clause" apart from "justification silently lost".
    tautological_reasons: FxHashSet<TermId>,
    /// Numeric constants to pin into arithmetic as interface terms each
    /// combine round – un-purified functions' arguments and `select`/`store`
    /// indices alike; see the Solver field of the same name for why these
    /// exist and why the pin is re-asserted here.
    interface_const_pins: &'a FxHashMap<TermId, num_rational::Rational64>,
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
    derived_reasons: &'a mut DerivedReasons,
    /// Incremental array-theory index (Stage 5).  Solver-owned, so it persists
    /// across the per-round `TheoryManager` rebuilds; the event-driven stages
    /// query it to react to reads/writes during search.
    array_theory: &'a mut super::array_theory::ArrayTheory,
    euf_eq_atoms: Vec<(Var, TermId, TermId, bool)>,
    euf_bool_atoms: Vec<(Var, TermId)>,
    eager_interned: bool,
    /// Whether e-graph watches were registered for the equality atoms (the
    /// watch-based successor of the old `euf_eq_atoms.len() <= 6000` rescan
    /// gate: above that size, equality-atom propagation is disabled).
    eq_atom_watches: bool,
}

impl<'a> TheoryManager<'a> {
    pub(crate) fn new(
        manager: &'a TermManager,
        euf: &'a mut EufSolver,
        arith: &'a mut ArithSolver,
        bv: &'a mut BvSolver,
        diff: &'a mut nixie_theories::DiffLogicSolver,
        registered_theories: &'a mut Vec<Box<dyn nixie_theories::Theory>>,
        array_theory: &'a mut super::array_theory::ArrayTheory,
        bv_terms: &'a FxHashSet<TermId>,
        var_to_constraint: &'a FxHashMap<Var, Constraint>,
        var_to_parsed_arith: &'a FxHashMap<Var, ParsedArithConstraint>,
        aprop_reason_to_var: &'a core::cell::RefCell<(usize, FxHashMap<TermId, Var>)>,
        term_to_var: &'a FxHashMap<TermId, Var>,
        var_to_term: &'a Vec<TermId>,
        numarg_proxies: &'a FxHashMap<TermId, TermId>,
        interface_const_pins: &'a FxHashMap<TermId, num_rational::Rational64>,
        zero_term: TermId,
        ite_result_terms: &'a FxHashSet<TermId>,
        derived_reasons: &'a mut DerivedReasons,
        theory_mode: TheoryMode,
        statistics: &'a mut Statistics,
        max_conflicts: u64,
        _max_decisions: u64,
        max_bv_embedded_checks: u64,
        _has_bv_arith_ops: bool,
        has_array_ops: bool,
        boolean_encodings: Option<&'a FxHashMap<TermId, (Lit, Polarity)>>,
        deadline: Option<nixie_time::Instant>,
        logic: Option<&str>,
        pure_dl: bool,
        sparse_dl: bool,
        has_injective_distinct: bool,
        injective_specs: &'a [(TermId, Vec<TermId>)],
        has_set_or_bag_terms: bool,
    ) -> Self {
        #[cfg(not(feature = "std"))]
        let _ = deadline;
        let bv_relevant = !bv_terms.is_empty()
            || bv.has_circuits()
            || var_to_constraint.values().any(|constraint| {
                let pair = match *constraint {
                    Constraint::Eq(a, b)
                    | Constraint::Lt(a, b)
                    | Constraint::Le(a, b)
                    | Constraint::Gt(a, b)
                    | Constraint::Ge(a, b) => [a, b],
                    Constraint::BoolApp(_) => return false,
                };
                pair.into_iter().any(|term| {
                    manager
                        .get(term)
                        .and_then(|term| manager.sorts.get(term.sort))
                        .is_some_and(|sort| sort.is_bitvec())
                })
            });
        let mut this = Self {
            has_injective_distinct,
            injective_specs,
            colocated_split_proposed: FxHashSet::default(),
            colocated_split_pairs: Vec::new(),
            manager,
            theories: TheoryRegistry::new(euf, arith, bv, diff, registered_theories),
            bv_terms,
            var_to_constraint,
            var_to_parsed_arith,
            aprop_reason_to_var,
            term_to_var,
            var_to_term,
            numarg_proxies,
            zero_term,
            ite_result_terms,
            derived_reasons,
            level_stack: vec![0],
            undecided_arith_atoms: None,
            atom_derive_ver: FxHashMap::default(),
            pin_index: None,
            asserted_arith_eqs: FxHashSet::default(),
            asserted_arith_eq_trail: Vec::new(),
            asserted_arith_eq_marks: vec![0],
            processed_lit_trail: Vec::new(),
            processed_lit_marks: vec![0],
            processed_lits: FxHashSet::default(),
            processed_count: 0,
            theory_mode,
            pending_equalities: Vec::new(),
            processed_equalities: FxHashMap::default(),
            statistics,
            max_conflicts,
            has_array_ops,
            arrangement_splits: Vec::new(),
            is_dl_family: logic
                .map(|l| matches!(l, "QF_UFIDL" | "UFIDL"))
                .unwrap_or(false),
            // QF_LIA measured 2026-11-13, twice: correctness-clean (oracle
            // 0/500 invalid) but NET NEGATIVE solve-rate both without
            // (45->41) and with (44->36) the row-driven conflict schedule
            // (NIXIE_ROWPROP: bofill conflict density 13->85 per 50k
            // decisions, yet the convert family collapses 6-solved->0).
            // The z3 gap here is architectural (integrated branching hints,
            // bound watches, threshold filtering), not a channel toggle -
            // closing this thread until a theory_arith-scale redesign.
            bound_prop_armed: logic
                .map(|l| matches!(l, "QF_UFIDL" | "UFIDL"))
                .unwrap_or(false),
            // A set or bag term means integer element witnesses with
            // equality-to-numeral and order atoms (issue #50): the same
            // finite-domain shape QF_UFIDL's variables have, and the same
            // propagations apply.  Measured on the QF_LIA family the channel
            // was net negative (see above); a set-free problem is untouched.
            set_element_propagation: has_set_or_bag_terms,
            bv_pure: logic.map(|l| l == "QF_BV").unwrap_or(false),
            dl_pure: pure_dl,
            sparse_dl: sparse_dl || pure_dl,
            interned_bv_constants: FxHashMap::default(),
            interned_string_constants: FxHashMap::default(),
            ite_const_axioms: Self::build_ite_const_axioms(
                var_to_constraint,
                ite_result_terms,
                manager,
            ),
            bool_true_node: None,
            bool_false_node: None,
            resource_exhausted: false,
            bv_atom_unmodelled: false,
            bv_relevant,
            bv_euf_undecided: false,
            boolean_encodings,
            bv_embedded_check_ceiling: bv_budget::effective_bv_embedded_check_ceiling(
                max_bv_embedded_checks,
            ),
            unjustified_conflict: false,
            abstention_exhausted: false,
            array_theory,
            #[cfg(feature = "std")]
            deadline,
            assigned_pol_gen: Vec::new(),
            assigned_pol_val: Vec::new(),
            assigned_pol_cur: 1,
            current_level: 0,
            assignment_trail: Vec::new(),
            assignment_trail_levels: Vec::new(),
            assignment_trail_max_level: 0,
            trail_index: Vec::new(),
            assigned_level: Vec::new(),
            tautological_reasons: FxHashSet::default(),
            interface_const_pins,
            euf_eq_atoms: var_to_constraint
                .iter()
                .filter_map(|(&v, c)| match c {
                    Constraint::Eq(l, r) => Some((v, *l, *r, true)),
                    _ => None,
                })
                .collect(),
            euf_bool_atoms: var_to_constraint
                .iter()
                .filter_map(|(&v, c)| match c {
                    Constraint::BoolApp(t) => Some((v, *t)),
                    _ => None,
                })
                .collect(),
            eager_interned: false,
            eq_atom_watches: false,
        };
        if this.unique_uf_func_count() <= 32 {
            this.intern_all_euf_terms();
            this.eager_interned = true;
        }
        // Register the watch-based equality-atom propagation index once all
        // endpoints are interned.  The cap mirrors the old rescan gate: past
        // it, propagation is off (search guidance only, never required for a
        // verdict).
        if this.eager_interned && this.euf_eq_atoms.len() <= 6000 {
            this.register_eq_atom_watches();
            this.eq_atom_watches = true;
        }
        // Every TheoryManager construction follows (or starts) a search round;
        // if the BV solver was reset for the round, re-blast its vocabulary at
        // the base scope before any scoped assertion happens (memo no-op when
        // the circuits are already there).
        this.blast_bv_vocabulary_at_base_scope();
        // Pure-DL route: intern every difference atom's watch into the active
        // difference engine BEFORE the search, so closure improvements can
        // propagate not-yet-assigned atoms (Z3 `internalize_atom` timing).
        // See [`Self::intern_pure_dl_atoms`].
        if this.dl_pure {
            this.intern_pure_dl_atoms();
        }
        this
    }

    /// Sentinel function ID used for array `select(array, index)` in EUF.
    ///
    /// `Spur::into_inner()` always returns a `NonZeroU32` (>= 1), so 0 is safe
    /// to use as a special, collision-free function ID for the built-in select
    /// operation.  By interning `select(a, i)` as `intern_app(term, SELECT_FUNC_ID,
    /// [a_node, i_node])`, the EUF congruence closure engine treats select like any
    /// other binary function application and will automatically derive
    /// `select(a, x) = select(a, y)` whenever `x = y` is merged.
    const SELECT_FUNC_ID: u32 = 0;

    /// Sentinel base for floating-point operation congruence: each
    /// `(fp-op, rounding-mode)` pair gets its own function symbol
    /// (`FP_FUNC_BASE + op_index * 5 + rm_index`), so EUF congruence derives
    /// `fp.op(rm, x, …) = fp.op(rm, y, …)` whenever the operand classes
    /// merge – e.g. `(= a b) → (= (fp.abs a) (fp.abs b))`, which z3 derives
    /// through its `fpa` theory and the opaque-leaf treatment could only
    /// decline.  The base sits far above the interner's per-script `Spur`
    /// range and the mapping is injective, so it cannot collide.
    const FP_FUNC_BASE: u32 = 1_000_000;
}

impl TheoryManager<'_> {}

impl TheoryManager<'_> {}

impl TheoryCallback for TheoryManager<'_> {
    /// A real theory is attached: inprocessing must skip its pure-literal pass
    /// (see `TheoryCallback::is_real_theory` in nixie-sat for the soundness
    /// argument).
    fn is_real_theory(&self) -> bool {
        true
    }

    /// Record a candidate theory lemma. Recordable atoms: `Eq` over
    /// non-Bool operands, and **Bool-sorted applications** `f(x…)` (a
    /// `(S…)->Bool` function's atom is the equality `f(x…) = true/false`, so
    /// congruence closure verifies it against the Boolean constants – the
    /// eq_diamond/NEQ family is built on them). Anything else (arithmetic
    /// comparisons, Boolean iff, unknown atoms) poisons the log: the gate
    /// then declines to use it (fail closed to the skeleton-only path).
    fn record_lemma(&mut self, clause: &[Lit]) {
        if clause.is_empty() {
            return;
        }
        let bool_sort = self.manager.sorts.bool_sort;
        let mut entry: Vec<(TermId, bool)> = Vec::with_capacity(clause.len());
        for &lit in clause {
            let Some(&term) = self.var_to_term.get(lit.var().index()) else {
                #[cfg(feature = "std")]
                if crate::env::get("NIXIE_CERT_DEBUG").is_ok() {
                    tracing::debug!(
                        "[lemma-poison] unassigned var {} in clause of {} literals",
                        lit.var().index(),
                        clause.len()
                    );
                }
                self.derived_reasons.lemma_log_poisoned = true;
                return;
            };
            let int_sort = self.manager.sorts.int_sort;
            let real_sort = self.manager.sorts.real_sort;
            let atom_ok = self.manager.get(term).is_some_and(|t| match &t.kind {
                TermKind::Eq(lhs, rhs) => {
                    self.manager.get(*lhs).is_some_and(|l| l.sort != bool_sort)
                        && self.manager.get(*rhs).is_some_and(|r| r.sort != bool_sort)
                }
                // Linear (in)equalities over Int/Real – verified by the
                // certified gate's independent LP check
                // (`verify_lia_lemma`): rational infeasibility only,
                // integer-only conflicts fail closed.
                TermKind::Lt(a, b)
                | TermKind::Le(a, b)
                | TermKind::Gt(a, b)
                | TermKind::Ge(a, b) => {
                    self.manager
                        .get(*a)
                        .is_some_and(|x| x.sort == int_sort || x.sort == real_sort)
                        && self
                            .manager
                            .get(*b)
                            .is_some_and(|x| x.sort == int_sort || x.sort == real_sort)
                }
                TermKind::Apply { .. } => t.sort == bool_sort,
                _ => false,
            });
            if !atom_ok {
                #[cfg(feature = "std")]
                if crate::env::get("NIXIE_CERT_DEBUG").is_ok() {
                    tracing::debug!(
                        "[lemma-poison] literal {} maps to non-recordable atom {:?}",
                        lit.to_dimacs(),
                        self.manager.get(term).map(|t| &t.kind)
                    );
                }
                self.derived_reasons.lemma_log_poisoned = true;
                return;
            }
            entry.push((term, !lit.is_neg()));
        }
        self.derived_reasons.push_theory_lemma(entry);
    }

    fn on_assignment(&mut self, lit: Lit) -> TheoryCheckResult {
        let var = lit.var();
        let is_positive = !lit.is_neg();

        if self.timed_out() || self.bv_embedded_budget_spent() {
            self.resource_exhausted = true;
            return TheoryCheckResult::Sat;
        }

        // Stamp polarity/level for EVERY assigned var, BEFORE the
        // theory-constraint early return.  The stamp is pure bookkeeping
        // (direct-indexed, generation-stamped), and gating it on
        // `var_to_constraint` made `assigned_pol_of` return `None` forever
        // for plain-Boolean atoms – notably the injective-distinct
        // encoding's asserted result literal, whose polarity gate
        // (`any_result_true` in `nelson_oppen_combine`) then held the
        // co-located split machinery dead on every top-level asserted
        // `distinct` (found via the memory-alias arc; see
        // agent/memory/studies/2026-09-07-memory-alias-arrangement-gap.md).
        self.set_assigned_polarity(var, is_positive);
        self.set_assigned_level(var, self.current_level);

        if (self.bv_relevant || self.theories.euf().has_app_nodes())
            && let Some(term) = self.var_to_term.get(var.index()).copied()
        {
            self.theories.bv().assert_bool_value(term, is_positive);
        }

        if !self.var_to_constraint.contains_key(&var) {
            // Plain Boolean selectors also constrain BV circuits. Retain them
            // in the shadow trail so a lazy replay restores their exact scope.
            if (self.bv_relevant || self.theories.euf().has_app_nodes())
                && self.var_to_term.get(var.index()).is_some()
            {
                let atom = TrailAtom {
                    var,
                    is_positive,
                    level: self.current_level,
                };
                match self.trail_idx_of(var) {
                    Some(index) => {
                        self.assignment_trail[index] = atom;
                        self.assignment_trail_levels[index] = atom.level;
                        self.assignment_trail_max_level =
                            self.assignment_trail_max_level.max(atom.level);
                    }
                    None => {
                        let index = self.assignment_trail.len();
                        self.assignment_trail.push(atom);
                        self.assignment_trail_levels.push(atom.level);
                        self.assignment_trail_max_level =
                            self.assignment_trail_max_level.max(atom.level);
                        self.trail_idx_set(var, index);
                    }
                }
            }
            return TheoryCheckResult::Sat;
        }

        // Theories registered through the trait alone hear every asserted
        // term with its polarity, before the built-in paths run.
        if self.theories.has_registered()
            && let Some(term) = self.var_to_term.get(var.index()).copied()
            && let Some(result) = self.assert_registered(term, is_positive)
        {
            return result;
        }

        // Track propagation
        self.statistics.propagations += 1;

        // Lazy mode keeps a deduplicated, level-stamped shadow of the complete
        // SAT trail and rebuilds the theory solvers from it in `final_check`.
        // Merely queueing atoms and asserting them at the *current* (deepest)
        // scope is unsound: after a theory conflict, a backtrack pops that
        // scope and loses even the queued facts whose SAT assignments survived
        // at lower levels.  The next candidate can then be accepted against a
        // strict subset of its theory atoms (the array-incompleteness false-SAT
        // was one such case).
        if self.theory_mode == TheoryMode::Lazy {
            match self.trail_idx_of(var) {
                Some(idx) => {
                    self.assignment_trail[idx] = TrailAtom {
                        var,
                        is_positive,
                        level: self.current_level,
                    };
                    self.assignment_trail_levels[idx] = self.current_level;
                    self.assignment_trail_max_level =
                        self.assignment_trail_max_level.max(self.current_level);
                }
                None => {
                    let idx = self.assignment_trail.len();
                    self.assignment_trail.push(TrailAtom {
                        var,
                        is_positive,
                        level: self.current_level,
                    });
                    self.assignment_trail_levels.push(self.current_level);
                    self.assignment_trail_max_level =
                        self.assignment_trail_max_level.max(self.current_level);
                    self.trail_idx_set(var, idx);
                }
            }
            return TheoryCheckResult::Sat;
        }

        // Eager mode: process immediately
        // Check if this variable has a theory constraint
        let Some(constraint) = self.var_to_constraint.get(&var).cloned() else {
            return TheoryCheckResult::Sat;
        };

        // Shadow-trail bookkeeping + in-place-flip detection.
        //
        // If the SAT core has assigned this variable before (and not yet
        // backtracked past it) with the OPPOSITE polarity, it has overwritten
        // its own trail – a wrong assertion-level bug in conflict analysis.  The
        // incremental theory state still holds the old polarity's assertions and
        // cannot be surgically undone, so we replace the trail entry and rebuild
        // theory state from the corrected trail.  A re-assignment with the SAME
        // polarity is an idempotent re-send after a backtrack; it falls through
        // to the normal (re)processing path, preserving pre-existing behaviour.
        match self.trail_idx_of(var) {
            // In-place polarity flip by the SAT core (a wrong assertion-level
            // result from its conflict analysis).  Rebuild theory state from the
            // corrected, deduplicated trail so no stale over-constraint from the
            // old polarity manufactures a spurious conflict (the wrong-UNSAT on
            // satisfiable disjunctive LIA chains).  Any residual unsoundness the
            // corrupted SAT trail could still produce (a full assignment
            // violating a Boolean clause the theory cannot see) is caught
            // downstream by the model-verification gate in `Solver::check`.
            //
            // Scope: the rebuild covers the EUF and arithmetic solvers, so we
            // engage it only when the problem has no bit-vector content.  The BV
            // solver's bit-blasted circuits are rebuilt from scratch on every
            // `check` (see `mod.rs`) and its incremental push/pop already handles
            // flips soundly; resetting and replaying it mid-search would instead
            // corrupt its embedded SAT state.  BV problems therefore retain the
            // existing (correct) incremental behaviour.
            Some(idx)
                if self.assignment_trail[idx].is_positive != is_positive
                    && self.bv_terms.is_empty() =>
            {
                self.assignment_trail[idx] = TrailAtom {
                    var,
                    is_positive,
                    level: self.current_level,
                };
                self.assignment_trail_levels[idx] = self.current_level;
                self.assignment_trail_max_level =
                    self.assignment_trail_max_level.max(self.current_level);
                self.processed_count += 1;
                self.statistics.theory_propagations += 1;

                // Process the flipped literal against the current (stale) state
                // first.  If it stays consistent, keep that result – the extra
                // over-constraint from the not-yet-popped old polarity is
                // harmless here and preserves the existing search trajectory.
                // Only when it manufactures a conflict do we pay for a full
                // rebuild from the corrected, deduplicated trail: that conflict
                // may be spurious (a stale artefact of the SAT core's wrong
                // backtrack level, the wrong-UNSAT cause) so we must re-derive
                // the authoritative verdict – `Conflict` if genuinely
                // inconsistent, `Sat` if the stale state fabricated it.
                let direct = if self.dl_pure {
                    // The dense closure cannot surgically remove the flipped
                    // literal's old edges (it retracts by scope pops only), so
                    // processing the flip directly would leave BOTH
                    // polarities asserted and over-constrain it into bogus
                    // conflicts.  Rebuild from the corrected trail first.
                    self.resync_theory_state()
                } else {
                    let d = self.process_constraint(var, constraint, is_positive, self.manager);
                    if matches!(d, TheoryCheckResult::Conflict(_)) {
                        self.resync_theory_state()
                    } else {
                        d
                    }
                };
                let result = direct;
                if matches!(result, TheoryCheckResult::Conflict(_)) {
                    self.statistics.theory_conflicts += 1;
                    self.statistics.conflicts += 1;
                    if self.max_conflicts > 0 && self.statistics.conflicts >= self.max_conflicts {
                        self.resource_exhausted = true;
                        return TheoryCheckResult::Sat;
                    }
                }
                return result;
            }
            Some(_) => {
                // Either an idempotent same-polarity re-send after a backtrack,
                // or a flip in a problem that contains bit-vector terms (handled
                // by the BV solver's own incremental push/pop).  Both fall
                // through to normal processing, preserving pre-existing behaviour.
            }
            None => {
                let idx = self.assignment_trail.len();
                self.assignment_trail.push(TrailAtom {
                    var,
                    is_positive,
                    level: self.current_level,
                });
                self.assignment_trail_levels.push(self.current_level);
                self.assignment_trail_max_level =
                    self.assignment_trail_max_level.max(self.current_level);
                self.trail_idx_set(var, idx);
            }
        }

        self.processed_count += 1;
        self.statistics.theory_propagations += 1;

        let result = self.process_constraint(var, constraint, is_positive, self.manager);

        // Track theory conflicts
        if matches!(result, TheoryCheckResult::Conflict(_)) {
            self.statistics.theory_conflicts += 1;
            self.statistics.conflicts += 1;

            // Check conflict limit
            if self.max_conflicts > 0 && self.statistics.conflicts >= self.max_conflicts {
                // Resource exhaustion: we are dropping a real conflict to stop
                // the search.  Flag it so the solver answers Unknown, not Sat.
                self.resource_exhausted = true;
                return TheoryCheckResult::Sat; // Return Sat to signal resource exhaustion
            }
        }

        // Incremental arithmetic bound propagation (the z3 `:arith-bound-prop`
        // analogue).  Env-gated (`NIXIE_BOUND_PROP`); validated sound before
        // default-enabling.  Fires after a successful arith assertion so that
        // asserting `(= x k)` (which pins `x ∈ [k,k]`) immediately forces every
        // `x ◦ c` ite condition at the current decision level – the mechanism
        // that shallows conflicts on finite-domain QF_UFIDL from ~96 to ~2.
        #[cfg(feature = "std")]
        if matches!(result, TheoryCheckResult::Sat) && self.var_to_parsed_arith.contains_key(&var) {
            let mode = arith_bound_prop_mode();
            if mode != BoundPropMode::Off
                && self.bound_prop_armed
                && let Some(props) =
                    self.derive_arith_bound_propagations(mode == BoundPropMode::Tighten)
            {
                self.statistics.theory_propagations += props.len() as u64;
                return TheoryCheckResult::Propagated(props);
            }
        }

        if matches!(result, TheoryCheckResult::Sat)
            && self.eq_atom_watches
            && let Some(props) = self.drain_forced_eq_atoms()
        {
            self.statistics.theory_propagations += props.len() as u64;
            return TheoryCheckResult::Propagated(props);
        }

        // Row-driven atom propagation (z3 `propagate_bounds_with_lp_solver`'s
        // bound half; `NIXIE_APROP_ROW=1`, study arm – see
        // `arith_row_propagations`). The propagation channel the wisa-class
        // census measured: at every refuted leaf a third of the atoms were
        // already forced by the arithmetic bounds of the others
        // (`agent/memory/studies/2026-11-24-kissat-z3-opportunity-audit.md`, A1).
        #[cfg(feature = "std")]
        if aprop_row_enabled()
            && matches!(result, TheoryCheckResult::Sat)
            && self.var_to_parsed_arith.contains_key(&var)
            && let Some(props) = self.arith_row_propagations(var)
        {
            self.statistics.theory_propagations += props.len() as u64;
            return TheoryCheckResult::Propagated(props);
        }

        result
    }

    fn final_check(&mut self) -> TheoryCheckResult {
        let result = self.final_check_before_bv_exchange();
        // Array propagation and arithmetic combination can add EUF equalities.
        // Validate the BV partition only after those checks have completed.
        if matches!(result, TheoryCheckResult::Sat)
            && !self.resource_exhausted()
            && !self.theories.bv().is_unified()
            && self.theories.euf().has_app_nodes()
        {
            let manager = self.manager;
            self.intern_opaque_leaves(manager);
            if let Some(result) = self.combine_bv_with_euf(manager) {
                return result;
            }
        }
        // The theories registered through the trait alone (`registry.rs`)
        // check last, and their verdict is honored as is.
        if matches!(result, TheoryCheckResult::Sat)
            && self.theories.has_registered()
            && !self.resource_exhausted()
            && let Some(result) = self.check_registered_theories()
        {
            return result;
        }
        result
    }

    fn on_new_level(&mut self, level: u32) {
        // Track the current SAT decision level for the shadow trail.
        self.current_level = level;
        // Push theory state when a new decision level is created
        // Ensure we have enough levels in the stack
        while self.level_stack.len() < (level as usize + 1) {
            self.push_theory_scope();
        }
    }

    fn on_backtrack(&mut self, level: u32) {
        // Track the current SAT decision level and prune the shadow trail of
        // every assignment made above `level` (they have been undone by the SAT
        // core's backtrack).  Prune with swap-removal so both the trail and its
        // dense var->index map stay exact without re-hashing anything, and
        // clear the corresponding `assigned_level` slots in the same pass
        // (their key set is exactly the set of shadow-trail vars).
        self.current_level = level;
        // O(1) no-op skip: the watermark is an exact upper bound (raised on
        // push/refresh, tightened to the prune target here), so the scan +
        // prune run only when something actually sits above `level`.
        // Measured on the ASP class (duthen-50): 38 % of backtracks are
        // no-ops that previously scanned the whole trail, and the scan
        // itself (5.7G units/run over 12-byte atoms) was 99 % of
        // on_backtrack's cost – removals were 39M units.
        if self.assignment_trail_max_level > level {
            // First entry above `level` via the contiguous parallel levels
            // array (a bare u32 scan).  The removal loop starts there:
            // [0, start) is provably all <= level, so skipping it is
            // behavior-identical to the historical scan from index 0 –
            // same entries visited beyond `start`, same swap-removals,
            // same resulting arrangement.
            if let Some(mut i) = self.assignment_trail_levels.iter().position(|&l| l > level) {
                while i < self.assignment_trail.len() {
                    debug_assert_eq!(
                        self.assignment_trail_levels[i], self.assignment_trail[i].level,
                        "levels array out of lockstep"
                    );
                    if self.assignment_trail[i].level > level {
                        let removed_var = self.assignment_trail[i].var;
                        let last = self.assignment_trail.pop();
                        let last_level = self.assignment_trail_levels.pop();
                        if let (Some(t), Some(tl)) = (last, last_level)
                            && i < self.assignment_trail.len()
                        {
                            // The popped tail entry moved into slot `i`; fix its
                            // index and its parallel-levels slot.
                            self.assignment_trail[i] = t;
                            self.assignment_trail_levels[i] = tl;
                            self.trail_idx_set(t.var, i);
                        }
                        // Invalidate the removed var's own index unconditionally –
                        // it is stale whether the removed entry was the tail (slot
                        // gone) or was backfilled (slot now belongs to `t`).
                        if let Some(slot) = self.trail_index.get_mut(removed_var.index()) {
                            *slot = u32::MAX;
                        }
                        if let Some(slot) = self.assigned_level.get_mut(removed_var.index()) {
                            *slot = 0;
                        }
                    } else {
                        i += 1;
                    }
                }
            }
            // Everything remaining is <= level by the loop's contract (or
            // the scan found nothing and the watermark was merely
            // conservative), so the watermark tightens exactly.
            self.assignment_trail_max_level = level;
        }

        // Pop EUF, Arith, and BV states if needed.  Each pop also drops the
        // derived-equality explanations recorded in the scope it retracts –
        // and, just as importantly, keeps the ones recorded at or below the
        // surviving depth: those assertions are still in the tableau, and
        // forgetting their explanation leaves a later conflict citing one of
        // them unable to name the literals it rests on.
        // Node indices only ever shrink through a scope pop (that is the
        // only path that removes EUF nodes mid-search), so the eviction
        // pass below is needed exactly when at least one pop happened –
        // not on every backtrack.  Unconditional it scanned the whole
        // constants map per backtrack (thousands of entries on
        // symbolic-memory problems, tens of thousands of backtracks).
        let mut popped_any = false;
        while self.level_stack.len() > (level as usize + 1) {
            self.pop_theory_scope();
            popped_any = true;
        }
        self.processed_count = *self.level_stack.last().unwrap_or(&0);

        if popped_any {
            // Evict stale bit-vector-constant canonicals whose EUF nodes were
            // removed by the preceding pop(): after truncation any node index >=
            // euf.node_count() is invalid, and keeping such an entry would hand a
            // stale canonical to the next same-value merge.  Evicting forces
            // re-registration; the constant's *distinctness mark* needs no
            // eviction – it is keyed by term in the e-graph's symbol-level
            // registry, which survives pops and rebuilds.
            let live_nodes = self.theories.euf().node_count();

            // Evict stale bit-vector-constant canonicals for the same reason.
            self.interned_bv_constants
                .retain(|_key, &mut canonical| (canonical as usize) < live_nodes);

            // Evict stale Boolean canonical nodes
            if let Some(t) = self.bool_true_node {
                if (t as usize) >= live_nodes {
                    self.bool_true_node = None;
                }
            }
            if let Some(f) = self.bool_false_node {
                if (f as usize) >= live_nodes {
                    self.bool_false_node = None;
                }
            }
        }

        // ======== Restart resync (basis re-canonicalization) ========
        //
        // On a backtrack to the ROOT (restart, or a level-0 unit learn), the
        // shadow trail is exactly the set of level-0 atoms – small – so a
        // full reset+replay here is cheap, unlike the per-final-check resync
        // this replaces (which replayed the ENTIRE trail on every candidate
        // model: ~2/3 of all theory-layer work on UF+arith problems, and its
        // conflict channel never fired once across ~50k final checks on the
        // differential corpus – see
        // agent/memory/studies/2026-09-10-per-final-check-resync.md).
        //
        // What the periodic rebuild buys:
        // * Bounded tableau growth: simplex rows are permanent
        //   (content-addressed), so cut rows and retracted-branch rows
        //   accumulate over the whole search otherwise (measured 430 ->
        //   9300+ rows on QF_UFLIA xs_8_13); every restart compacts back to
        //   the live root rows.
        // * A canonical basis at each restart boundary: the LP vertex – and
        //   with it `arith.value()` at the next candidates, which the
        //   model-based Nelson–Oppen round reads – no longer depends on the
        //   entire pivot history of the search.
        //
        // The replay's result is discarded by design: at this point the
        // incremental solvers hold exactly the level-0 atoms (every higher
        // scope was just popped above), and the per-layer differential
        // fuzzers verify incremental ≡ replay – so a Conflict here would be
        // a conflict the incremental layers also hold and will surface at
        // the next final_check.  Dropping it can delay a refutation by one
        // round; it can never fabricate one.
        //
        // Gating mirrors the removed per-final-check sites: eager mode,
        // function-bearing problems; arith/array/BV-bearing inputs always,
        // pure-EUF inputs only when not eagerly interned (the eager path
        // keeps its own interning discipline).
        if level == 0
            && self.theory_mode != TheoryMode::Lazy
            && self.theories.euf().has_app_nodes()
            && !restart_resync_disabled()
        {
            let arith_bearing = !self.var_to_parsed_arith.is_empty()
                || !self.array_theory.is_empty()
                || !self.bv_terms.is_empty();
            if arith_bearing || !self.eager_interned {
                let _ = self.resync_theory_state();
            }
        }
    }
}

#[cfg(test)]
mod registry_tests;
#[cfg(test)]
mod s8_iterative_tests;
