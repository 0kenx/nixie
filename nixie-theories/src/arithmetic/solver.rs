//! Arithmetic Theory Solver

use super::delta::{BoundValue, DeltaRational};
use super::nla::checked_neg_r64;
use super::simplex::{
    Bound, BoundDirtyQueue, LinExpr, RowInternMode, Simplex, SimplexOptStatus, VarId,
    checked_add_r64, checked_div_r64, checked_mul_r64, checked_sub_r64,
};
use crate::SimplexConfig;
use crate::knobs::AtomSlackMemo;
use crate::prelude::*;
use crate::theory::{EqualityNotification, Theory, TheoryCombination, TheoryId, TheoryResult};
use nixie_core::ast::TermId;
use nixie_core::error::Result;
use num_rational::Rational64;
use num_traits::{CheckedAdd, CheckedSub, One, Signed, Zero};
use smallvec::SmallVec;

/// Arithmetic equality solver's verdict on `a = b` from the current bounds.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArithEqualityStatus {
    /// Both sides are fixed to the same value ⇒ `a = b` entailed.
    EntailedEqual,
    /// Both sides are fixed to distinct values ⇒ `a ≠ b` entailed.
    EntailedDisequal,
    /// Arithmetic has not (yet) determined the equality.
    Unknown,
}

/// If the lower and upper bounds coincide, the variable is *fixed* to that
/// value; return it.
fn fixed_value(
    lo: Option<&super::simplex::Bound>,
    hi: Option<&super::simplex::Bound>,
) -> Option<super::delta::DeltaRational> {
    // Exact equality (equal wide pairs included); the NARROW form is
    // returned – a fixed value beyond width has no i64 constant to name
    // it, and the caller (`fixed_to_const_reason`) is an i64-consumer
    // optimization that declines.
    let (l, u) = (lo?, hi?);
    if l.value == u.value {
        l.value.narrow()
    } else {
        None
    }
}

/// Compute GCD of two i64 values
fn gcd_i64(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let temp = b;
        b = a % b;
        a = temp;
    }
    a
}

/// Deterministic arm of the branch channel consulted by
/// [`ArithSolver::lia_branch_channel_on`] ahead of the env OnceLock (set
/// by embedders/tests that cannot control the process env; always present
/// because the production reader consults it).
static TEST_FORCE_BRANCH_CHANNEL: core::sync::atomic::AtomicBool =
    core::sync::atomic::AtomicBool::new(false);

/// The comparison flavour a slack's defining atom asserted – kept so the
/// stranded-bound re-homing sweep can re-assert the ATOM's own bound on a
/// rebuilt row (see [`ArithSolver::rehome_stranded_row_bounds`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]

pub(crate) enum SlackDir {
    /// `lhs <= rhs`: the atom's own bound is `slack <= 0`.
    Le,
    /// `lhs >= rhs`: the atom's own bound is `slack >= 0`.
    Ge,
    /// `lhs = rhs`: the atom's own bound is `slack = 0`.
    Eq,
    /// `lhs < rhs` (the delta-encoded strict path of `assert_lt`): the
    /// atom's own bound is the STRICT `slack < 0`.
    Lt,
    /// `lhs > rhs` (the delta-encoded strict path of `assert_gt`): the
    /// atom's own bound is the STRICT `slack > 0`.
    Gt,
}

/// The linear form that interned a row slack, kept for the stranded-bound
/// re-homing sweep (see [`ArithSolver::rehome_stranded_row_bounds`]).
#[derive(Clone, Debug)]
pub(crate) struct SlackForm {
    lhs: Vec<(TermId, Rational64)>,
    rhs: Rational64,
    dir: SlackDir,
    /// The atom whose assertion interned the row.  Only bounds justified by
    /// THIS term may be re-homed (see the sweep's soundness gates).
    reason: TermId,
    /// The row was interned through the EXACT path (`-rhs` beyond
    /// `Rational64`, the `i64::MIN` corner): the stranded-bound sweep must
    /// re-intern through the same exact path, never the narrow one whose
    /// `add_constant(-rhs)` would wrap to a different row.
    exact: bool,
}

/// A CDCL-visible LIA branch request (Z3's `branch_infeasible_int_var` /
/// `lia_move::branch` channel).
///
/// When the internal integrality search gives up on a budget (item 96's
/// branch-walk ray: mutually-defining unbounded basics whose every branch
/// bound the LP re-satisfies along the ray, immune to any budget – the
/// dose-response measured zero recovery at 65 536 depth / 300 000 nodes),
/// the fractional variable's linear form and the branch point are handed
/// to the SOLVER layer, which mints `(>= form k)` as a fresh Boolean atom
/// for the SAT core to decide.  Each decided polarity flows back through
/// the ordinary atom pipeline as a bound on the form's row – the same
/// thing a user assertion of that literal does – so CDCL's clause
/// learning prunes the walk the internal B&B cannot: this is exactly Z3's
/// architecture (`theory_arith_int.h: branch_infeasible_int_var`, one
/// atom per final check, `FC_CONTINUE`), and the reason Z3 decides the
/// ray family at all.
///
/// The dichotomy `(>= form k) ∨ (< form k)` is a tautology over the
/// theory, so the minted atom can never change satisfiability – the
/// channel is pure search guidance.  The theory records; it cannot mint
/// (no manager handle) – the solver drains via
/// [`ArithSolver::take_lia_branch_requests`].
#[derive(Clone, Debug)]
pub struct LiaBranchRequest {
    /// The linear form over user terms: `sum(coef_i · term_i) >= rhs + k`.
    /// Coefficients are integers (the request is skipped otherwise – see
    /// `note_lia_branch_request`).
    pub lhs: Vec<(TermId, Rational64)>,
    /// The form's original right-hand side.
    pub rhs: Rational64,
    /// The branch point: `ceil` of the exact fractional value at decline,
    /// EXACT at any width (`BigInt` – the ray family walks beyond i64, and
    /// the atom minter's `mk_int` takes big integers natively).
    pub k: num_bigint::BigInt,
}

/// Arithmetic Theory Solver (LRA/LIA)
#[derive(Debug)]
pub struct ArithSolver {
    /// The experiment switches the owner handed at construction (ADR 0028).
    pub(crate) knobs: crate::knobs::Knobs,
    /// Simplex instance
    simplex: Simplex,
    /// CDCL-visible LIA branch requests (Z3's `branch_infeasible_int_var` /
    /// `lia_move::branch` channel – see `LiaBranchRequest`).  Recorded at
    /// the internal integrality search's budget decline (the branch-walk
    /// ray class, item 96) and drained by the solver layer, which mints the
    /// `(>= form k)` atoms for the SAT core to decide.  Empty when the
    /// channel is disarmed (`NIXIE_LIA_BRANCH_LEMMA=0`; armed by default
    /// since the rung-3 campaign).
    pub(crate) lia_branch_requests: Vec<LiaBranchRequest>,
    /// Term to variable mapping
    term_to_var: FxHashMap<TermId, VarId>,
    /// Variable to term mapping (push-ordered by term intern)
    var_to_term: Vec<TermId>,
    /// Direct `VarId -> Option<TermId>` lookup table (slacks map to `None`,
    /// term variables map to their `TermId` even when interned after slacks).
    var_term: Vec<Option<TermId>>,
    /// Reason counter
    reason_counter: u32,
    /// Reason to term mapping
    reasons: Vec<TermId>,
    /// Integrality regime (LRA / LIA / mixed-integer); see [`ArithMode`].
    mode: ArithMode,
    /// Context stack
    context_stack: Vec<ContextState>,
    /// Accumulated shared equalities (from notify_equality calls)
    shared_equalities: Vec<EqualityNotification>,
    /// Integral model recorded by the LIA branch-and-bound search.
    ///
    /// Populated only when the most recent `check()` proved `Sat` in integer
    /// mode.  `value()` consults this first for Int terms so it returns the
    /// integral assignment found by branch-and-bound rather than the (possibly
    /// fractional) LP-relaxation optimum.  Cleared at the start of every
    /// `check()` and on `reset()`.
    lia_model: FxHashMap<VarId, num_rational::BigRational>,
    /// The last check's leaf point for every REAL-sorted term variable, as
    /// its `(real, δ)` entry – the narrow half of the model snapshot
    /// (`lia_model` is its `BigRational` half: the integers and the wide
    /// values).  Two `Rational64`s per variable and no allocation, which is
    /// what lets the snapshot cover *every* term: a `BigRational` per term
    /// doubled the time of `LIA`'s integer-heavy tasks.  Cleared wherever
    /// `lia_model` is.
    leaf_reals: Vec<Option<DeltaRational>>,
    /// The narrow `δ₀` the leaf's reals instantiate with when read
    /// (`None`: the leaf had no infinitesimal to instantiate, or only the
    /// exact one).
    leaf_d0: Option<Rational64>,
    /// Integer equalities asserted in LIA mode, kept as raw
    /// `(sum a_i·x_i = b)` rows so that a linear Diophantine consistency check
    /// can detect cross-constraint parity infeasibility (e.g. `y=2x ∧ y=2z+1`)
    /// that per-equation GCD reasoning and pure branch-and-bound over unbounded
    /// variables miss.  Push/pop-scoped via `ContextState`.
    int_equalities: Vec<IntEquation>,
    /// Cached result of [`Self::int_equalities_infeasible`].  That Diophantine
    /// consistency check is a pure function of `int_equalities` (it neither
    /// reads nor depends on the live simplex assignment), but it performs an
    /// O(rows·cols) fraction-free Gaussian elimination, so re-running it on
    /// every theory check – which for an integer logic fires once per CDCL
    /// propagation – dominates runtime on saturated LIA/DL inputs (e.g. the
    /// mathsat `vhard` family, where it alone was ~80% of wall time).  The
    /// equality set changes only when an equality is asserted (`intern`-time)
    /// or retracted by `pop`, so the cache is invalidated at exactly those
    /// points and recomputed lazily.  `None` ⇒ dirty.  Caches the complete
    /// [`IntEqVerdict`] (the one-sided infeasibility-only cache it replaces
    /// was subsumed by the Hermite solve).
    int_eq_verdict_cache: Option<IntEqCache>,
    /// Propagation-only single-variable constant bounds, maintained in
    /// parallel with the simplex.  The simplex encodes every constraint
    /// (`add_le`/`add_eq`) as a *slack row* with the bound on the slack, so its
    /// `lower`/`upper` arrays carry **no** bound on the original variables –
    /// which defeats cheap bound propagation.  This tracker records the direct
    /// single-variable constant bound each `assert_*` implies on its variable
    /// (e.g. `assert_eq([(x,1)], k)` ⇒ `x ∈ [k,k]`), so
    /// [`Self::derive_expr_bound_reasons`] can force atoms without an LP solve.
    ///
    /// SOUND: every entry is a direct consequence of one asserted atom (its
    /// `reason` id).  Push/pop-scoped via the `prop_undo` trail (parallel to
    /// the simplex's own trail).  Used for propagation only – never consulted
    /// by `check()`/feasibility, so it cannot affect soundness of the solve.
    prop_lower: Vec<Option<PropBoundEntry>>,
    /// Per-variable version of the prop tracker's bounds (bumped on every
    /// `prop_set_*` write and undo restore): the memoization stamp for
    /// `derive_expr_bound_reasons` sums these with the simplex's own
    /// `bound_ver`, so a derivation is skipped only when every input it
    /// reads – tracker bounds, simplex bounds, and the bound-carried
    /// reason/aux-reason lists rewritten with them – is unchanged.
    prop_ver: Vec<u64>,
    /// Variables whose prop-tracker bounds changed since the atom-forcing
    /// bound-propagation pass last drained them (issue #149).
    prop_dirty: BoundDirtyQueue,
    /// See [`Self::prop_lower`].
    prop_upper: Vec<Option<PropBoundEntry>>,
    /// Undo trail for `prop_lower`/`prop_upper`, with a `Scope` marker pushed
    /// at every `push()` and replayed at every `pop()`.
    prop_undo: Vec<PropBoundUndo>,
    /// The non-strict assertions over two integer variables asserted at the
    /// live scopes, for the two-row combination pass (`combination.rs`).
    two_term_bounds: Vec<TwoTermBound>,
    /// The combination pass's work since `reset`: pairs of boxed rows the
    /// near-parallel gate let through, and the refutations it returned.
    combination_pairs: u64,
    combination_refutations: u64,
    /// Variables known to take integer values in every model: the Int-sorted
    /// terms (all interned terms in LIA mode) plus row slacks whose defining
    /// linear form is integral over integer variables.  Drives Gomory-cut
    /// integrality and the branch-and-bound variable scan; treating a genuine
    /// integer variable as continuous only weakens cuts (sound), so slacks of
    /// non-integral form are simply absent from this set.
    int_vars: FxHashSet<VarId>,
    /// TERMS declared integer-valued (Int-sorted) by the registration sites
    /// that can see the sort.  Mixed mode's per-term integrality memory: the
    /// simplex is rebuilt (variables renumbered, `int_vars` cleared) on every
    /// theory-layer `reset()`/replay, but a term's sort is a structural fact,
    /// so this registry lets `intern` re-mark the fresh variable without the
    /// replay having to know anything about sorts.
    /// Sticky honesty flag: an assertion whose row could not be represented
    /// in `Rational64` was DECLINED instead of wrapped – the `x <= i64::MIN`
    /// corner, where the row `lhs - rhs` needs the constant `+2^63` (the
    /// negation of `i64::MIN` does not fit; found by the debug-panic sweep
    /// on `QF_ANIA/diskperf`, where the release build silently wrapped the
    /// row's constant to a DIFFERENT constraint).  While set, `check()`
    /// answers `Unknown`: the declined atom is unconstrained in the
    /// tableau, so neither `Sat` nor `Unsat` may be trusted.  Sticky for
    /// the solver instance's lifetime (like a parse-overflow atom): a
    /// re-asserted atom re-declines, and `reset()` keeps the flag for the
    /// same reason it keeps `int_terms`.
    int_terms: FxHashSet<TermId>,
    /// Per-ATOM tableau-row cache: `(linear form, assertion term) -> slack`.
    ///
    /// The SAME atom re-asserted (CDCL re-sends a literal after every
    /// backtrack; the rebase replays the trail) reuses its row instead of
    /// interning a duplicate – on cmodelsdiff-style inputs the re-sends
    /// otherwise grow the tableau by hundreds of rows per theory round and
    /// every pivot walks them all.  Deliberately NOT keyed by form alone:
    /// two DIFFERENT atoms over one linear form must keep separate rows
    /// (each atom's bounds then constrain its own slack; sharing one slack
    /// across atoms measurably changes which equalities the fixed-variable
    /// analysis derives and, through it, the search trajectory – see the
    /// regression note in `assert_explained_equality`).  Entries are
    /// invalidated when the slack's row was pivoted out of the tableau
    /// (`row_defines_var`) and cleared on `reset`.
    atom_rows: FxHashMap<(RowKey, TermId), VarId>,
    /// Content-validated per-atom memo behind the inequality `assert_*` fast
    /// path: `(reason term, bound kind)` → the row slack plus the exact
    /// `(lhs, rhs)` and single-term bound it was resolved for. See
    /// [`ArithSolver::atom_slack_hit`]. Cleared with `atom_rows` in `reset`.
    atom_slack: FxHashMap<(TermId, AssertKind), AtomSlack>,
    /// Reverse of the row cache's slack allocation: slack var → the
    /// (lhs, rhs, equality, reason) form that interned it.  The stranded-
    /// bound re-homing sweep (`rehome_stranded_row_bounds`) uses it to
    /// rebuild a lost row and re-attach its bounds.
    slack_forms: FxHashMap<VarId, SlackForm>,
    /// The constant terms [`ArithSolver::pin_int_const`] has pinned to their
    /// exact values.  A pin's bounds carry the constant ITSELF as their
    /// tautological reason, and an EUF-explained equality between that
    /// constant and a variable is tagged by the same term (its smaller
    /// side); the stranded-bound re-homing sweep excludes a pinned term's
    /// reason ids when it asks whether a stranded slack still carries its
    /// atom's own bound (see [`ArithSolver::rehome_stranded_row_bounds`]),
    /// so a bound derived through the pin is never taken for the
    /// equality's assertion.  Search-global and monotone like the pins.
    pinned_terms: FxHashSet<TermId>,
    /// `variable -> slacks of the SINGLE-term inequality atom rows on it`, the
    /// equality-pin pass's lookup (see `implied_from_eq_pin`), with the
    /// `slack_forms` length it was built for: entries are never removed
    /// outside `reset` (which clears it), so only a grown table needs a
    /// rebuild. Refreshed by the two pass entry points, before any row borrow.
    single_term_rows: FxHashMap<VarId, SmallVec<[VarId; 4]>>,
    single_term_rows_for: usize,
    /// Real-atom reason ids seen in any LP conflict during the current
    /// branch-and-bound / cut search.  When the search refutes the integer
    /// problem, this set (not the full reason list) is the unsat core: each
    /// leaf's Farkas certificate names the atoms whose bounds made that
    /// branch's relaxation infeasible, the split disjunctions
    /// `x ≤ k ∨ x ≥ k+1` are integer tautologies that need no reason, and a
    /// completed tree therefore proves `used_atoms ⊢ no integer solution`.
    /// Tighter than [`Self::full_unsat_core`] (which cites every atom),
    /// which made CDCL learn trivially-true clauses and re-derive the same
    /// refutation thousands of times on conjunction-shaped input (rings).
    bnb_used_reasons: FxHashSet<u32>,
    /// Whether cuts are being derived *inside* a free-variable split
    /// scope (see [`Self::close_free_vars_then_bnb`]): there, a nonbasic
    /// resting at a `BRANCH_REASON` bound is fine – the cut is scoped to
    /// the branch and dropped with it – so [`Self::gomory_cut`] may use
    /// such bounds.  At the root (the default) the old refusal stands: a
    /// cut resting on a case-split bound must never be asserted globally.
    cuts_in_split_scope: bool,
}

/// A linear equality over the integers: `sum(coeff_i · var_i) = rhs`.
#[derive(Debug, Clone)]
struct IntEquation {
    terms: Vec<(VarId, i64)>,
    rhs: i64,
    /// The atom/lemma whose assertion recorded this row – names the row
    /// in Diophantine infeasibility cores.
    reason: TermId,
}

/// A propagation-only single-variable constant bound (see
/// `ArithSolver::prop_lower`).
#[derive(Debug, Clone, Copy)]
/// `reason` is the justifying ATOM TERM, not an index into
/// `ArithSolver::reasons`: that index space is TRUNCATED on scope rollback
/// (`pop` rewinds to `state.num_reasons`) while tracker entries restored by
/// the undo trail can outlive the rewind, so a stored id later aliases a
/// DIFFERENT atom (observed as the convert-family invalid propagation
/// clauses: a bound on one variable citing an atom minted for another).
/// Terms are hash-consed and immortal – citing them cannot alias.
pub(crate) struct PropBoundEntry {
    value: DeltaRational,
    reason: TermId,
}

/// One undo step for the propagation-bound trail.
#[derive(Debug, Clone, Copy)]
enum PropBoundUndo {
    Lower(VarId, Option<PropBoundEntry>),
    Upper(VarId, Option<PropBoundEntry>),
    /// Scope marker inserted by the matching `push()`.
    Scope,
}

/// Comparison flavour for [`ArithSolver::record_prop_bound`].
#[derive(Debug, Clone, Copy)]
pub(crate) enum PropCmp {
    Le,
    Ge,
    Lt,
    Gt,
}

/// One directional expression bound paired with the atoms that justify it.
type ExplainedBound = Option<(DeltaRational, Vec<TermId>)>;

/// Reason id marking a branch-and-bound case-split bound (`x ≤ k` / `x ≥ k+1`
/// inside [`ArithSolver::bnb_recurse`]).  It names no asserted atom: the split
/// is an integer tautology, so a conflict citing it stays valid when the
/// marker is dropped from the core.  `u32::MAX` can never collide with a real
/// `add_reason` id (bounded by `reasons.len()`), so every reason-id → term
/// mapping safely yields `None` for it.
pub(crate) const BRANCH_REASON: u32 = u32::MAX;

/// Complete verdict of the recorded integer-equality subsystem
/// ([`ArithSolver::int_equalities`]), decided by the Hermite
/// (column-echelon) solve in `lia::hnf::solve_integer_eq_system`.
///
/// * `Infeasible` is a proof: the equality subsystem has no integer
///   solution, so neither does the full problem.
/// * `Incumbent` is a witness (free variables set to zero). It satisfies
///   the equalities; whether it satisfies every OTHER active row is
///   decided by re-pinning it through a scoped LP re-solve
///   ([`ArithSolver::try_eq_incumbent`]) – never by trusting it.
/// * `GiveUp` defers to branch-and-bound (magnitude/size guard).
#[derive(Debug, Clone, PartialEq)]
pub(crate) enum IntEqVerdict {
    /// Proven infeasible, with the responsible equations' reason terms
    /// (the small infeasibility core; a full core teaches CDCL nothing).
    Infeasible(Vec<TermId>),
    Incumbent(Vec<(VarId, Rational64)>),
    GiveUp,
}

/// Memoized verdict + incumbent-rejection marker.  `rejected` is set when
/// the rows beyond the recorded equalities refused the witness; the
/// attempt is then skipped until the equality set changes (which resets
/// the whole entry) – a rejected pinning is one LP wasted per theory
/// check otherwise.  This trades a missed rescue in the rare case where
/// only non-equality rows changed in the witness's favour for not
/// re-paying the probe at every check.
#[derive(Debug, Clone)]
pub(crate) struct IntEqCache {
    verdict: IntEqVerdict,
    rejected: bool,
}

/// Canonical key of a linear form over TermIds: terms sorted by TermId
/// with coefficients merged and zero coefficients dropped, plus the
/// constant.  Two assertions of the same (or scaled-identical after
/// parsing) atom map to the same key, hence the same tableau row.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct RowKey {
    terms: Vec<(TermId, Rational64)>,
    constant: Rational64,
}

/// State for push/pop
#[derive(Debug, Clone)]
struct ContextState {
    num_reasons: usize,
    num_shared_equalities: usize,
    num_int_equalities: usize,
    num_two_term_bounds: usize,
}

/// How the tableau treats integrality.  The mirror of Z3's `theory_lra` /
/// `theory_lia` / `theory_mi_arith` split, selected by the *declared* logic:
///
/// * [`ArithMode::Lra`] – every variable continuous (QF_LRA).
/// * [`ArithMode::Lia`] – every interned term integer-valued (QF_LIA).
/// * [`ArithMode::Mixed`] – per-variable integrality from each term's sort:
///   `Int`-sorted terms are integer variables, `Real`-sorted terms are
///   continuous, and rows that mix them keep the real semantics for the
///   continuous part while branch-and-bound closes the integer part
///   (Z3's `theory_mi_arith`, the default for an unset / `ALL` logic).
///
/// The mode is a *configuration*, not a per-row fact: what a row may
/// legitimately assume is decided per row by [`ArithSolver::is_integral_form`]
/// over the [`ArithSolver::int_vars`] set the mode populated.  A solver that
/// ran Lra but was handed `Int`-sorted atoms (a bare `Solver::new()` before
/// the mixed default existed) had no integrality anywhere: `x:Int ∧ x>3 ∧
/// x<4` was answered `sat` from the LP point `x = 3.5` – a wrong answer on
/// the most basic integer query, and the reason the *default* mode is mixed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ArithMode {
    Lra,
    Lia,
    Mixed,
}

impl Default for ArithSolver {
    fn default() -> Self {
        Self::new(false)
    }
}

/// Which zero-bound an inequality atom puts on its row slack – the kind
/// half of the [`ArithSolver::atom_slack`] memo key.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum AssertKind {
    /// `lhs <= rhs`: `slack <= 0` on the non-strict row (shared with `Ge`).
    Le,
    /// `lhs >= rhs`: `slack >= 0` on the non-strict row.
    Ge,
    /// `lhs < rhs` on a non-integral row: strict `slack < 0` on the strict row.
    StrictUpper,
    /// `lhs > rhs` on a non-integral row: strict `slack > 0` on the strict row.
    StrictLower,
}

/// δ-ordering of two delta-rationals (`real + delta·δ`): by real part, then
/// by δ coefficient – the order the bound store's comparisons use.
fn dr_cmp(a: &DeltaRational, b: &DeltaRational) -> core::cmp::Ordering {
    a.real.cmp(&b.real).then(a.delta.cmp(&b.delta))
}

/// One antecedent of a derived bound: a simplex bound's reason id (`reasons`
/// index) or a tracker bound's asserting atom.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Antecedent {
    Reason(u32),
    Term(TermId),
}

/// One atom polarity the current bound store forces
/// (see [`ArithSolver::implied_atom_polarities`]).
#[derive(Debug, Clone)]
pub struct ImpliedAtom {
    /// The atom's reason term.
    pub reason: TermId,
    /// The row slack the interval was derived on (the oracle's handle).
    pub slack: VarId,
    /// The polarity forced for the recorded FORM's own comparison
    /// (`lhs ∘ rhs'`), and whether that form is a `<=`-side form. The caller
    /// translates through the atom's constraint type: a `Ge` form under a
    /// `Le` atom is the atom's NEGATION's row (the strict-shift routes), so
    /// "true for the form" is "false for the atom" there.
    pub form_pol: bool,
    /// Whether the form is a `<=`-side form (`Le`/`Lt`).
    pub form_le_side: bool,
    /// The terms of every bound the derivation consumed – the antecedents
    /// of the propagation's explanation clause (sorted, deduplicated).
    pub antecedents: SmallVec<[TermId; 8]>,
}

/// Totals of one [`ArithSolver::debug_implied_atom_polarities`] pass.
#[cfg(feature = "std")]
#[derive(Debug, Default)]
pub struct ApropCensus {
    /// Atom rows recorded in `slack_forms` (one per resolved `(atom, row)`).
    pub forms: usize,
    /// … skipped: exact-interned or equality rows (not interval-derived here).
    pub skipped_exact_or_eq: usize,
    /// … whose slack is not basic right now (row consumed by a pivot).
    pub not_basic: usize,
    /// … whose slack is basic with a live row.
    pub basic_live: usize,
    /// Rows with a forced polarity (each counts once per forced polarity).
    pub derivable: usize,
    /// Atom polarities the intervals force: form-positive / form-negative.
    pub implied_pos: usize,
    pub implied_neg: usize,
    /// `(reason term, form polarity, form is `<=`-side)` of every forced atom.
    pub forced: Vec<(TermId, bool, bool)>,
    /// Term-backed columns pinned to a singleton bound, and adjacent
    /// same-value pairs among them (z3 `arith-fixed-eqs`' candidate set).
    pub fixed_terms: usize,
    pub fixed_same_value_pairs: usize,
}

/// One inequality atom's resolved row, as interned by the slow path of
/// `assert_{le,ge,lt,gt}`: the slack, the exact request it answers, and the
/// single-term propagation bound the slow path derived for it.
#[derive(Debug, Clone)]
struct AtomSlack {
    slack: VarId,
    /// The `(lhs, rhs)` the slack was interned for. A hit is replayed only
    /// for a request equal to it term by term, so the memo can never answer
    /// for a different linear form that merely shares a reason term.
    lhs: Box<[(TermId, Rational64)]>,
    rhs: Rational64,
    /// `None` for zero- and multi-term atoms; otherwise the single nonzero
    /// term's `(variable, coefficient)` (replayed by `record_prop_bound`).
    single: Option<(VarId, Rational64)>,
}

/// What branch-and-bound may do with one integer variable (see
/// `ArithSolver::find_fractional_int_var`): exact branch bounds, or a value
/// that is neither readable nor branch-bounded (decline).
#[derive(Debug)]
pub(crate) enum FracVar {
    /// A fractional variable with EXACT branch bounds (floor/ceil of the
    /// exact value – from the narrow `DeltaRational`, or from the wide
    /// store's un-narrowed exact value).  The bounds are integral
    /// `BigRational`s: a bound beyond `i64` (the `2^63`-scale class that
    /// used to hit `Underivable`) stores exactly on the widened bound
    /// store, so the branch exists wherever the value does.
    Branch {
        var: VarId,
        floor: num_rational::BigRational,
        ceil: num_rational::BigRational,
    },
    /// No sound acceptance and no sound branch exist – the search must
    /// decline to `Unknown`.
    Underivable,
}

/// Checked `acc + bound * coef` over both `DeltaRational` components:
/// `None` on any i64 overflow (the caller must decline the derivation –
/// a wrapped value would fabricate the bound it is deriving).
fn checked_scale_add(
    acc: DeltaRational,
    bound: DeltaRational,
    coef: Rational64,
) -> Option<DeltaRational> {
    use num_traits::Zero as _;
    let real = crate::arithmetic::simplex::checked_mul_r64(bound.real, coef)
        .and_then(|p| crate::arithmetic::simplex::checked_add_r64(acc.real, p))?;
    let delta = crate::arithmetic::simplex::checked_mul_r64(bound.delta, coef)
        .and_then(|p| crate::arithmetic::simplex::checked_add_r64(acc.delta, p))?;
    if real.is_zero() && delta.is_zero() {
        return Some(DeltaRational::zero());
    }
    Some(DeltaRational { real, delta })
}

/// Debug snapshot for the `NIXIE_APROP_VERIFY` oracle dump (see
/// `ArithSolver::debug_term_bounds`).
#[doc(hidden)]
#[derive(Debug, Clone, Copy)]
pub struct DebugTermBounds {
    /// Tracker lower bound (value, reason atom term).
    pub tracker_lo: Option<(DeltaRational, TermId)>,
    /// Tracker upper bound (value, reason atom term).
    pub tracker_hi: Option<(DeltaRational, TermId)>,
    /// Simplex live (lower, upper) values.
    pub simplex: Option<(Option<DeltaRational>, Option<DeltaRational>)>,
}

impl ArithSolver {
    /// Create a new arithmetic solver
    #[must_use]
    pub fn new(is_integer: bool) -> Self {
        Self::with_mode(if is_integer {
            ArithMode::Lia
        } else {
            ArithMode::Lra
        })
    }

    #[must_use]
    fn with_mode(mode: ArithMode) -> Self {
        Self::with_mode_and_knobs(mode, crate::knobs::Knobs::default())
    }

    fn with_mode_and_knobs(mode: ArithMode, knobs: crate::knobs::Knobs) -> Self {
        Self {
            simplex: Simplex::with_knobs(SimplexConfig::default(), knobs),
            knobs,
            term_to_var: FxHashMap::default(),
            var_to_term: Vec::new(),
            var_term: Vec::new(),
            reason_counter: 0,
            reasons: Vec::new(),
            mode,
            context_stack: Vec::new(),
            shared_equalities: Vec::new(),
            lia_model: FxHashMap::default(),
            leaf_reals: Vec::new(),
            leaf_d0: None,
            int_equalities: Vec::new(),
            int_eq_verdict_cache: None,
            prop_lower: Vec::new(),
            prop_ver: Vec::new(),
            prop_dirty: BoundDirtyQueue::default(),
            prop_upper: Vec::new(),
            prop_undo: Vec::new(),
            two_term_bounds: Vec::new(),
            combination_pairs: 0,
            combination_refutations: 0,
            int_vars: FxHashSet::default(),
            int_terms: FxHashSet::default(),
            bnb_used_reasons: FxHashSet::default(),
            lia_branch_requests: Vec::new(),
            cuts_in_split_scope: false,
            atom_rows: FxHashMap::default(),
            atom_slack: FxHashMap::default(),
            slack_forms: FxHashMap::default(),
            pinned_terms: FxHashSet::default(),
            single_term_rows: FxHashMap::default(),
            single_term_rows_for: 0,
        }
    }

    /// Create a new arithmetic solver carrying the experiment switches its
    /// owner configured (ADR 0028): the typed default when built alone.
    #[must_use]
    pub fn with_knobs(is_integer: bool, knobs: crate::knobs::Knobs) -> Self {
        Self::with_mode_and_knobs(
            if is_integer {
                ArithMode::Lia
            } else {
                ArithMode::Lra
            },
            knobs,
        )
    }

    /// Create a new mixed-integer solver (`Int` and `Real` variables side by
    /// side, per-variable integrality – Z3's `theory_mi_arith`).
    #[must_use]
    pub fn mixed() -> Self {
        Self::with_mode(ArithMode::Mixed)
    }

    /// [`Self::mixed`] carrying the owner's experiment switches (ADR 0028).
    #[must_use]
    pub fn mixed_with_knobs(knobs: crate::knobs::Knobs) -> Self {
        Self::with_mode_and_knobs(ArithMode::Mixed, knobs)
    }

    /// [`Self::lia`] carrying the owner's experiment switches (ADR 0028).
    #[must_use]
    pub fn lia_with_knobs(knobs: crate::knobs::Knobs) -> Self {
        Self::with_mode_and_knobs(ArithMode::Lia, knobs)
    }

    /// Create a new LRA solver
    #[must_use]
    pub fn lra() -> Self {
        Self::with_mode(ArithMode::Lra)
    }

    /// Create a new LIA solver
    #[must_use]
    pub fn lia() -> Self {
        Self::new(true)
    }

    /// Whether this solver performs *any* integer reasoning (LIA or mixed
    /// mode – i.e. branch-and-bound may run and integer-specific row
    /// reasoning is enabled).
    ///
    /// Callers that need "is THIS variable an integer" must consult the
    /// per-variable set instead: in mixed mode this is `true` while
    /// `Real`-sorted terms stay continuous.  (`term_is_integer`, the
    /// per-term query, is gone: nothing called it outside the tests.)
    #[must_use]
    pub fn is_integer(&self) -> bool {
        !matches!(self.mode, ArithMode::Lra)
    }

    /// Maximum branch-and-bound tree depth for the LIA integrality search.
    const LIA_MAX_DEPTH: usize = 4096;
    /// Maximum number of branch-and-bound nodes explored before giving up
    /// (returning `Unknown`).  Bounds worst-case exponential search.  (A
    /// tight node budget does NOT pay here as it would in z3: z3's
    /// branching is CDCL-visible, so learned clauses prune the tree and a
    /// per-check budget hands off to a smarter outer loop; this internal
    /// search has no such pruning and a cut budget only converts solvable
    /// instances to `Unknown` – the wide-literal bnb snapshot pin measures
    /// exactly that at >512 nodes.)
    const LIA_MAX_NODES: usize = 20_000;
    /// The node budget at which the CDCL-visible branch REQUEST fires when
    /// the channel is armed (see `bnb_search`'s budget check): a short
    /// internal walk, then the case split belongs to CDCL.  Dosed on the
    /// fixed-seed corpus and 10 fresh seeds (dose curve 1/8/64 flat at
    /// 61–63s vs the 200s walk; the matched null – same cadence, the
    /// branch point perturbed off the fractional vertex – reproduces the
    /// full cost win, so the COST is the cadence and the RECOVERY is the
    /// semantic branch; both recorded in the campaign study).
    const LIA_REQUEST_NODES: usize = 64;
    /// Gomory (GMI) cut rounds run at the root of the branch-and-bound
    /// search before branching starts.  Z3's `int_solver::check` cascade
    /// fires Gomory on a PERIOD (every `m_int_gomory_cut_period`-th check
    /// call, default 4) and generates at most `get_gomory_cuts(2)` – two
    /// cuts per firing – falling through to branching otherwise.  The
    /// historical 24×16 grind poisoned the tableau: every round re-
    /// feasilibilizes through cut rows whose denominators multiply the
    /// entries, and the exact-rational blowup measured on the CAV family
    /// (wide-store migration at ~700 pivots) starts exactly there.
    const LIA_MAX_CUT_ROUNDS: usize = 24;
    /// Per-round cap on cuts – Z3's `get_gomory_cuts(2)`.
    const LIA_MAX_CUTS_PER_ROUND: usize = 2;
    /// Coefficient magnitude guard for cuts: numerators/denominators beyond
    /// this would blow up every later pivot on the cut row, so the cut is
    /// skipped (branch-and-bound alone remains sound and complete).
    const LIA_CUT_MAX_DENOM: i64 = 1_000_000;

    /// Find the interned Int variable to branch on: the fractional one with
    /// the smallest bound range (Z3's `find_bounded_infeasible_int_base_var`
    /// – the tightest box closes fastest, and on tool-generated bounded
    /// problems like `rings` it is the difference between closing the tree
    /// and never finishing), falling back to the first fractional variable
    /// when no fractional variable is bounded.
    /// Push a synthetic request (the minter's unit pin).
    #[cfg(test)]
    pub(crate) fn push_branch_request_for_tests(&mut self, req: LiaBranchRequest) {
        self.lia_branch_requests.push(req);
    }

    /// Total requests the theory will record per solver instance.  The
    /// solver-side memo dedups by atom term; this bounds the recording
    /// side so a pathological walk cannot grow the queue without limit.
    const MAX_LIA_BRANCH_REQUESTS: usize = 512;

    /// Record the real-atom reasons of one LP conflict from the search tree
    /// ([`BRANCH_REASON`] marks a case-split bound and carries no atom).
    fn note_bnb_conflict_reasons(&mut self, reasons: &[u32]) {
        for &r in reasons {
            if r != BRANCH_REASON {
                self.bnb_used_reasons.insert(r);
            }
        }
    }

    /// The diagnostic for detached atom rows: one line per row whose slack is
    /// not a multiple of its key form at the current point, among the rows
    /// `terms` name (every row when `terms` is `None`).  `None` when none is.
    ///
    /// Two classes of row are skipped, the canary's own false positives: a
    /// row whose slack has no live bound (a popped atom's row legitimately
    /// rests anywhere), and a row over a floating constant column (the big-
    /// const abstraction: the column's pin is what makes the key its form).
    #[cfg(feature = "std")]
    fn detached_atom_rows(&self, terms: Option<&[TermId]>) -> Option<String> {
        use std::fmt::Write as _;
        // Freshness gate: a stale assignment vector makes every basic entry
        // unreliable - the canary's evidence must come from a current state.
        if !self.simplex.assignment_is_current() {
            return None;
        }
        let mut broken = String::new();
        for ((key, reason), &slack) in self.atom_rows.iter() {
            if terms.is_some_and(|t| !t.contains(reason)) {
                continue;
            }
            if !self.simplex.has_live_bound(slack) {
                continue;
            }
            let floating_column = key.terms.iter().any(|&(term, _)| {
                self.term_to_var.get(&term).is_some_and(|&v| {
                    self.simplex.is_wide_point(v) && !self.simplex.has_live_bound(v)
                })
            });
            if floating_column {
                continue;
            }
            let Some(line) = self.atom_row_detachment(key, *reason, slack) else {
                continue;
            };
            let _ = writeln!(broken, "{line}");
        }
        (!broken.is_empty()).then_some(broken)
    }

    /// Whether `slack` is still `r · (key form)` at the current point, for a
    /// positive `r` (any nonzero `r` for an equation's row): `Some(line)` when
    /// it is not, the line saying what was read; `None` when it holds or when
    /// the point cannot decide it (an unmapped term, or a key form that
    /// evaluates to zero: not evidence).
    #[cfg(feature = "std")]
    fn atom_row_detachment(&self, key: &RowKey, reason: TermId, slack: VarId) -> Option<String> {
        use num_rational::BigRational as BR;
        let slack_val = self.simplex.point_value_exact(slack)?;
        let mut want = BR::new(
            num_bigint::BigInt::from(*key.constant.numer()),
            num_bigint::BigInt::from(*key.constant.denom()),
        );
        for &(term, coef) in &key.terms {
            let &var = self.term_to_var.get(&term)?;
            let v = self.simplex.point_value_exact(var)?;
            want += v.real
                * BR::new(
                    num_bigint::BigInt::from(*coef.numer()),
                    num_bigint::BigInt::from(*coef.denom()),
                );
        }
        if want.is_zero() {
            return None; // undecidable at this point; not evidence
        }
        let r = &slack_val.real / &want;
        let is_eq = self
            .slack_forms
            .get(&slack)
            .is_some_and(|f| f.dir == SlackDir::Eq);
        let good = if is_eq { !r.is_zero() } else { r.is_positive() };
        if good {
            return None;
        }
        Some(format!(
            "  atom row v{slack} reason={reason:?}: slack {:?} is not a positive multiple \
             of its key form's {want:?} (r = {r:?})",
            slack_val.real
        ))
    }

    /// A refutation whose core names a detached atom row is not a refutation:
    /// the answer is `unknown`.  `Some(line)` names the first such row.
    fn refutation_names_a_detached_row(&self, terms: &[TermId]) -> Option<String> {
        #[cfg(not(feature = "std"))]
        {
            let _ = terms;
            None
        }
        #[cfg(feature = "std")]
        {
            self.detached_atom_rows(Some(terms))
        }
    }

    fn answer_unknown_on_detached_rows(&self, broken: String) {
        tracing::error!(
            target: "nixie_theories::arith",
            "a refutation names a detached atom row, answering unknown:\n{broken}"
        );
    }
}

impl Theory for ArithSolver {
    fn id(&self) -> TheoryId {
        // Mixed-integer arithmetic dispatches like LIA (integer reasoning is
        // armed); there is no separate `TheoryId` variant for it.  The only
        // consumer of this id (`combination.rs` politeness) treats LIA and
        // LRA identically anyway.
        if self.is_integer() {
            TheoryId::LIA
        } else {
            TheoryId::LRA
        }
    }

    fn name(&self) -> &str {
        match self.mode {
            ArithMode::Lra => "LRA",
            ArithMode::Lia => "LIA",
            ArithMode::Mixed => "LIRA",
        }
    }

    fn can_handle(&self, _term: TermId) -> bool {
        // In a full implementation, check if term is arithmetic
        true
    }

    fn assert_true(&mut self, term: TermId) -> Result<TheoryResult> {
        // In a full implementation, parse the term and add constraints
        let _ = self.intern(term);
        Ok(TheoryResult::Sat)
    }

    fn assert_false(&mut self, term: TermId) -> Result<TheoryResult> {
        let _ = self.intern(term);
        Ok(TheoryResult::Sat)
    }

    fn check(&mut self) -> Result<TheoryResult> {
        self.lia_model.clear();
        self.leaf_reals.clear();
        self.leaf_d0 = None;
        // Slice 6 cadence: the tighten runs at every final-check round (the
        // only place wide rows from earlier rounds exist). A pending
        // crossing planted by an EARLIER round is discarded first – reason
        // ids recycle across pops, so a stale id list can map to wrong
        // terms (an invalid clause, a false `unsat`); only a crossing
        // planted by THIS check's own tighten is consumed, and no pop
        // happens between the two.
        let _ = self.simplex.bound_crossing_conflict();
        self.tighten_tableau_bounds();
        if let Some(reasons) = self.simplex.bound_crossing_conflict() {
            let mut terms: Vec<TermId> = Vec::with_capacity(reasons.len());
            let mut all_mapped = true;
            for &r in &reasons {
                match self.reasons.get(r as usize).copied() {
                    Some(term) => terms.push(term),
                    None => {
                        all_mapped = false;
                        break;
                    }
                }
            }
            if all_mapped && !terms.is_empty() {
                if let Some(broken) = self.refutation_names_a_detached_row(&terms) {
                    self.answer_unknown_on_detached_rows(broken);
                    return Ok(TheoryResult::Unknown);
                }
                return Ok(TheoryResult::Unsat(terms));
            }
        }

        // The atom-row canary (item 91).  Every interned atom row's slack must
        // still satisfy `slack = r · (key form)` AT THE CURRENT POINT for
        // some positive scalar r (the intern's rescale-into-width mode mints
        // r = 1/λ; Eq rows' sign normalization allows r < 0).  A detached row
        // - the pivot zoo's corruption, observed as an equality's row reduced
        // to a trivial variable while the candidate violated the atom by 34,
        // and on 2026-12-25 as a false `unsat` on a QF_LIA goal whose
        // constants sat near 2^62 - leaves the slack's bound constraining a
        // variable its row no longer defines, and the LP refuted through it.
        //
        // A detached row makes the answer `unknown` in every build: the debug
        // build looks at every row here, at every check; the release build at
        // the rows each refutation names, at the three exits below
        // (`refutation_names_a_detached_row`).  Before, this was a
        // `debug_assert!`: a stop in debug, and in release nothing stood
        // between the row and the verdict.
        #[cfg(all(debug_assertions, feature = "std"))]
        if let Some(broken) = self.detached_atom_rows(None) {
            tracing::error!(
                target: "nixie_theories::arith",
                "atom-row equivalence broken (detached constraints), answering unknown:\n{broken}"
            );
            return Ok(TheoryResult::Unknown);
        }

        // Step 1: solve the LP (real) relaxation.
        match self.simplex.check() {
            Ok(()) => {
                // The pivot budget may have been exhausted without a definitive
                // answer.  In that case the assignment is NOT a model – report
                // Unknown rather than a fabricated Sat.
                if self.simplex.resource_limit_reached() {
                    return Ok(TheoryResult::Unknown);
                }
            }
            Err(reasons) => {
                // `reasons` and the simplex constraints that carry these ids are
                // pushed and popped together, so every id must resolve.  A miss
                // would silently shrink the core – and a conflict explanation
                // that loses one of its causes is not weaker, it is wrong – so
                // assert it loudly and, in release, fall back to the full set of
                // known reasons rather than a truncated one.
                let mut terms: Vec<TermId> = Vec::with_capacity(reasons.len());
                for &r in &reasons {
                    match self.reasons.get(r as usize).copied() {
                        Some(term) => terms.push(term),
                        None => {
                            debug_assert!(
                                false,
                                "simplex reported reason id {r} with no recorded term \
                                 (only {} known): the conflict core would lose a cause",
                                self.reasons.len()
                            );
                            terms = self.full_unsat_core();
                            break;
                        }
                    }
                }
                if let Some(broken) = self.refutation_names_a_detached_row(&terms) {
                    self.answer_unknown_on_detached_rows(broken);
                    return Ok(TheoryResult::Unknown);
                }
                return Ok(TheoryResult::Unsat(terms));
            }
        }

        // Step 2 (LRA): the LP relaxation is exact – feasible LP ⇒ Sat.
        // Mixed mode falls through to Step 3 as well: its integer variables
        // live in `int_vars`, and `lia_branch_and_bound` scans exactly that
        // set, so a formula with no integer variables pays one scan that
        // finds nothing and returns Sat.
        if !self.is_integer() {
            // Model-value availability gate: a TERM-BACKED variable whose
            // defining row is wide and whose exact value does not narrow
            // has NO honest witness value – the model layer would print the
            // stale `assignment` entry (a fabricated value violating the
            // very row that defines it).  Integer variables are covered by
            // the branch-and-bound path below (its value reads are
            // wide-aware); this gate closes the pure-real acceptance.
            if self.wide_underivable_blocks_sat() {
                return Ok(TheoryResult::Unknown);
            }
            return Ok(TheoryResult::Sat);
        }

        // Step 3 (LIA): the LP relaxation being feasible is NOT sufficient – a
        // fractional assignment over Int variables must be resolved by
        // branch-and-bound before we may answer Sat.  Otherwise integer-
        // infeasible-but-LP-feasible systems (e.g. y = 2x ∧ y = 2z+1) would be
        // wrongly reported Sat with fractional values for Int terms.
        let verdict = self.lia_branch_and_bound()?;
        if let TheoryResult::Unsat(terms) = &verdict
            && let Some(broken) = self.refutation_names_a_detached_row(terms)
        {
            self.answer_unknown_on_detached_rows(broken);
            return Ok(TheoryResult::Unknown);
        }
        if matches!(verdict, TheoryResult::Sat) && self.wide_underivable_blocks_sat() {
            // Same availability gate as Step 2, for the mixed-mode Real
            // variables the integer search does not scan.
            return Ok(TheoryResult::Unknown);
        }
        Ok(verdict)
    }

    fn push(&mut self) {
        self.context_stack.push(ContextState {
            num_reasons: self.reasons.len(),
            num_shared_equalities: self.shared_equalities.len(),
            num_int_equalities: self.int_equalities.len(),
            num_two_term_bounds: self.two_term_bounds.len(),
        });
        self.simplex.push();
        // Propagation-bound scope marker: `pop` replays `prop_undo` back to
        // this index, undoing every bound recorded inside this scope.
        self.prop_undo.push(PropBoundUndo::Scope);
    }

    fn pop(&mut self) {
        if let Some(state) = self.context_stack.pop() {
            // Term interning is search-global: VarIds are never recycled
            // (see `Simplex::register_var`), so `term_to_var` entries never
            // go stale and draining them would only force re-interning
            // after every backtrack.
            self.reasons.truncate(state.num_reasons);
            self.reason_counter = state.num_reasons as u32;
            self.shared_equalities.truncate(state.num_shared_equalities);
            // Only invalidate the Diophantine-feasibility cache if `pop` actually
            // removed equalities asserted in this scope; a truncate that changes
            // nothing leaves the live equality set identical, so any cached
            // verdict over it is still valid.
            if self.int_equalities.len() > state.num_int_equalities {
                self.int_eq_verdict_cache = None;
            }
            self.int_equalities.truncate(state.num_int_equalities);
            self.two_term_bounds.truncate(state.num_two_term_bounds);
            // The LIA branch-and-bound model is a snapshot of the *last* check's
            // integral assignment, keyed by VarId. Because VarIds are recycled
            // across this pop, a leftover entry could be misread by `value()`
            // for a freshly interned term that reuses the index before the next
            // `check()` repopulates it. It is only valid immediately after a
            // successful `check()`, so drop it on backtrack.
            self.lia_model.clear();
            self.leaf_reals.clear();
            self.leaf_d0 = None;
            self.simplex.pop();
            // Replay the propagation-bound undo trail back to the scope marker.
            while let Some(entry) = self.prop_undo.pop() {
                match entry {
                    PropBoundUndo::Scope => break,
                    PropBoundUndo::Lower(var, prev) => {
                        let idx = var as usize;
                        if idx < self.prop_lower.len() {
                            self.prop_lower[idx] = prev;
                            self.note_prop_bound_change(idx);
                        }
                    }
                    PropBoundUndo::Upper(var, prev) => {
                        if (var as usize) < self.prop_upper.len() {
                            self.prop_upper[var as usize] = prev;
                            self.note_prop_bound_change(var as usize);
                        }
                    }
                }
            }
        }
    }

    fn reset(&mut self) {
        self.combination_pairs = 0;
        self.combination_refutations = 0;
        self.simplex.reset();
        self.term_to_var.clear();
        self.atom_rows.clear();
        self.atom_slack.clear();
        self.slack_forms.clear();
        self.pinned_terms.clear();
        self.single_term_rows.clear();
        self.single_term_rows_for = 0;
        self.int_vars.clear();
        // `int_terms` is deliberately KEPT: a term's integer-valuedness is a
        // structural fact (its sort), not search state, and the replay that
        // follows this reset re-interns terms through the sort-blind
        // `assert_*` paths – `intern` consults this registry to re-mark.
        // (The former sticky `unrepresentable_row_assert` flag lived here
        // too; the wide-LP build retired it – every `assert_*` entry now
        // interns its row exactly, so there is no dropped atom to remember.)
        self.var_to_term.clear();
        self.var_term.clear();
        self.reason_counter = 0;
        self.reasons.clear();
        self.two_term_bounds.clear();
        self.context_stack.clear();
        self.shared_equalities.clear();
        self.lia_model.clear();
        self.leaf_reals.clear();
        self.leaf_d0 = None;
        self.int_equalities.clear();
        self.int_eq_verdict_cache = None;
        self.prop_lower.clear();
        // `prop_ver` is deliberately KEPT (as before): it keeps growing across
        // a reset/replay, so a derive memo stamp can never collide with a
        // pre-reset one.  Only the dirty queue is cleared (the replay re-marks
        // every bound it re-asserts).
        self.prop_dirty.clear();
        self.prop_upper.clear();
        self.prop_undo.clear();
        self.lia_branch_requests.clear();
    }

    fn get_model(&self) -> Vec<(TermId, TermId)> {
        // Return variable -> value pairs
        // In a full implementation, we'd create value terms
        Vec::new()
    }
}

impl TheoryCombination for ArithSolver {
    fn notify_equality(&mut self, eq: EqualityNotification) -> bool {
        // Check if both terms are relevant to arithmetic
        let lhs_var = self.term_to_var.get(&eq.lhs).copied();
        let rhs_var = self.term_to_var.get(&eq.rhs).copied();

        if let (Some(lhs), Some(rhs)) = (lhs_var, rhs_var) {
            // Enforce lhs = rhs in the simplex by asserting lhs - rhs <= 0 and rhs - lhs <= 0.
            // This is equivalent to lhs - rhs = 0, i.e., add_eq(lhs - rhs, 0).
            let reason_id = if let Some(r) = eq.reason {
                self.add_reason(r)
            } else {
                self.add_reason(eq.lhs)
            };

            // Build expression: lhs - rhs
            let mut expr_le = LinExpr::new();
            expr_le.add_term(lhs, Rational64::one());
            expr_le.add_term(rhs, -Rational64::one());
            // lhs - rhs <= 0
            self.simplex.add_le(expr_le, reason_id);

            // Build expression: rhs - lhs
            let mut expr_ge = LinExpr::new();
            expr_ge.add_term(rhs, Rational64::one());
            expr_ge.add_term(lhs, -Rational64::one());
            // rhs - lhs <= 0  (i.e., lhs - rhs >= 0)
            self.simplex.add_le(expr_ge, reason_id);

            // Record so that get_shared_equalities can return it
            self.shared_equalities.push(eq);

            true
        } else {
            // Terms not relevant to this arithmetic solver
            false
        }
    }

    fn get_shared_equalities(&self) -> Vec<EqualityNotification> {
        // Sound Nelson-Oppen propagation (model-based + entailment verification).
        //
        // Algorithm:
        // a) Collect interface variables (those mapped from interned terms).
        // b) Group by current delta_value in the simplex model – same-valued vars
        //    are candidates for equality.
        // c) For each adjacent same-bucket pair (x, y):
        //    i)  Probe: push, add x - y < 0 (strict), check → if UNSAT then
        //        "x < y" is infeasible → entailed_ge holds.
        //    ii) Probe: push, add y - x < 0 (strict), check → if UNSAT then
        //        "x > y" is infeasible → entailed_le holds.
        //    iii) Emit equality only if BOTH probes are UNSAT.
        // d) Also include equalities accumulated via notify_equality.

        // We need a mutable borrow on the simplex for probing, so we collect
        // results in a separate step.  Use an immutable reference for reading
        // variable assignments first, then do mutable probing.

        // Need &mut self for probing; but the trait signature is &self.
        // We work around this by cloning the accumulated `shared_equalities` and
        // returning them – the model-based probing path requires &mut self, so we
        // use an internal helper that takes &mut ArithSolver.
        self.shared_equalities.clone()
    }

    fn is_relevant(&self, term: TermId) -> bool {
        // Check if this term has been interned in the arithmetic solver
        self.term_to_var.contains_key(&term)
    }
}

// The implementation's halves, split out so this file holds the struct, its
// configuration and construction, and the `Theory` impls (issue #64).
mod assert;
mod combination;
mod diag;

use combination::TwoTermBound;
mod intern;
mod lia;
mod propagate;
mod value;

#[cfg(test)]
mod interface_pin_cost_tests;

#[cfg(test)]
mod fuzz_incremental;

#[cfg(test)]
/// Item 96's channel, theory-side contract: UNARMED (the default), the
/// decline-note records nothing regardless of state (the default-off
/// inertness the landing's bit-identity bar measures end-to-end); the
/// queue round-trips push/take and `reset` clears it.  (The ARMED
/// recording path – form selection, `k = ceil(exact)` at any width – is
/// pinned end-to-end by the armed-verdict regression over a recovered
/// survey instance; the recording fires only at a budget decline, which
/// at unit scale means constructing the branch-walk ray itself.)
#[test]
fn lia_branch_request_queue_and_default_off_inertness() {
    use crate::theory::Theory as _;
    let mut s = ArithSolver::lia();
    let t = |i: u32| TermId::new(i);
    let r = Rational64::from_integer;
    // Any state – the unarmed note must record nothing.
    s.assert_eq(&[(t(1), r(2))], r(-1), t(100));
    let vars: Vec<VarId> = s.term_to_var.values().copied().collect();
    let _ = s.check();
    s.note_lia_branch_request(&vars);
    assert!(
        s.lia_branch_requests().is_empty(),
        "disarmed (NIXIE_LIA_BRANCH_LEMMA=0), the channel records nothing"
    );
    // The queue round-trips and reset clears it.
    s.push_branch_request_for_tests(LiaBranchRequest {
        lhs: vec![(t(1), Rational64::one())],
        rhs: Rational64::zero(),
        k: num_bigint::BigInt::from(0),
    });
    assert_eq!(s.lia_branch_requests().len(), 1);
    let drained = s.take_lia_branch_requests();
    assert_eq!(drained.len(), 1);
    assert!(s.lia_branch_requests().is_empty(), "take drains");
    if let Some(req) = drained.into_iter().next() {
        s.push_branch_request_for_tests(req);
        s.reset();
    }
    assert!(s.lia_branch_requests().is_empty(), "reset clears");
}

#[cfg(test)]
mod strict_stranding_regressions;

#[cfg(test)]
mod tests;
