//! Set model synthesis and the shared set-value evaluator.
//!
//! Two jobs, one module:
//!
//! * [`extract_set_model`] runs at model-build time, after the
//!   arithmetic / bit-vector / string passes have pinned the element
//!   values. It reads the final SAT assignment of every membership atom,
//!   the arithmetic value of every `set.card` term, and the equality /
//!   subset relations the reduction related, and synthesizes a **faithful
//!   finite value** for each set-sorted term: ground members from the
//!   member atoms, plus – where a cardinality target demands more elements
//!   than the ground part supplies – freshly minted elements, one pool per
//!   equivalence class of set terms, propagated along committed subset
//!   edges. This is the eager-reduction analogue of Z3's
//!   `theory_finite_set_size::init_model`, which materializes each slack
//!   region as a `set.unique` set of fresh elements and unions it into
//!   every set variable true in that region's signature.
//! * [`SetView`] is the evaluator both `(get-value)`/`(get-model)` folding
//!   (`Model::eval`) and the model-verification soundness
//!   gate (`Solver::eval_in_model_outcome`) use to answer set queries
//!   against a built model: membership, cardinality, subset, and the value
//!   of a set term as a canonical `set.union`-of-`set.singleton` term.
//!
//! # Soundness posture
//!
//! Synthesis is **verified before it is published**: after building values
//! for one element sort's family of set terms, every recorded cardinality
//! target, committed equality, committed subset and committed membership
//! atom is re-checked against the synthesized values, and on any mismatch
//! the whole sort's entries are rolled back. A declined sort leaves its
//! sets unassigned, which every consumer reads as *undetermined* – the
//! same honest non-answer these queries gave before this module existed –
//! so a synthesis bug can never publish a model that contradicts the
//! assertions. The verification gate, which becomes set-aware together
//! with this module, is the second, independent line of defense.
//!
//! Every walk in this module is iterative (explicit stacks): set terms are
//! user input and may nest arbitrarily.

use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::sort::{SortId, SortKind};
use num_rational::Rational64;

use super::reduction::{ModelSurvey, SetCaps, survey_for_model};
use crate::arithmetic::ArithSolver;
use crate::goal::ModelSink;
use nixie_sat::LBool;

/// Theory-level comparison/equality constraint view for set model synthesis.
#[derive(Debug, Clone, Copy)]
pub enum AtomConstraint {
    /// `lhs = rhs`.
    Eq(TermId, TermId),
    /// `lhs < rhs`.
    Lt(TermId, TermId),
    /// `lhs <= rhs`.
    Le(TermId, TermId),
    /// `lhs > rhs`.
    Gt(TermId, TermId),
    /// `lhs >= rhs`.
    Ge(TermId, TermId),
}

/// Orchestrator read view for finite-set and relation model synthesis
/// (ADR 0027, ADR 0030).
pub trait SetModelHost {
    /// Whether the set reduction flagged unconstrained set terms.
    fn set_terms_unconstrained(&self) -> bool;
    /// The asserted formulas.
    fn assertions(&self) -> &[TermId];
    /// Untouched original assertions kept for certification.
    fn certificate_assertions(&self) -> &[TermId];
    /// Lazily minted set disequality-witness roots.
    fn lazy_set_roots(&self) -> &[TermId];
    /// Reduction caps configured on the solver.
    fn set_caps(&self) -> SetCaps;
    /// Read-only access to the arithmetic solver's model values.
    fn arith(&self) -> &ArithSolver;
    /// Purification proxy for `term`, if arithmetic purification abstracted it.
    fn purify_proxy_of(&self, term: TermId) -> Option<TermId>;
    /// Original term behind a purification proxy `term`, if any.
    fn purify_original_of(&self, term: TermId) -> Option<TermId>;
    /// Non-Bool `ite` definition `(cond, then_b, else_b)` for `term`, if any.
    fn ite_def(&self, term: TermId) -> Option<(TermId, TermId, TermId)>;
    /// The SAT assignment of `atom`, if `atom` has a SAT variable.
    fn sat_atom_value(&self, atom: TermId) -> Option<LBool>;
    /// Visit every SAT-encoded equality/comparison atom with its current
    /// SAT model assignment.
    fn for_each_constraint(&self, f: &mut dyn FnMut(LBool, AtomConstraint));
}

/// Driver binding a [`SetModelHost`] for set/relation model synthesis.
struct SetModelDriver<'a> {
    host: &'a dyn SetModelHost,
}

/// Synthesize set values into `model` through [`ModelSink`].
pub fn extract_set_model(
    host: &dyn SetModelHost,
    model: &mut dyn ModelSink,
    manager: &mut TermManager,
) {
    SetModelDriver { host }.extract_set_model(model, manager);
}

/// Compose relation compounds a query mentions that the assertion stack never did.
pub fn complete_rel_values(
    host: &dyn SetModelHost,
    survey: &ModelSurvey,
    model: &mut dyn ModelSink,
    manager: &mut TermManager,
) {
    SetModelDriver { host }.synthesize_rel_values(survey, model, manager);
}

/// Recompute query predicates from the installed sets.
pub fn complete_set_query(roots: &[TermId], model: &mut dyn ModelSink, manager: &mut TermManager) {
    let mut stack = roots.to_vec();
    let mut seen = FxHashSet::default();
    while let Some(term) = stack.pop() {
        if !seen.insert(term) {
            continue;
        }
        let Some(kind) = manager.get(term).map(|n| n.kind.clone()) else {
            continue;
        };
        stack.extend(nixie_core::ast::traversal::get_children(&kind));
        let mut view = SetView::new(model, manager);
        let value = match kind {
            TermKind::SetCard(set) => view.card(set).map(|n| (false, n)),
            TermKind::SetMember(element, set) => {
                view.member(element, set).map(|b| (true, i64::from(b)))
            }
            TermKind::SetSubset(a, b) => view.subset(a, b).map(|v| (true, i64::from(v))),
            _ => None,
        };
        if let Some((boolean, value)) = value {
            let value = if boolean {
                manager.mk_bool(value != 0)
            } else {
                manager.mk_int(num_bigint::BigInt::from(value))
            };
            model.set(term, value);
        }
    }
}

/// Cap on freshly minted elements per element sort: a cardinality target
/// demanding more than this many anonymous elements declines the sort
/// (rolled back to unassigned) rather than building a value nobody will
/// read. Also bounds the synthesized value terms' size.
const MAX_MINTED_ELEMENTS: usize = 4096;

/// Cap on enumerating a finite universe (`set.universe`, complements) into
/// explicit elements: `Bool` (2) always qualifies, narrow bit-vectors when
/// `2^w` fits; anything larger stays structural (membership still answers,
/// enumeration-based queries decline).
const MAX_UNIVERSE_ENUM: u64 = 1024;

// ======== Part 1: the shared evaluator ========

/// A read-only view over a built model that answers set questions.
pub struct SetView<'a> {
    model: &'a dyn ModelSink,
    manager: &'a TermManager,
    /// Memo for [`SetView::elements`]: `None` = not materializable.
    memo_elements: FxHashMap<TermId, Option<Vec<TermId>>>,
    /// Memo for [`SetView::element_value`].
    memo_value: FxHashMap<TermId, Option<TermId>>,
}

/// One step of the iterative [`SetView::elements`] walk: a compound set
/// term whose operands are being materialized.
struct ElemFrame {
    /// The compound set term being combined.
    term: TermId,
    /// Operand results live in `vals[base..]`.
    base: usize,
}

impl<'a> SetView<'a> {
    pub fn new(model: &'a dyn ModelSink, manager: &'a TermManager) -> Self {
        Self {
            model,
            manager,
            memo_elements: FxHashMap::default(),
            memo_value: FxHashMap::default(),
        }
    }

    /// The ground value of an element term, if the model pins one.
    ///
    /// A value is a constant term (numeric, bit-vector, string, field,
    /// IEEE-754, Boolean, datatype) or – for `Set (Set T)` elements – a
    /// canonical synthesized set-value term. Anything else (an unassigned
    /// variable, an opaque application) has no value here.
    pub fn element_value(&mut self, term: TermId) -> Option<TermId> {
        if let Some(hit) = self.memo_value.get(&term) {
            return *hit;
        }
        let out = self.compute_element_value(term);
        self.memo_value.insert(term, out);
        out
    }

    fn compute_element_value(&mut self, term: TermId) -> Option<TermId> {
        if let Some(entry) = self.model.get(term)
            && self.is_ground_value(entry)
        {
            return Some(entry);
        }
        if self.is_ground_value(term) {
            return Some(term);
        }
        None
    }

    /// Whether `t` can serve as an element value: a constant, or a
    /// canonical set-value term (nested-set elements).
    fn is_ground_value(&self, t: TermId) -> bool {
        matches!(
            self.manager.get(t).map(|d| &d.kind),
            Some(
                TermKind::True
                    | TermKind::False
                    | TermKind::IntConst(_)
                    | TermKind::RealConst(_)
                    | TermKind::BitVecConst { .. }
                    | TermKind::StringLit(_)
                    | TermKind::FfConst { .. }
                    | TermKind::FpLit { .. }
                    | TermKind::FpPlusInfinity { .. }
                    | TermKind::FpMinusInfinity { .. }
                    | TermKind::FpPlusZero { .. }
                    | TermKind::FpMinusZero { .. }
                    | TermKind::FpNaN { .. }
                    | TermKind::DtConstructor { .. }
                    | TermKind::SetEmpty(_)
                    | TermKind::SetSingleton(_)
                    | TermKind::SetUnion(_, _)
            )
        )
    }

    /// The truth of a Boolean term as recorded in the model, if recorded.
    fn committed_bool(&self, term: TermId) -> Option<bool> {
        let value = self.model.get(term)?;
        match self.manager.get(value).map(|d| &d.kind) {
            Some(TermKind::True) => Some(true),
            Some(TermKind::False) => Some(false),
            _ => None,
        }
    }

    /// The sorted, distinct element values of a set term, when it can be
    /// written as a finite list.
    ///
    /// `None` is the honest non-answer: the universe (or a complement)
    /// over an infinite or unenumerated sort, or an operand with no value.
    pub fn elements(&mut self, term: TermId) -> Option<Vec<TermId>> {
        if let Some(hit) = self.memo_elements.get(&term) {
            return hit.clone();
        }
        // Driver with an explicit two-state frame stack, mirroring the
        // evaluator pattern of `model_eval.rs` for the same stack-safety
        // reason: user input may nest arbitrarily deep.
        enum Frame {
            Open(TermId),
            Combine(ElemFrame),
        }
        let mut frames: Vec<Frame> = vec![Frame::Open(term)];
        let mut vals: Vec<Option<Vec<TermId>>> = Vec::new();
        while let Some(frame) = frames.pop() {
            match frame {
                Frame::Open(t) => {
                    if let Some(hit) = self.memo_elements.get(&t) {
                        vals.push(hit.clone());
                        continue;
                    }
                    let Some(kind) = self.manager.get(t).map(|d| d.kind.clone()) else {
                        self.memo_elements.insert(t, None);
                        vals.push(None);
                        continue;
                    };
                    match kind {
                        TermKind::SetEmpty(_) => {
                            self.memo_elements.insert(t, Some(Vec::new()));
                            vals.push(Some(Vec::new()));
                        }
                        TermKind::SetSingleton(y) => {
                            let v = self.element_value(y).map(|val| vec![val]);
                            self.memo_elements.insert(t, v.clone());
                            vals.push(v);
                        }
                        // The universe stays structural in the read-only
                        // view: enumerating it needs term construction
                        // (synthesis does that via `universe_elements_of`).
                        // Membership still answers through the structural
                        // path below; cardinality of a universe declines.
                        TermKind::SetUniv(_) => {
                            self.memo_elements.insert(t, None);
                            vals.push(None);
                        }
                        // An opaque set (variable, application, select):
                        // its value is the model's entry, a canonical term.
                        TermKind::Var(_)
                        | TermKind::Apply { .. }
                        | TermKind::Select(_, _)
                        | TermKind::DtSelector { .. } => {
                            let v = self
                                .model
                                .get(t)
                                .and_then(|entry| self.parse_value_elements(entry));
                            self.memo_elements.insert(t, v.clone());
                            vals.push(v);
                        }
                        TermKind::Ite(cond, a, b) => {
                            // The condition is a Boolean the model recorded
                            // (the SAT assignment pins every encoded atom);
                            // without a recorded value the term has none.
                            let picked = match self.committed_bool(cond) {
                                Some(true) => Some(a),
                                Some(false) => Some(b),
                                None => None,
                            };
                            match picked {
                                None => {
                                    self.memo_elements.insert(t, None);
                                    vals.push(None);
                                }
                                Some(branch) => {
                                    let base = vals.len();
                                    frames.push(Frame::Combine(ElemFrame { term: t, base }));
                                    frames.push(Frame::Open(branch));
                                }
                            }
                        }
                        TermKind::SetUnion(a, b)
                        | TermKind::SetInter(a, b)
                        | TermKind::SetMinus(a, b) => {
                            let base = vals.len();
                            frames.push(Frame::Combine(ElemFrame { term: t, base }));
                            // Reverse order so `a` opens (and lands) first.
                            frames.push(Frame::Open(b));
                            frames.push(Frame::Open(a));
                        }
                        TermKind::SetComplement(inner) => {
                            let base = vals.len();
                            frames.push(Frame::Combine(ElemFrame { term: t, base }));
                            frames.push(Frame::Open(inner));
                        }
                        // A relation compound's value is whatever the
                        // cross-sort synthesis pass installed (its operands
                        // live in other element sorts, so it cannot be
                        // folded here); without an entry it is
                        // undetermined, never guessed.
                        TermKind::SetRelJoin(_, _)
                        | TermKind::SetRelProduct(_, _)
                        | TermKind::SetRelTranspose(_)
                        | TermKind::SetRelIden(_) => {
                            let v = self
                                .model
                                .get(t)
                                .and_then(|entry| self.parse_value_elements(entry));
                            self.memo_elements.insert(t, v.clone());
                            vals.push(v);
                        }
                        _ => {
                            self.memo_elements.insert(t, None);
                            vals.push(None);
                        }
                    }
                }
                Frame::Combine(ElemFrame { term: t, base }) => {
                    let parts = vals.split_off(base);
                    let combined = self.combine_elements(t, parts);
                    self.memo_elements.insert(t, combined.clone());
                    vals.push(combined);
                }
            }
        }
        vals.pop().flatten()
    }

    /// Combine a compound set's operand lists per its kind. Every input is
    /// normalized (sorted, distinct); every output is too.
    fn combine_elements(
        &mut self,
        term: TermId,
        parts: Vec<Option<Vec<TermId>>>,
    ) -> Option<Vec<TermId>> {
        let kind = self.manager.get(term).map(|d| d.kind.clone())?;
        match kind {
            TermKind::SetUnion(_, _) => {
                let mut out: Vec<TermId> = Vec::new();
                for part in parts {
                    out.extend(part?);
                }
                out.sort_unstable();
                out.dedup();
                Some(out)
            }
            TermKind::SetInter(_, _) => {
                let mut iter = parts.into_iter();
                let mut acc = iter.next()??;
                for part in iter {
                    let other = part?;
                    acc.retain(|v| other.contains(v));
                }
                Some(acc)
            }
            TermKind::SetMinus(_, _) => {
                let mut iter = parts.into_iter();
                let mut acc = iter.next()??;
                for part in iter {
                    let sub = part?;
                    acc.retain(|v| !sub.contains(v));
                }
                Some(acc)
            }
            TermKind::SetComplement(_) => {
                // Not materializable in the read-only view; membership
                // answers structurally.
                None
            }
            // Passthrough of the taken branch (chosen at open time).
            TermKind::Ite(_, _, _) => parts.into_iter().next().flatten(),
            _ => None,
        }
    }

    /// Membership of `element`'s value in `set`: concrete when the model
    /// determines both, `None` otherwise.
    pub fn member(&mut self, element: TermId, set: TermId) -> Option<bool> {
        let value = match self.element_value(element) {
            Some(v) => Some(v),
            None => match self.manager.get(element).map(|d| d.kind.clone()) {
                // An unvalued `choose(t)` – one that appears only in a
                // query, never in an assertion: its value is a member of
                // `t` whenever `t` is nonempty, so resolve through `t`'s
                // own value. An empty or unset `t` leaves it undetermined.
                Some(TermKind::SetChoose(t)) => self
                    .elements(t)
                    .and_then(|members| members.first().copied()),
                _ => None,
            },
        }?;
        self.member_value(value, set)
    }

    /// Membership of a *value* in `set`. Succeeds strictly more often than
    /// [`SetView::elements`]: complements and universes answer without a
    /// materializable list.
    ///
    /// Decomposes the set term into an AND/OR forest over leaf containment
    /// tests, with complement polarities folded into the children; the
    /// walk is iterative for the same depth-safety reason as everything
    /// else here.
    fn member_value(&mut self, value: TermId, set: TermId) -> Option<bool> {
        enum Frame {
            /// One AND/OR node: which operand terms still decide it, at
            /// which polarity, and the results landed so far.
            Node {
                /// AND (`∩`, `\`, passthrough) or OR (`∪`).
                conjunct: bool,
                children: Vec<(TermId, bool)>,
                next: usize,
                results: Vec<Option<bool>>,
            },
        }
        // The top frame's next move, computed by value so the frame
        // borrow ends before the state below mutates the stack.
        enum Step {
            /// Open this child next.
            Child(TermId, bool),
            /// The node is decided: combine its results.
            Combine(bool, Vec<Option<bool>>),
        }
        fn push_result(frames: &mut [Frame], v: Option<bool>) {
            match frames.last_mut() {
                Some(Frame::Node { results, .. }) => results.push(v),
                None => {}
            }
        }
        let mut frames: Vec<Frame> = Vec::new();
        // The root: a leaf answers directly; a compound opens a node. The
        // root's polarity is TRUE – "is the value a member" – with `false`
        // reserved for complemented subtrees (see `member_children`).
        if let Some(v) = self.open_member(value, set, true) {
            return Some(v);
        }
        let (conjunct, children) = member_children(set, true, self.manager)?;
        frames.push(Frame::Node {
            conjunct,
            children,
            next: 0,
            results: Vec::new(),
        });
        loop {
            let step = match frames.last_mut() {
                Some(Frame::Node {
                    conjunct,
                    children,
                    next,
                    results,
                }) => {
                    if *next < children.len() {
                        let (child, polarity) = children[*next];
                        *next += 1;
                        Step::Child(child, polarity)
                    } else {
                        Step::Combine(*conjunct, core::mem::take(results))
                    }
                }
                // Only a `Combine` empties the stack, and it returns; an
                // empty stack here means the driver lost its root.
                None => return None,
            };
            match step {
                Step::Child(child, polarity) => {
                    if let Some(v) = self.open_member(value, child, polarity) {
                        push_result(&mut frames, Some(v));
                    } else if let Some((c_conjunct, c_children)) =
                        member_children(child, polarity, self.manager)
                    {
                        frames.push(Frame::Node {
                            conjunct: c_conjunct,
                            children: c_children,
                            next: 0,
                            results: Vec::new(),
                        });
                    } else {
                        // Neither a decidable leaf nor a decomposable node.
                        push_result(&mut frames, None);
                    }
                }
                Step::Combine(conjunct, results) => {
                    let answer = if conjunct {
                        // AND: any false decides false; any residual None
                        // keeps the node undetermined.
                        if results.contains(&Some(false)) {
                            Some(false)
                        } else if results.contains(&None) {
                            None
                        } else {
                            Some(true)
                        }
                    } else {
                        // OR: any true decides true; any residual None
                        // keeps the node undetermined.
                        if results.contains(&Some(true)) {
                            Some(true)
                        } else if results.contains(&None) {
                            None
                        } else {
                            Some(false)
                        }
                    };
                    // Pop the finished node; the root's pop empties the
                    // stack, which is the loop's exit.
                    frames.pop();
                    match frames.last_mut() {
                        Some(Frame::Node {
                            results: parent, ..
                        }) => parent.push(answer),
                        None => return answer,
                    }
                }
            }
        }
    }

    /// A leaf membership test: `value ∈ (term at polarity)`.
    fn open_member(&mut self, value: TermId, term: TermId, polarity: bool) -> Option<bool> {
        // Fast path: a materializable set answers by containment.
        if let Some(elements) = self.elements(term) {
            return Some(elements.contains(&value) == polarity);
        }
        match self.manager.get(term).map(|d| d.kind.clone())? {
            TermKind::SetUniv(_) => Some(polarity),
            _ => None,
        }
    }

    /// Cardinality as a plain `i64`, when concretely determined and small
    /// enough (the callers' numeric domain is `Rational64`, and a
    /// materialized list never exceeds the caps above).
    pub fn card(&mut self, set: TermId) -> Option<i64> {
        nixie_core::stack_guard!(None);
        if let Some(elements) = self.elements(set) {
            return i64::try_from(elements.len()).ok();
        }
        match self.manager.get(set).map(|d| d.kind.clone())? {
            // A finite universe's size needs no enumeration, only the
            // sort's arithmetic.
            TermKind::SetUniv(set_sort) => {
                let size = self.universe_size(element_sort_of(self.manager, set_sort)?)?;
                i64::try_from(size).ok()
            }
            TermKind::SetComplement(inner) => {
                let inner_count = self.card(inner)?;
                let set_sort = self.manager.get(set)?.sort;
                let size = self.universe_size(element_sort_of(self.manager, set_sort)?)?;
                Some(i64::try_from(size).ok()? - inner_count)
            }
            _ => None,
        }
    }

    /// Subset between two set terms, when both sides are determined.
    pub fn subset(&mut self, a: TermId, b: TermId) -> Option<bool> {
        if a == b {
            return Some(true);
        }
        let (ea, eb) = (self.elements(a)?, self.elements(b)?);
        if eb.len() < ea.len() {
            return Some(false);
        }
        Some(ea.iter().all(|v| eb.contains(v)))
    }

    /// Set equality between two terms, when determined.
    pub fn set_eq(&mut self, a: TermId, b: TermId) -> Option<bool> {
        if a == b {
            return Some(true);
        }
        let (ea, eb) = (self.elements(a)?, self.elements(b)?);
        Some(ea == eb)
    }

    /// Read a canonical value term back into its sorted element list.
    fn parse_value_elements(&mut self, value: TermId) -> Option<Vec<TermId>> {
        let mut out: Vec<TermId> = Vec::new();
        let mut stack = vec![value];
        while let Some(t) = stack.pop() {
            match self.manager.get(t).map(|d| &d.kind) {
                Some(TermKind::SetEmpty(_)) => {}
                Some(TermKind::SetSingleton(v)) => out.push(*v),
                Some(TermKind::SetUnion(a, b)) => {
                    stack.push(*a);
                    stack.push(*b);
                }
                // Not a canonical value term.
                _ => return None,
            }
        }
        out.sort_unstable();
        out.dedup();
        Some(out)
    }

    /// The exact size of a finite element sort, when known and it fits a
    /// `u64`.
    fn universe_size(&self, sort: SortId) -> Option<u64> {
        universe_size_of(self.manager, sort)
    }
}

/// The inhabitants of a finite, small element sort (`Bool`, narrow
/// bit-vectors), as constant terms.
fn universe_elements_of(manager: &mut TermManager, set_sort: SortId) -> Option<Vec<TermId>> {
    let elem = element_sort_of(manager, set_sort)?;
    let size = universe_size_of(manager, elem)?;
    if size > MAX_UNIVERSE_ENUM {
        return None;
    }
    match manager.sorts.get(elem).map(|s| s.kind.clone()) {
        Some(SortKind::Bool) => Some(vec![manager.mk_true(), manager.mk_false()]),
        Some(SortKind::BitVec(width)) => {
            let mut out = Vec::with_capacity(size as usize);
            for v in 0..size {
                out.push(manager.mk_bitvec(num_bigint::BigInt::from(v), width));
            }
            Some(out)
        }
        _ => None,
    }
}

/// The exact size of a finite element sort, when known and it fits a `u64`.
fn universe_size_of(manager: &TermManager, sort: SortId) -> Option<u64> {
    match manager.sorts.get(sort).map(|s| &s.kind) {
        Some(SortKind::Bool) => Some(2),
        Some(SortKind::RoundingMode) => Some(5),
        Some(SortKind::BitVec(w)) => {
            if *w < 64 {
                Some(1u64 << *w)
            } else {
                None
            }
        }
        Some(SortKind::FiniteField(id)) => manager
            .sorts
            .field_desc(*id)
            .and_then(|d| u64::try_from(d.modulus().clone()).ok()),
        _ => None,
    }
}

/// The children of a membership node: which operand terms decide it, at
/// which polarity, and whether they conjoin or disjoin.
fn member_children(
    term: TermId,
    polarity: bool,
    manager: &TermManager,
) -> Option<(bool, Vec<(TermId, bool)>)> {
    match manager.get(term).map(|d| &d.kind) {
        Some(TermKind::SetUnion(a, b)) => Some((false, vec![(*a, polarity), (*b, polarity)])),
        Some(TermKind::SetInter(a, b)) => Some((true, vec![(*a, polarity), (*b, polarity)])),
        Some(TermKind::SetMinus(a, b)) => Some((true, vec![(*a, polarity), (*b, !polarity)])),
        Some(TermKind::SetComplement(inner)) => Some((true, vec![(*inner, !polarity)])),
        _ => None,
    }
}

fn element_sort_of(manager: &TermManager, set_sort: SortId) -> Option<SortId> {
    match manager.sorts.get(set_sort).map(|s| &s.kind) {
        Some(SortKind::Set(e)) => Some(*e),
        _ => None,
    }
}

// ======== Part 2: synthesis ========

/// A tiny union-find over set terms (equality classes of committed-equal
/// sets). Path-halving `find`; no ranks needed at these sizes.
#[derive(Default)]
struct Classes {
    parent: FxHashMap<TermId, TermId>,
}

impl Classes {
    fn new() -> Self {
        Self {
            parent: FxHashMap::default(),
        }
    }

    fn add(&mut self, t: TermId) {
        self.parent.entry(t).or_insert(t);
    }

    fn union(&mut self, a: TermId, b: TermId) {
        self.add(a);
        self.add(b);
        let (ra, rb) = (self.find(a), self.find(b));
        if ra != rb {
            self.parent.insert(ra, rb);
        }
    }

    fn find(&mut self, t: TermId) -> TermId {
        // Find the root.
        let mut root = t;
        while let Some(p) = self.parent.get(&root).copied()
            && p != root
        {
            root = p;
        }
        // Path halving, iteratively.
        let mut cur = t;
        while cur != root {
            let Some(p) = self.parent.get(&cur).copied() else {
                break;
            };
            if let Some(&grandparent) = self.parent.get(&p)
                && grandparent != p
            {
                self.parent.insert(cur, grandparent);
            }
            cur = p;
        }
        root
    }
}

/// Per-sort working state shared across the synthesis phases of
/// [`Solver::synthesize_sort`].
#[derive(Default)]
struct SortSynth {
    used: FxHashSet<TermId>,
    elem_values: FxHashMap<TermId, Option<TermId>>,
    member_true: Vec<(TermId, Vec<TermId>)>,
    minted_total: usize,
    target: FxHashMap<TermId, i64>,
    ground: FxHashMap<TermId, Vec<TermId>>,
    classes: Classes,
    eq_true: Vec<(TermId, TermId)>,
    eq_false: Vec<(TermId, TermId)>,
    subset_true: Vec<(TermId, TermId)>,
    subset_false: Vec<(TermId, TermId)>,
    peers: FxHashMap<TermId, Vec<TermId>>,
    values: FxHashMap<TermId, Option<Vec<TermId>>>,
    fresh: FxHashMap<TermId, Vec<TermId>>,
    ite_branch: FxHashMap<TermId, TermId>,
    order: Vec<TermId>,
}

/// Choose-valuation constraints gathered before the choose search runs.
struct ChooseContext {
    committed_members: FxHashMap<(TermId, TermId), Option<bool>>,
    excluded: FxHashMap<TermId, FxHashSet<TermId>>,
    pinned: FxHashMap<TermId, Option<TermId>>,
    int_sort: SortId,
    chooses_here: Vec<(TermId, TermId)>,
    proxy_of: FxHashMap<TermId, TermId>,
    choose_constraints: Vec<AtomConstraint>,
    fixed: FxHashMap<TermId, FixedSide>,
}

fn synth_peers_of(t: TermId, peers: &FxHashMap<TermId, Vec<TermId>>) -> Vec<TermId> {
    peers
        .values()
        .find(|v| v.contains(&t))
        .cloned()
        .unwrap_or_else(|| vec![t])
}

fn grow_set(
    set: TermId,

    v: TermId,

    class: &[TermId],

    classes: &mut Classes,

    values: &mut FxHashMap<TermId, Option<Vec<TermId>>>,

    fresh: &mut FxHashMap<TermId, Vec<TermId>>,

    used: &mut FxHashSet<TermId>,

    keep: &FxHashSet<TermId>,
) -> bool {
    let Some(members) = values.get(&set).cloned().flatten() else {
        return false;
    };

    if members.contains(&v) {
        return false;
    }

    let rep = classes.find(set);

    // In place of a minted member no choose took.

    let minted_pool = fresh.get(&rep).cloned().unwrap_or_default();

    let replaced = members
        .iter()
        .copied()
        .find(|m| minted_pool.contains(m) && !keep.contains(m));

    for peer in class {
        if let Some(Some(list)) = values.get_mut(peer) {
            match replaced {
                Some(old) => list.iter_mut().for_each(|x| {
                    if *x == old {
                        *x = v;
                    }
                }),

                None => list.push(v),
            }

            list.sort_unstable();

            list.dedup();
        }
    }

    if let Some(old) = replaced {
        used.remove(&old);

        if let Some(pool) = fresh.get_mut(&rep) {
            pool.retain(|x| *x != old);

            pool.push(v);

            pool.sort_unstable();

            pool.dedup();
        }
    }

    true
}

impl SetModelDriver<'_> {
    fn extract_set_model(&self, model: &mut dyn ModelSink, manager: &mut TermManager) {
        if tracing::enabled!(target: "nixie_solver::model", tracing::Level::DEBUG) {
            tracing::debug!(target: "nixie_solver::model",
                "[set-model] extract: unconstrained={} assertions={}",
                self.host.set_terms_unconstrained(),
                self.host.assertions().len()
            );
        }
        if self.host.set_terms_unconstrained() {
            // The honesty gate will discard this model; nothing here can
            // make a cardinality resting on unreduced terms faithful.
            return;
        }
        if self.host.assertions().is_empty() {
            return;
        }
        let mut roots = self.host.assertions().to_vec();
        roots.extend(self.host.certificate_assertions().iter().copied());
        // The lazily minted disequality witnesses are roots here too: their
        // elements are members of the sets they differ on, and the values
        // built below must carry them.
        roots.extend(self.host.lazy_set_roots().iter().copied());
        let survey = survey_for_model(&roots, manager, &self.host.set_caps());
        if survey.sets.is_empty() {
            return;
        }
        // Group the set terms by element sort.
        let mut by_elem: FxHashMap<SortId, Vec<TermId>> = FxHashMap::default();
        for &set in &survey.sets {
            if let Some(elem) = set_element_sort(set, manager) {
                by_elem.entry(elem).or_default().push(set);
            }
        }
        // Bottom-up over Set nesting: `Set (Set Int)` needs the inner
        // `Set Int` values as element values first.
        let mut ordered: Vec<(SortId, Vec<TermId>)> = by_elem.into_iter().collect();
        ordered.sort_by_key(|(elem, _)| sort_nesting_depth(*elem, manager));

        for (elem_sort, sets) in ordered {
            self.synthesize_sort(&survey, elem_sort, &sets, model, manager);
        }
        // Relation compounds: their operands live in *other* element sorts
        // (the transposed, paired, joined or diagonalized tuple sorts), so
        // their values are computed once every sort's opaque values are
        // installed, in a fixpoint over nesting.
        self.synthesize_rel_values(&survey, model, manager);
    }

    /// Synthesize values for one element sort's sets, verifying before
    /// publishing (rollback on any definite mismatch).
    fn synthesize_sort(
        &self,
        survey: &ModelSurvey,
        elem_sort: SortId,
        sets: &[TermId],
        model: &mut dyn ModelSink,
        manager: &mut TermManager,
    ) {
        let empty_list: Vec<TermId> = Vec::new();
        let elements: &[TermId] = survey.elements.get(&elem_sort).unwrap_or(&empty_list);
        let mut st = SortSynth::default();

        if !self.synth_resolve_element_values(
            survey, elem_sort, elements, sets, model, manager, &mut st,
        ) {
            return;
        }
        let Some(sweep_derived) =
            self.synth_resolve_tuple_components(elements, model, manager, &mut st)
        else {
            return;
        };
        if !self.synth_repair_value_collisions(
            elem_sort,
            elements,
            sets,
            &sweep_derived,
            model,
            manager,
            &mut st,
        ) {
            return;
        }
        self.synth_collect_targets_and_classes(survey, sets, model, manager, &mut st);
        if !self.synth_opaque_and_dag(elem_sort, sets, manager, model, &mut st) {
            return;
        }
        self.synth_repair_intersection_sharing(manager, &mut st);
        if !self.synth_resolve_chooses(survey, elem_sort, elements, sets, model, manager, &mut st) {
            return;
        }
        let installed = self.synth_publish_opaque_sets(elem_sort, sets, model, manager, &st);
        self.synth_verify_or_rollback(
            survey, elem_sort, elements, sets, &installed, model, manager, &st,
        );
    }

    fn synth_resolve_element_values(
        &self,
        survey: &ModelSurvey,
        elem_sort: SortId,
        elements: &[TermId],
        sets: &[TermId],
        model: &mut dyn ModelSink,
        manager: &mut TermManager,
        st: &mut SortSynth,
    ) -> bool {
        // ======== element values: resolve what the model pins ========
        let mut used: FxHashSet<TermId> = FxHashSet::default();
        let mut elem_values: FxHashMap<TermId, Option<TermId>> = FxHashMap::default();
        {
            let mut view = SetView::new(model, manager);
            for &e in elements {
                let v = view.element_value(e);
                if let Some(v) = v {
                    used.insert(v);
                }
                elem_values.insert(e, v);
            }
        }
        // Which elements are committed members of which sets (the same
        // hash-consed atoms the reduction created axioms for).
        let mut member_true: Vec<(TermId, Vec<TermId>)> = Vec::new();
        for &set in sets {
            let mut members: Vec<TermId> = Vec::new();
            for &e in elements {
                let atom = manager.mk_set_member(e, set);
                if self.committed_bool_model(atom, model, manager) == Some(true) {
                    members.push(e);
                }
            }
            member_true.push((set, members));
        }
        let needs_value = |e: TermId| -> bool { member_true.iter().any(|(_, ms)| ms.contains(&e)) };
        // Mint distinct values for member-true elements the model did not
        // pin. The values must not collide with any used value: two
        // elements minted equal would merge in the printed model while
        // their membership atoms never agreed.
        // A choose term's value must be one of its set's members, so it is
        // valued after the class values exist (below), not here.
        let is_choose =
            |e: TermId| -> bool { survey.chooses.iter().any(|&(choose, _)| choose == e) };
        let mut minted_total: usize = 0;
        for &e in elements {
            if is_choose(e) || !needs_value(e) {
                continue;
            }
            // One of **our own skolems** – a disequality witness or a join
            // middle – keeps whatever value a committed-true equality pins
            // it to; any *default* it picked up (the arithmetic pass zeros
            // unconstrained integers, the datatype reconstruction repeats
            // its canonical tuple) is overridden with a fresh, distinct
            // witness. Two witnesses of the two directions of one
            // disequality defaulted equal is exactly the collision that
            // used to decline the whole sort.
            if let Some(Some(current)) = elem_values.get(&e).copied() {
                let unpinned_skolem =
                    is_our_set_skolem(e, manager) && self.skolem_pinned_to(e, manager).is_none();
                // The default is overridden only when it collides with an
                // element whose committed memberships differ (the repair's
                // own criterion): a witness whose value already agrees with
                // everyone it collides with is left alone.  Re-minting it
                // regardless resolved the selector terms spelled inside its
                // committed members to fresh components – `(5, sel₂ k) ∈ s`
                // read `(5, 1)` beside `(5, 3)`, exceeded `|s| = 1` and
                // declined the whole sort (the relation-join cell, found
                // through the #71 clauses).
                if !unpinned_skolem
                    || !self.value_disagrees(
                        e,
                        current,
                        elements,
                        sets,
                        &elem_values,
                        model,
                        manager,
                    )
                {
                    continue;
                }
            }
            // The overridden default stops being anyone's value; free it
            // so the mint takes the natural smallest witness instead of
            // skipping past it (a stale `0` in `used` pushed the witness
            // to 3 and changed which memberships folded).
            if let Some(Some(old)) = elem_values.get(&e).copied() {
                used.remove(&old);
            }
            match self.mint_element_value(elem_sort, &mut used, manager) {
                Some(v) => {
                    used.insert(v);
                    elem_values.insert(e, Some(v));
                    model.set(e, v);
                    minted_total += 1;
                }
                None => {
                    // An element sort with no mintable witness: any set it
                    // is a member of cannot be given a faithful value.
                    return false;
                }
            }
        }
        if minted_total > MAX_MINTED_ELEMENTS {
            return false;
        }

        st.used = used;
        st.elem_values = elem_values;
        st.member_true = member_true;
        st.minted_total = minted_total;
        true
    }

    fn synth_resolve_tuple_components(
        &self,
        elements: &[TermId],
        model: &mut dyn ModelSink,
        manager: &mut TermManager,
        st: &mut SortSynth,
    ) -> Option<FxHashSet<TermId>> {
        let used = &mut st.used;
        let elem_values = &mut st.elem_values;
        // ======== tuple-element component resolution ========
        //
        // A tuple constructor element may spell unresolvable terms inside
        // (a join skolem, an unconstrained variable): `(1, k)`. The
        // model's value for `k` exists (minted or pinned above), so the
        // tuple's *value* is the constructor over the resolved
        // components. Install it as the element's entry – the read-only
        // evaluator then compares values with values, and without this a
        // committed membership over such a tuple compared its spelling
        // against the synthesized value and verification rolled the whole
        // sort back (found on `(1,3) ∈ r ⨝ s`: the split `(1, k)` is a
        // committed member of `r` whose spelling is not in `r`'s value).
        // Nested tuples resolve innermost-first by element order; one
        // sweep per nesting level.
        // Elements whose values the sweep derives (below) are
        // commitment-loaded – a selector read off a witness, a component
        // resolved through a pin – and the collision repair must treat
        // them as fixed: re-minting one trades the membership it was
        // derived to satisfy for a fresh violation.
        // **Pre-mint every unpinned join skolem first**, against a
        // **component-level** used set.
        //
        // Two collisions this closes, both found on `(1,2) ∈ r`,
        // `(2,3) ∈ s`, `(1,3) ∈ r ⨝ s` declining the whole sort's model:
        //
        // * `used` tracks whole *element* values (tuples), but the mint
        //   produces *components* (ints). An int constant spelling inside
        //   a resolved value is not itself in `used`, so a minted witness
        //   could equal a genuine constant – a fresh collision the repair
        //   below refuses. The component set is seeded with every leaf of
        //   every resolved value (recursively: nested tuples contribute
        //   their inner leaves).
        // * Minting inside the sweep left every tuple resolved before the
        //   re-mint holding a stale derived value that collided with a
        //   constant's. Pre-minting fixes every skolem's value before any
        //   tuple reads it; the shared `minted` set keeps one skolem one
        //   value even when it spells inside tuples of several sorts, and
        //   guards the sweep's own mint branch against overwriting a
        //   pre-minted witness with a fresh collision (the old behavior:
        //   re-minted against the tuple-level `used`, reinstating the
        //   constant the pre-mint had just avoided).
        // Include current scalar assignments as well as cached tuple values.
        // A cached constructor can predate an equality/refinement that pins a
        // component. Minting against that stale tuple alone can choose exactly
        // the newly pinned scalar and collapse two different membership rows.
        let mut comp_used = tuple_component_values(elements, model, manager);
        let mut minted: FxHashSet<TermId> = FxHashSet::default();
        for &e in elements {
            if !matches!(
                manager.get(e).map(|d| &d.kind),
                Some(TermKind::DtConstructor { .. })
            ) {
                continue;
            }
            let mut stack = vec![e];
            while let Some(t) = stack.pop() {
                let Some(TermKind::DtConstructor { args, .. }) =
                    manager.get(t).map(|d| d.kind.clone())
                else {
                    continue;
                };
                for &arg in &args {
                    match manager.get(arg).map(|d| d.kind.clone()) {
                        Some(TermKind::DtConstructor { .. }) => stack.push(arg),
                        Some(TermKind::Var(n))
                            if nixie_core::reserved::is_reserved_tag(
                                manager.resolve_str(n),
                                "set-join",
                            ) && minted.insert(arg)
                                && self.skolem_pinned_to(arg, manager).is_none() =>
                        {
                            let v = self.mint_component_value(
                                manager.get(arg).map_or(manager.sorts.int_sort, |d| d.sort),
                                &comp_used,
                                manager,
                            )?;
                            comp_used.insert(v);
                            model.set(arg, v);
                        }
                        _ => {}
                    }
                }
            }
        }
        let mut sweep_derived: FxHashSet<TermId> = FxHashSet::default();
        for _sweep in 0..4 {
            let mut changed = false;
            for &e in elements {
                let Some(node) = manager.get(e).cloned() else {
                    continue;
                };
                let TermKind::DtConstructor { constructor, args } = &node.kind else {
                    continue;
                };
                let args = args.clone();
                // Reconstruct compound terms from their current fields. A
                // previous datatype entry can predate the witness assignments
                // above, and cannot override a constructor's fixed fields.
                let mut resolved: Vec<TermId> = Vec::with_capacity(args.len());
                let mut all = true;
                for &arg in &args {
                    // A tuple-selector component folds over its argument's
                    // value: `sel_i(v)` reads component `i` directly when
                    // `v`'s entry is a constructor value. Without this the
                    // component minted a fresh witness instead of the
                    // committed one, and the join's verification saw a
                    // member it could not reproduce.
                    if let Some(TermKind::DtSelector {
                        selector,
                        arg: sel_arg,
                    }) = manager.get(arg).map(|d| d.kind.clone())
                        && let Some(index) = manager
                            .resolve_str(selector)
                            .strip_prefix("@t")
                            .and_then(|n| n.parse::<usize>().ok())
                            .and_then(|n| n.checked_sub(1))
                        && let Some(value) = model.get(sel_arg)
                        && let Some(TermKind::DtConstructor { args: cargs, .. }) =
                            manager.get(value).map(|d| d.kind.clone())
                        && let Some(&component) = cargs.get(index)
                    {
                        resolved.push(component);
                        continue;
                    }
                    // A **join skolem** is our own existential witness: its
                    // value is ours to choose, and the arithmetic pass has
                    // already defaulted every unconstrained integer to 0 –
                    // so several distinct skolems all read 0, their splits
                    // collide as equal-valued tuples with independently
                    // decided memberships, and the collision repair (rightly)
                    // refuses. A committed-true guard equality pins the
                    // skolem to its partner; anything else gets a fresh,
                    // distinct witness that overrides the default.
                    // `minted` also guards this branch: a pre-minted
                    // skolem keeps its witness (the sweep would otherwise
                    // re-mint against the tuple-level `used` and overwrite
                    // it with a colliding value).
                    let is_join_skolem = matches!(
                        manager.get(arg).map(|d| &d.kind),
                        Some(TermKind::Var(n))
                            if nixie_core::reserved::is_reserved_tag(manager.resolve_str(*n), "set-join")
                    ) && self.skolem_pinned_to(arg, manager).is_none()
                        && !minted.contains(&arg);

                    let value = if is_join_skolem {
                        if let Some(old) = model.get(arg) {
                            used.remove(&old);
                        }
                        match self.mint_component_value(
                            manager.get(arg).map_or(manager.sorts.int_sort, |d| d.sort),
                            used,
                            manager,
                        ) {
                            Some(v) => {
                                used.insert(v);
                                model.set(arg, v);
                                v
                            }
                            None => {
                                all = false;
                                break;
                            }
                        }
                    } else {
                        match model.get(arg) {
                            _ if is_value_term(arg, manager)
                                && !matches!(
                                    manager.get(arg).map(|d| &d.kind),
                                    Some(TermKind::DtConstructor { .. })
                                ) =>
                            {
                                arg
                            }
                            Some(v) if is_value_term(v, manager) => v,
                            _ if is_value_term(arg, manager) => arg,
                            // An unvalued component (an unconstrained
                            // variable *inside* a committed member): mint a
                            // fresh witness for it, exactly as for a
                            // member-true element. Both splits of a join
                            // resolve through the one entry, so the middles
                            // meet.
                            _ => match manager
                                .get(arg)
                                .map(|d| d.sort)
                                .and_then(|sort| self.mint_component_value(sort, used, manager))
                            {
                                Some(v) => {
                                    used.insert(v);
                                    model.set(arg, v);
                                    v
                                }
                                None => {
                                    all = false;
                                    break;
                                }
                            },
                        }
                    };
                    resolved.push(value);
                }
                if all {
                    // The element's value is *its own constructor* over the
                    // resolved components, as the comment above says: the
                    // built-in tuple over them is a value of another sort,
                    // and a set published with it for its element was
                    // refused as ill-sorted at the install and printed as
                    // empty – a set of datatype pairs equated with a union
                    // of singletons, `MC_ERC20`'s `Addrs × Addrs` (issue
                    // #205).
                    let name = manager.resolve_str(*constructor).to_string();
                    let value = manager.mk_dt_constructor(&name, resolved, node.sort);
                    model.set(e, value);
                    sweep_derived.insert(e);
                    if let Some(v) = elem_values.insert(e, Some(value)) {
                        let _ = v;
                    }
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        Some(sweep_derived)
    }

    fn synth_repair_value_collisions(
        &self,
        elem_sort: SortId,
        elements: &[TermId],
        sets: &[TermId],
        sweep_derived: &FxHashSet<TermId>,
        model: &mut dyn ModelSink,
        manager: &mut TermManager,
        st: &mut SortSynth,
    ) -> bool {
        let used = &mut st.used;
        let elem_values = &mut st.elem_values;
        // ======== value-collision repair ========
        // The arithmetic pass defaults every unconstrained integer variable
        // to 0, so two element terms the formula never related can carry the
        // same displayed value while their membership atoms disagree – an
        // arrangement no set family realizes. If both elements' values were
        // genuinely pinned, the congruence axioms over the (chained)
        // equalities would have forced the memberships to agree, so a
        // disagreement means at least one of the shared values is a pure
        // default: re-mint every colliding element no recorded constraint
        // mentions. An unrepairable collision declines the sort.
        {
            // Membership vector per element: the committed truth of its
            // atom in every set of the sort.
            let mut membership: FxHashMap<TermId, Vec<Option<bool>>> = FxHashMap::default();
            for &e in elements {
                if elem_values.get(&e).is_none_or(Option::is_none) {
                    continue;
                }
                let mut vector: Vec<Option<bool>> = Vec::with_capacity(sets.len());
                for &set in sets {
                    let atom = manager.mk_set_member(e, set);
                    vector.push(self.committed_bool_model(atom, model, manager));
                }
                membership.insert(e, vector);
            }
            // Group the valued elements by value.
            let mut groups: FxHashMap<TermId, Vec<TermId>> = FxHashMap::default();
            for &e in elements {
                if let Some(Some(v)) = elem_values.get(&e) {
                    groups.entry(*v).or_default().push(e);
                }
            }
            for (_, mut group) in groups {
                if group.len() < 2 {
                    continue;
                }
                group.sort_unstable();
                // The anchor is the first **pinned** member – its value is
                // the one a committed equality fixes, so every other
                // member of the group conforms to it, not the reverse.
                // Without a pinned member the first is the anchor and all
                // dissenters (it excluded) re-mint.
                group.sort_by_key(|&e| !self.element_value_is_pinned(e, manager));
                let anchor = group[0];
                let reference = membership
                    .get(&anchor)
                    .cloned()
                    .unwrap_or_else(|| vec![None; sets.len()]);
                for &e in group.iter().skip(1) {
                    let vector = membership
                        .get(&e)
                        .cloned()
                        .unwrap_or_else(|| vec![None; sets.len()]);
                    // A disagreement is two *decided* atoms that differ.
                    // An undecided atom (`None`) is not a conflict: the
                    // encoder never gave it a variable, so nothing pins
                    // it.
                    let disagrees = reference
                        .iter()
                        .zip(vector.iter())
                        .any(|(a, b)| matches!((a, b), (Some(x), Some(y)) if x != y));
                    if !disagrees {
                        continue;
                    }
                    if self.element_value_is_pinned(e, manager) || sweep_derived.contains(&e) {
                        // Two pinned members (or a pinned and a
                        // sweep-derived one) disagreeing is a genuine
                        // contradiction the model cannot repair.
                        return false;
                    }
                    match self.mint_element_value(elem_sort, used, manager) {
                        Some(fresh) => {
                            used.insert(fresh);
                            elem_values.insert(e, Some(fresh));
                            model.set(e, fresh);
                        }
                        None => {
                            return false;
                        }
                    }
                }
            }
        }

        true
    }

    fn synth_collect_targets_and_classes(
        &self,
        survey: &ModelSurvey,
        sets: &[TermId],
        model: &mut dyn ModelSink,
        manager: &mut TermManager,
        st: &mut SortSynth,
    ) {
        let member_true = &st.member_true;
        let elem_values = &st.elem_values;
        // ======== cardinality targets (the arithmetic solver's word) ========
        let mut target: FxHashMap<TermId, i64> = FxHashMap::default();
        let mut original_cards = FxHashSet::default();
        let mut pending = self.host.certificate_assertions().to_vec();
        let mut visited = FxHashSet::default();
        while let Some(term) = pending.pop() {
            if !visited.insert(term) {
                continue;
            }
            let Some(node) = manager.get(term) else {
                continue;
            };
            if matches!(node.kind, TermKind::SetCard(_)) {
                original_cards.insert(term);
            }
            pending.extend(nixie_core::ast::traversal::get_children(&node.kind));
        }
        for &set in sets {
            let card = manager.mk_set_card(set);
            if !original_cards.contains(&card) {
                continue;
            }
            // The arithmetic solver's value first; the model entry the
            // arith pass recorded (an `IntConst`) second – the counting
            // equations reach the tableau through the conjoined axioms,
            // and the pass may have pinned the term where `value` has no
            // entry for it.
            let int_entry = |t: TermId| -> Option<i64> {
                match manager.get(t).map(|d| &d.kind) {
                    Some(TermKind::IntConst(n)) => num_traits::ToPrimitive::to_i64(n),
                    _ => None,
                }
            };
            // A `set.card` term is a foreign numeric leaf to the arithmetic
            // encoder: it is purified to a `$p*` proxy whose arithmetic
            // value IS the target. Resolution order: the tableau, the
            // model entry the arith pass recorded, then the proxy's.
            let mut v: Option<i64> = self
                .host
                .arith()
                .value_exact(card)
                .and_then(|r| {
                    r.is_integer()
                        .then(|| r.to_integer())
                        .and_then(|n| num_traits::ToPrimitive::to_i64(&n))
                })
                .or_else(|| model.get(card).and_then(int_entry));
            if v.is_none()
                && let Some(proxy) = self.host.purify_proxy_of(card)
            {
                v = self
                    .host
                    .arith()
                    .value_exact(proxy)
                    .and_then(|r| {
                        r.is_integer()
                            .then(|| r.to_integer())
                            .and_then(|n| num_traits::ToPrimitive::to_i64(&n))
                    })
                    .or_else(|| model.get(proxy).and_then(int_entry));
            }
            if let Some(value) = v {
                target.insert(set, value);
            }
        }

        // ======== ground members ========
        let mut ground: FxHashMap<TermId, Vec<TermId>> = FxHashMap::default();
        for (set, members) in member_true {
            let mut vals: Vec<TermId> = members
                .iter()
                .filter_map(|e| elem_values.get(e).copied().flatten())
                .collect();
            vals.sort_unstable();
            vals.dedup();
            ground.insert(*set, vals);
        }

        // ======== equality classes ========
        let mut classes = Classes::new();
        for &set in sets {
            classes.add(set);
        }
        let mut eq_true: Vec<(TermId, TermId)> = Vec::new();
        // The committed *denials*, kept for the verification at the end: a
        // pair the core holds apart must come out with two different
        // values, and a subset it denies must fail in them.
        let mut eq_false: Vec<(TermId, TermId)> = Vec::new();
        for &(a, b) in &survey.eq_pairs {
            if a == b || !sets.contains(&a) || !sets.contains(&b) {
                continue;
            }
            let atom = manager.mk_eq(a, b);
            match self.committed_bool_model(atom, model, manager) {
                Some(true) => {
                    classes.union(a, b);
                    eq_true.push((a, b));
                }
                Some(false) => eq_false.push((a, b)),
                None => {}
            }
        }
        let mut subset_true: Vec<(TermId, TermId)> = Vec::new();
        let mut subset_false: Vec<(TermId, TermId)> = Vec::new();
        for &(atom, a, b) in &survey.subsets {
            if !sets.contains(&a) || !sets.contains(&b) {
                continue;
            }
            match self.committed_bool_model(atom, model, manager) {
                Some(true) => subset_true.push((a, b)),
                Some(false) => subset_false.push((a, b)),
                None => {}
            }
        }
        // Mutual committed subsets are equal sets.
        for &(a, b) in &subset_true {
            if subset_true.contains(&(b, a)) {
                classes.union(a, b);
            }
        }
        // Every term's class peers (itself included), for the DAG pass.
        let mut peers: FxHashMap<TermId, Vec<TermId>> = FxHashMap::default();
        for &t in sets {
            let rep = classes.find(t);
            peers.entry(rep).or_default().push(t);
        }
        let peers_of = |t: TermId, peers: &FxHashMap<TermId, Vec<TermId>>| -> Vec<TermId> {
            peers
                .values()
                .find(|v| v.contains(&t))
                .cloned()
                .unwrap_or_else(|| vec![t])
        };

        let _ = peers_of;
        st.target = target;
        st.ground = ground;
        st.classes = classes;
        st.eq_true = eq_true;
        st.eq_false = eq_false;
        st.subset_true = subset_true;
        st.subset_false = subset_false;
        st.peers = peers;
    }

    fn synth_opaque_and_dag(
        &self,
        elem_sort: SortId,
        sets: &[TermId],
        manager: &mut TermManager,
        model: &mut dyn ModelSink,
        st: &mut SortSynth,
    ) -> bool {
        let used = &mut st.used;
        let elem_values = &st.elem_values;
        let target = &st.target;
        let ground = &st.ground;
        let classes = &mut st.classes;
        let subset_true = &st.subset_true;
        let peers = &st.peers;
        let minted_total = &mut st.minted_total;
        // ======== synthesized values ========
        let mut values: FxHashMap<TermId, Option<Vec<TermId>>> = FxHashMap::default();
        let mut fresh: FxHashMap<TermId, Vec<TermId>> = FxHashMap::default();

        // Pure-opaque classes first: their values come from the member
        // atoms and minting, never from a compound operand, so they can be
        // decided before the term DAG is folded. A class with a compound
        // member takes that compound's value (computed in the DAG pass).
        let mut opaque_reps: Vec<TermId> = Vec::new();
        {
            let mut seen: FxHashSet<TermId> = FxHashSet::default();
            for &t in sets {
                let rep = classes.find(t);
                if seen.insert(rep) {
                    opaque_reps.push(rep);
                }
            }
        }
        // Subset edges between classes, for fresh propagation.
        let mut edges: Vec<(TermId, TermId)> = Vec::new();
        for &(a, b) in subset_true {
            let (ra, rb) = (classes.find(a), classes.find(b));
            if ra != rb {
                edges.push((ra, rb));
            }
        }
        let rep_members =
            |rep: TermId| -> Vec<TermId> { peers.get(&rep).cloned().unwrap_or_default() };
        for rep in topo_order(&opaque_reps, &edges) {
            let members = rep_members(rep);
            // Classes with a compound member take the compound's value.
            if members.iter().any(|t| !is_opaque_set(*t, manager)) {
                continue;
            }
            let class_target = members.iter().find_map(|t| target.get(t).copied());
            let mut class_ground = members
                .iter()
                .filter_map(|t| ground.get(t).cloned())
                .next()
                .unwrap_or_default();
            class_ground.sort_unstable();
            class_ground.dedup();
            // Fresh elements inherited from subsets of this class.
            let mut inherited: Vec<TermId> = Vec::new();
            for &(sub, sup) in &edges {
                if sup == rep
                    && let Some(pool) = fresh.get(&sub)
                {
                    inherited.extend(pool.iter().copied());
                }
            }
            inherited.sort_unstable();
            inherited.dedup();
            let Some(class_target) = class_target else {
                // No cardinality constraint: ground members plus whatever
                // subclasses force in is already faithful.
                let mut value = class_ground;
                value.extend(inherited.iter().copied());
                value.sort_unstable();
                value.dedup();
                fresh.insert(rep, inherited);
                for t in members {
                    values.insert(t, Some(value.clone()));
                }
                continue;
            };
            let ground_len = i64::try_from(class_ground.len()).unwrap_or(i64::MAX);
            let need = class_target - ground_len;
            if need < 0 {
                return false; // the ground part alone exceeds the target
            }
            let inherited_len = i64::try_from(inherited.len()).unwrap_or(i64::MAX);
            if inherited_len > need {
                return false; // a subset's fresh pool exceeds this target
            }
            let private = usize::try_from(need - inherited_len).unwrap_or(usize::MAX);
            if minted_total.saturating_add(private) > MAX_MINTED_ELEMENTS {
                return false;
            }
            let mut pool = inherited;
            for _ in 0..private {
                match self.mint_element_value(elem_sort, used, manager) {
                    Some(v) => {
                        used.insert(v);
                        pool.push(v);
                        *minted_total += 1;
                    }
                    None => {
                        return false;
                    }
                }
            }
            pool.sort_unstable();
            pool.dedup();
            let mut value = class_ground;
            value.extend(pool.iter().copied());
            value.sort_unstable();
            value.dedup();
            fresh.insert(rep, pool);
            for t in members {
                values.insert(t, Some(value.clone()));
            }
        }

        // ======== the term DAG, operands first ========
        // Relation compounds are skipped here: their operands live in
        // other element sorts, so their values come from the cross-sort
        // pass in [`Self::extract_set_model`] instead.
        // The committed branch of every `ite` set term, from its
        // condition's Boolean model value (the read-only `SetView` does the
        // same for its membership reads).
        let mut ite_branch: FxHashMap<TermId, TermId> = FxHashMap::default();
        for &t in sets {
            if let Some(TermKind::Ite(c, a, b)) = manager.get(t).map(|d| d.kind.clone()) {
                match self.committed_bool_model(c, model, manager) {
                    Some(true) => {
                        ite_branch.insert(t, a);
                    }
                    Some(false) => {
                        ite_branch.insert(t, b);
                    }
                    None => {}
                }
            }
        }
        let mut order: Vec<TermId> = sets
            .iter()
            .copied()
            .filter(|&t| !is_rel_shaped(t, manager))
            .collect();
        // Compounds first, shallow before deep; an opaque term **last**. An
        // opaque term that has no value yet is one whose class holds a
        // compound (pass one skipped it), and its value is that compound's –
        // so the compound has to be folded first. By depth alone the
        // variable (depth 0) came first, read a peer value that did not
        // exist yet, and stayed unassigned: a domain pinned to a union
        // through a mux (`dom@0 = (ite c {1} {}) \cup {2}`) printed as
        // `set.empty` while its membership atoms said `{1, 2}`, and the
        // honesty net refused every model of the shape the TLA+ encoder
        // writes for each function update.
        order.sort_by_key(|&t| (is_opaque_set(t, manager), term_depth(t, manager)));
        for &t in &order {
            structural_value(t, &mut values, peers, elem_values, &ite_branch, manager);
        }
        // Depth is not the whole dependency: a compound over an opaque
        // operand reads the operand's class, whose value may be a *deeper*
        // compound's. `b1 = b0 \ {e}` beside `b0 = {e0} \cup … \cup {e29}`
        // folded the shallow `b0 \ {e}` first, read `b0` unvalued, and kept
        // that as its value – `b1` then had none, the sort rolled back, and
        // every transition removing a member of a literal set was `unknown`
        // at its model. Fold the unvalued terms again while that values more
        // of them.
        loop {
            let unvalued: Vec<TermId> = order
                .iter()
                .copied()
                .filter(|t| matches!(values.get(t), Some(None)))
                .collect();
            if unvalued.is_empty() {
                break;
            }
            for t in &unvalued {
                values.remove(t);
            }
            for &t in &order {
                structural_value(t, &mut values, peers, elem_values, &ite_branch, manager);
            }
            let still = order
                .iter()
                .filter(|&&t| matches!(values.get(&t), Some(None)))
                .count();
            if still >= unvalued.len() {
                break;
            }
        }
        // A class whose compound reads the class itself (`q = q ∪ p`) has
        // no member to start the fold from: pass one skipped the opaque
        // members because the class holds a compound, and the compound
        // waits on them. Seed the opaque members with the class's committed
        // members and fold again, taking the compound's value as the next
        // seed until the two agree – the least fixpoint for a union, which
        // only grows. The final verification judges whatever this leaves.
        let mut cyclic: Vec<(Vec<TermId>, Vec<TermId>)> = Vec::new();
        for members in peers.values() {
            if members
                .iter()
                .any(|m| matches!(values.get(m), Some(Some(_))))
            {
                continue;
            }
            let opaque: Vec<TermId> = members
                .iter()
                .copied()
                .filter(|&m| is_opaque_set(m, manager) && !is_rel_shaped(m, manager))
                .collect();
            if opaque.is_empty() || opaque.len() == members.len() {
                continue;
            }
            let mut seed: Vec<TermId> = members
                .iter()
                .filter_map(|m| ground.get(m))
                .flatten()
                .copied()
                .collect();
            seed.sort_unstable();
            seed.dedup();
            let compounds = members
                .iter()
                .copied()
                .filter(|m| !is_opaque_set(*m, manager))
                .collect();
            for &o in &opaque {
                values.insert(o, Some(seed.clone()));
            }
            cyclic.push((opaque, compounds));
        }
        for _round in 0..8 {
            if cyclic.is_empty() {
                break;
            }
            values.retain(|_, v| v.is_some());
            for &t in &order {
                structural_value(t, &mut values, peers, elem_values, &ite_branch, manager);
            }
            let mut stable = true;
            for (opaque, compounds) in &cyclic {
                let Some(next) = compounds
                    .iter()
                    .find_map(|c| values.get(c).cloned().flatten())
                else {
                    continue;
                };
                if values.get(&opaque[0]) != Some(&Some(next.clone())) {
                    stable = false;
                    for &o in opaque {
                        values.insert(o, Some(next.clone()));
                    }
                }
            }
            if stable {
                break;
            }
            // Every compound is refolded from the new seeds.
            values.retain(|t, _| is_opaque_set(*t, manager));
        }
        if !cyclic.is_empty() {
            for &t in &order {
                structural_value(t, &mut values, peers, elem_values, &ite_branch, manager);
            }
        }

        st.values = values;
        st.fresh = fresh;
        st.ite_branch = ite_branch;
        st.order = order;
        true
    }

    fn synth_repair_intersection_sharing(&self, manager: &mut TermManager, st: &mut SortSynth) {
        let used = &mut st.used;
        let elem_values = &st.elem_values;
        let target = &st.target;
        let classes = &mut st.classes;
        let peers = &st.peers;
        let values = &mut st.values;
        let fresh = &mut st.fresh;
        let ite_branch = &st.ite_branch;
        let order = &st.order;
        // ======== intersection-sharing repair ========
        // A compound whose target is smaller than its operands' combined
        // values needs the operands to SHARE elements (inclusion–
        // exclusion). Private pools swap: an element of `a`'s pool replaces
        // an element of `b`'s pool in `b`'s value, shrinking `a ∪ b` (and
        // growing `a ∩ b`) by one per swap while every class target stays
        // met. The twin targets are the same arithmetic, so consistency
        // holds by construction; the final verification re-checks
        // everything regardless.
        for _round in 0..4 {
            let mut swapped = false;
            for &t in order {
                let Some(&want) = target.get(&t) else {
                    continue;
                };
                let Some(TermKind::SetUnion(a, b)) = manager.get(t).map(|d| d.kind.clone()) else {
                    continue;
                };
                let Some(Some(value)) = values.get(&t).cloned() else {
                    continue;
                };
                let size = i64::try_from(value.len()).unwrap_or(i64::MAX);
                if size <= want {
                    continue;
                }
                let deficit = usize::try_from(size - want).unwrap_or(usize::MAX);
                let (ra, rb) = (classes.find(a), classes.find(b));
                if ra == rb {
                    continue;
                }
                let (pool_a, pool_b) = match (fresh.get(&ra), fresh.get(&rb)) {
                    (Some(pa), Some(pb)) => (pa.clone(), pb.clone()),
                    _ => continue,
                };
                let val_a = values.get(&a).cloned().flatten().unwrap_or_default();
                let mut val_b = values.get(&b).cloned().flatten().unwrap_or_default();
                // Candidates: `a`-private pool elements outside `b`, and
                // `b`-private pool elements outside `a`.
                let sharable: Vec<TermId> = pool_a
                    .iter()
                    .copied()
                    .filter(|e| val_a.contains(e) && !val_b.contains(e))
                    .collect();
                let replaceable: Vec<TermId> = pool_b
                    .iter()
                    .copied()
                    .filter(|e| val_b.contains(e) && !val_a.contains(e))
                    .collect();
                let count = deficit.min(sharable.len()).min(replaceable.len());
                if count == 0 {
                    continue;
                }
                for i in 0..count {
                    let e = sharable[i];
                    let f = replaceable[i];
                    val_b.retain(|x| *x != f);
                    if !val_b.contains(&e) {
                        val_b.push(e);
                    }
                    val_b.sort_unstable();
                    val_b.dedup();
                    used.insert(f); // retired from every value; not re-minted
                }
                let mut new_pool_b = pool_b.clone();
                for i in 0..count {
                    new_pool_b.retain(|x| *x != replaceable[i]);
                    if !new_pool_b.contains(&sharable[i]) {
                        new_pool_b.push(sharable[i]);
                    }
                }
                new_pool_b.sort_unstable();
                new_pool_b.dedup();
                fresh.insert(rb, new_pool_b);
                // Every member of `b`'s class takes the repaired value.
                let members_b: Vec<TermId> = peers.get(&rb).cloned().unwrap_or_else(|| vec![b]);
                for m in members_b {
                    values.insert(m, Some(val_b.clone()));
                }
                swapped = true;
            }
            if !swapped {
                break;
            }
            // Recompute every compound from the repaired class values.
            let compounds: Vec<TermId> = order
                .iter()
                .copied()
                .filter(|t| !is_opaque_set(*t, manager))
                .collect();
            for t in compounds {
                values.remove(&t);
            }
            for &t in order {
                structural_value(t, values, peers, elem_values, ite_branch, manager);
            }
        }

        // Propagate within classes: a committed-equal class shares one
        // value, whichever member computed it (a class holding both a
        // variable and its asserted compound definition takes the
        // compound's value, which the depth-ordered DAG pass may have
        // computed only after visiting the variable).
        for members in peers.values() {
            let Some(shared) = members
                .iter()
                .filter_map(|m| values.get(m).cloned())
                .find(Option::is_some)
            else {
                continue;
            };
            for &m in members {
                values.insert(m, shared.clone());
            }
        }
    }

    fn synth_resolve_chooses(
        &self,
        survey: &ModelSurvey,
        elem_sort: SortId,
        elements: &[TermId],
        sets: &[TermId],
        model: &mut dyn ModelSink,
        manager: &mut TermManager,
        st: &mut SortSynth,
    ) -> bool {
        let ctx = self.synth_collect_choose_context(survey, elements, sets, model, manager, st);
        self.synth_search_choose_values(elem_sort, sets, model, manager, st, ctx)
    }

    fn synth_collect_choose_context(
        &self,
        survey: &ModelSurvey,
        elements: &[TermId],
        sets: &[TermId],
        model: &mut dyn ModelSink,
        manager: &mut TermManager,
        st: &mut SortSynth,
    ) -> ChooseContext {
        let elem_values = &st.elem_values;
        // ======== choose elements, now that the members exist ========
        //
        // `choose(s) ∈ s ↔ |s| ≥ 1` is the SET_CHOOSE axiom the cardinality
        // pass asserts, so a choose's value is a function of its set's value:
        // a member when the value is nonempty, any element when it is empty
        // (unspecified there), and therefore equal for equal sets –
        // `distinct (choose (ite c a b)) (choose b)` with `c` false reads one
        // value list twice, and the two chooses can no longer be minted apart
        // as they were (issue #85: `choose B` printed 4 and `choose (ite c A
        // B)` printed 2 against `B = {0, 1}`).
        //
        // A choose's value must also respect the Boolean model's memberships
        // for it: no set it is committed OUT of may hold the value, and a set
        // it is committed INTO gains it – unless an element that set is
        // committed to leave out already has that value (the extensionality
        // witness of `A ≠ B` and the choose of `A` must not share a value
        // when only the choose is a member of `B`).  What the model pins a
        // choose to – an entry the model layer gave it, a committed-true
        // equality `choose(s) = k`, or the arithmetic tableau's value for its
        // proxy, which satisfies every `distinct` between chooses – is used
        // when it can be, and a fresh member is minted otherwise.
        let committed_partners = |term: TermId| -> Vec<TermId> {
            let mut out = Vec::new();
            self.host.for_each_constraint(&mut |val, constraint| {
                if val != LBool::True {
                    return;
                }
                let AtomConstraint::Eq(l, r) = constraint else {
                    return;
                };
                if l == term && r != term {
                    out.push(r);
                } else if r == term && l != term {
                    out.push(l);
                }
            });
            out
        };
        // The Boolean model's word on `choose ∈ set`, for every pair, and
        // the values each set is committed to leave out (every element the
        // model says is not a member, with its value from the element pass).
        let mut committed_members: FxHashMap<(TermId, TermId), Option<bool>> = FxHashMap::default();
        let mut excluded: FxHashMap<TermId, FxHashSet<TermId>> = FxHashMap::default();
        for &(choose, _) in &survey.chooses {
            for &set in sets {
                let atom = manager.mk_set_member(choose, set);
                committed_members.insert(
                    (choose, set),
                    self.committed_bool_model(atom, model, manager),
                );
            }
        }
        for &set in sets {
            for &e in elements {
                let atom = manager.mk_set_member(e, set);
                if self.committed_bool_model(atom, model, manager) == Some(false)
                    && let Some(v) = elem_values.get(&e).copied().flatten()
                {
                    excluded.entry(set).or_default().insert(v);
                }
            }
        }
        // A pin is found through the equalities the encoder registered for
        // the choose: `choose = v` where `v` has a value of its own – a
        // constant, or a user variable the model valued.  The encoder
        // purifies the choose into an arithmetic proxy, so the equality is
        // usually two hops: `choose = $p` (the purification, always true)
        // and `$p = 7` (the user's `(= (set.choose B) 7)`).  A proxy an
        // axiom shares with other proxies (the ite rule's `choose (ite c a
        // b) = ite c (choose a) (choose b)`) leads to no value of its own;
        // the proxy's tableau value is then a hint (below), never more.
        let mut pinned: FxHashMap<TermId, Option<TermId>> = FxHashMap::default();
        for &(choose, set) in &survey.chooses {
            if !sets.contains(&set) {
                continue;
            }
            let mut view = SetView::new(model, manager);
            let proxy = self.host.purify_proxy_of(choose);
            let mut second_hop: Vec<TermId> = Vec::new();
            for first in committed_partners(choose) {
                if Some(first) == proxy {
                    second_hop.extend(
                        committed_partners(first)
                            .into_iter()
                            .filter(|p| *p != choose),
                    );
                } else if self.genuine_pin_target(first, choose, manager).is_some()
                    && let Some(v) = view.element_value(first)
                {
                    pinned.insert(choose, Some(v));
                    break;
                }
            }
            pinned.entry(choose).or_insert_with(|| {
                second_hop.into_iter().find_map(|second| {
                    let is_choose = matches!(
                        manager.get(second).map(|d| &d.kind),
                        Some(TermKind::SetChoose(_))
                    );
                    (!is_choose
                        && !is_encoder_var(second, manager)
                        && self.genuine_pin_target(second, choose, manager).is_some())
                    .then(|| view.element_value(second))
                    .flatten()
                })
            });
            if pinned.get(&choose).is_some_and(Option::is_none)
                && let Some(n) = proxy.and_then(|p| {
                    self.host
                        .arith()
                        .value_exact(p)
                        .and_then(|r| r.is_integer().then(|| r.to_integer()))
                        .and_then(|n| num_traits::ToPrimitive::to_i64(&n))
                })
            {
                pinned.insert(choose, Some(manager.mk_int(num_bigint::BigInt::from(n))));
            }
        }
        // where the class has one, else appended; every class peer takes the
        // same value.  Returns whether anything changed.
        // The value of every choose of this sort, and the sets that have to
        // gain it: a fixpoint, because a set that gains a member may change
        // which member is its chooses' value.
        //
        // The arithmetic constraints the chooses' proxies carry (`distinct`,
        // `=`, `<`: the user's, and the ite rule's `choose (ite c a b) =
        // ite c (choose a) (choose b)`) are checked as the values are
        // picked, against the values already picked: the set values alone
        // do not see them, and the tableau's own values – the hints – may
        // be values a set is committed to leave out.
        let int_sort = manager.sorts.int_sort;
        let chooses_here: Vec<(TermId, TermId)> = survey
            .chooses
            .iter()
            .copied()
            .filter(|&(_, set)| sets.contains(&set))
            .collect();
        // Each choose's purification proxy, as the encoder recorded it (the
        // arithmetic constraints name the proxy, never the choose).
        let proxy_of: FxHashMap<TermId, TermId> = chooses_here
            .iter()
            .filter_map(|&(choose, _)| self.host.purify_proxy_of(choose).map(|p| (choose, p)))
            .collect();
        let mut choose_constraints: Vec<AtomConstraint> = Vec::new();
        self.host.for_each_constraint(&mut |val, c| {
            if val != LBool::True {
                return;
            }
            let (l, r) = match c {
                AtomConstraint::Eq(l, r)
                | AtomConstraint::Lt(l, r)
                | AtomConstraint::Le(l, r)
                | AtomConstraint::Gt(l, r)
                | AtomConstraint::Ge(l, r) => (l, r),
            };
            if proxy_of.values().any(|p| *p == l || *p == r) {
                choose_constraints.push(c);
            }
        });
        // What every non-proxy side of those constraints reads: a numeral
        // itself, an `ite` over the proxies its committed branch (the ite
        // rule's `choose (ite c a b) = ite c (choose a) (choose b)` names
        // the ite, whose value follows the picks), any other term the
        // tableau's value.
        let mut fixed: FxHashMap<TermId, FixedSide> = FxHashMap::default();
        let mut work: Vec<TermId> = choose_constraints
            .iter()
            .flat_map(constraint_sides)
            .filter(|t| !proxy_of.values().any(|p| p == t))
            .collect();
        while let Some(t) = work.pop() {
            if fixed.contains_key(&t) {
                continue;
            }
            // What `t` is: an `ite` – the encoder's purified `$ite` from
            // `ite_defs`, or a term a committed-true equality defines `t`
            // as – reads its committed branch; a numeral or any other term
            // reads the tableau's value.
            let ite = if let Some((c, a, b)) = self.host.ite_def(t) {
                Some((c, a, b))
            } else {
                self.host
                    .purify_original_of(t)
                    .or_else(|| {
                        committed_partners(t)
                            .into_iter()
                            .find(|&other| other != t && !is_encoder_var(other, manager))
                    })
                    .and_then(|d| match manager.get(d).map(|k| k.kind.clone()) {
                        Some(TermKind::Ite(c, a, b)) => Some((c, a, b)),
                        _ => None,
                    })
            };
            let side = match ite {
                Some((c, a, b)) => {
                    let branch = match self.committed_bool_model(c, model, manager) {
                        Some(true) => a,
                        Some(false) => b,
                        None => t,
                    };
                    if branch != t && !proxy_of.values().any(|p| *p == branch) {
                        work.push(branch);
                    }
                    FixedSide::Branch(branch)
                }
                None => FixedSide::Int(
                    int_const(t, manager)
                        .or_else(|| {
                            self.host
                                .arith()
                                .value_exact(t)
                                .and_then(|r| r.is_integer().then(|| r.to_integer()))
                                .and_then(|n| num_traits::ToPrimitive::to_i64(&n))
                        })
                        .unwrap_or(i64::MAX),
                ),
            };
            fixed.insert(t, side);
        }
        ChooseContext {
            committed_members,
            excluded,
            pinned,
            int_sort,
            chooses_here,
            proxy_of,
            choose_constraints,
            fixed,
        }
    }

    fn synth_search_choose_values(
        &self,
        elem_sort: SortId,
        sets: &[TermId],
        model: &mut dyn ModelSink,
        manager: &mut TermManager,
        st: &mut SortSynth,
        ctx: ChooseContext,
    ) -> bool {
        let ChooseContext {
            committed_members,
            mut excluded,
            pinned,
            int_sort,
            chooses_here,
            proxy_of,
            choose_constraints,
            fixed,
        } = ctx;
        let used = &mut st.used;
        let elem_values = &mut st.elem_values;
        let classes = &mut st.classes;
        let peers = &st.peers;
        let values = &mut st.values;
        let fresh = &mut st.fresh;
        let ite_branch = &st.ite_branch;
        let order = &st.order;
        let peers_of = synth_peers_of;
        let mut choose_values: FxHashMap<TermId, Option<TermId>> = FxHashMap::default();
        let mut picks: FxHashMap<TermId, i64> = FxHashMap::default();
        // The values the chooses took: never evicted by a later growth.
        let mut keep: FxHashSet<TermId> = FxHashSet::default();
        for _round in 0..4 {
            let mut grew = false;
            choose_values.clear();
            picks.clear();
            // Equal sets, equal chooses: the chooses whose sets have one
            // value are assigned one value, so congruence holds by
            // construction (`choose (ite c a b)`, `choose b` and the choose
            // of the ite's proxy are three terms and one set when `c` is
            // false).  A group's candidates are its members' pins and hints
            // (the arithmetic tableau's values, which satisfy every
            // `distinct`/`<` between the chooses), then the allowed members
            // of the value, then fresh values; the groups are assigned by
            // backtracking, so a `choose A > choose B` over two sets that
            // share their small members leaves the larger member to `A`.
            struct GroupPlan {
                group: Vec<(TermId, TermId)>,
                members: Option<Vec<TermId>>,
                wants: Vec<TermId>,
                /// An empty value under a committed-true membership: the set
                /// gains the chosen member.
                empty_but_member: bool,
            }
            let mut plans: Vec<GroupPlan> = Vec::new();
            for &(choose, set) in &chooses_here {
                let key = values.get(&set).cloned().flatten();
                match plans.iter().position(|p| key.is_some() && p.members == key) {
                    Some(i) => plans[i].group.push((choose, set)),
                    None => plans.push(GroupPlan {
                        group: vec![(choose, set)],
                        members: key,
                        wants: Vec::new(),
                        empty_but_member: false,
                    }),
                }
            }
            let int_numerals: Vec<TermId> = (-4i64..=16)
                .map(|n| manager.mk_int(num_bigint::BigInt::from(n)))
                .collect();
            let mut fresh_pool: Vec<TermId> = Vec::new();
            for plan in &mut plans {
                let members = plan.members.clone();
                // A member committed OUT of a nonempty value the group
                // shares contradicts the axiom the search asserted.
                if members.as_ref().is_some_and(|m| !m.is_empty())
                    && plan.group.iter().any(|&(choose, set)| {
                        committed_members.get(&(choose, set)).copied().flatten() == Some(false)
                    })
                {
                    return false;
                }
                plan.empty_but_member = members.as_ref().is_some_and(Vec::is_empty)
                    && plan.group.iter().any(|&(choose, set)| {
                        committed_members.get(&(choose, set)).copied().flatten() == Some(true)
                    });
                plan.wants = plan
                    .group
                    .iter()
                    .filter_map(|&(choose, _)| pinned.get(&choose).copied().flatten())
                    .collect();
                if members.as_ref().is_none_or(Vec::is_empty) {
                    // A set with no value of its own (or an empty one a
                    // choose is committed into) takes a fresh member.
                    match self.mint_element_value(elem_sort, used, manager) {
                        Some(v) => {
                            used.insert(v);
                            fresh_pool.push(v);
                        }
                        None => return false,
                    }
                }
            }
            struct SearchCtx<'a> {
                sets: &'a [TermId],
                committed_members: &'a FxHashMap<(TermId, TermId), Option<bool>>,
                excluded: &'a FxHashMap<TermId, FxHashSet<TermId>>,
                values: &'a FxHashMap<TermId, Option<Vec<TermId>>>,
                proxy_of: &'a FxHashMap<TermId, TermId>,
                fixed: &'a FxHashMap<TermId, FixedSide>,
                constraints: &'a [AtomConstraint],
                int_sort: SortId,
                elem_sort: SortId,
                int_numerals: &'a [TermId],
                manager: &'a TermManager,
            }
            let ctx = SearchCtx {
                sets,
                committed_members: &committed_members,
                excluded: &excluded,
                values,
                proxy_of: &proxy_of,
                fixed: &fixed,
                constraints: &choose_constraints,
                int_sort,
                elem_sort,
                int_numerals: &int_numerals,
                manager,
            };
            fn search(
                plans: &[GroupPlan],
                fresh: &[TermId],
                picks: &mut FxHashMap<TermId, i64>,
                out: &mut Vec<TermId>,
                ctx: &SearchCtx<'_>,
            ) -> bool {
                nixie_core::stack_guard!(false);
                let Some(plan) = plans.first() else {
                    return true;
                };
                let mut seen: FxHashSet<TermId> = FxHashSet::default();
                let candidates = plan
                    .wants
                    .iter()
                    .copied()
                    .chain(plan.members.iter().flatten().copied())
                    .chain(fresh.iter().copied().filter(|_| {
                        plan.empty_but_member || plan.members.as_ref().is_none_or(Vec::is_empty)
                    }))
                    // Over the integers, any small numeral is a candidate
                    // for a set with no value of its own: a fresh mint only
                    // grows, and `choose B < choose A` may need a smaller
                    // value than every member `A` has.
                    .chain(ctx.int_numerals.iter().copied().filter(|_| {
                        ctx.elem_sort == ctx.int_sort
                            && (plan.empty_but_member
                                || plan.members.as_ref().is_none_or(Vec::is_empty))
                    }))
                    .filter(move |v| seen.insert(*v));
                for v in candidates {
                    let allowed = group_allowed(
                        v,
                        &plan.group,
                        ctx.sets,
                        ctx.committed_members,
                        ctx.excluded,
                        ctx.values,
                        ctx.proxy_of,
                        picks,
                        ctx.fixed,
                        ctx.constraints,
                        ctx.int_sort,
                        ctx.manager,
                    );
                    if !allowed {
                        continue;
                    }
                    let mut trial = picks.clone();
                    for &(choose, _) in &plan.group {
                        if let (Some(proxy), Some(n)) =
                            (ctx.proxy_of.get(&choose), int_const(v, ctx.manager))
                        {
                            trial.insert(*proxy, n);
                        }
                    }
                    if !choose_constraints_hold(ctx.constraints, ctx.proxy_of, &trial, ctx.fixed) {
                        continue;
                    }
                    out.push(v);
                    if search(&plans[1..], fresh, &mut trial, out, ctx) {
                        *picks = trial;
                        return true;
                    }
                    out.pop();
                }
                false
            }
            let mut picks: FxHashMap<TermId, i64> = FxHashMap::default();
            let mut chosen: Vec<TermId> = Vec::new();
            let found = search(&plans, &fresh_pool, &mut picks, &mut chosen, &ctx);
            if !found {
                return false;
            }
            keep.extend(chosen.iter().copied());
            for (plan, &v) in plans.iter().zip(&chosen) {
                let &(_, first_set) = &plan.group[0];
                let class = peers_of(first_set, peers);
                // The set gains the value when a member is committed into it
                // (an empty value under a committed-true membership), or
                // when the value is a pin or hint the nonempty value lacks.
                if (plan.empty_but_member || plan.members.as_ref().is_some_and(|m| !m.is_empty()))
                    && !plan.members.as_ref().is_some_and(|m| m.contains(&v))
                {
                    grew |= grow_set(first_set, v, &class, classes, values, fresh, used, &keep);
                }
                for &(choose, _) in &plan.group {
                    choose_values.insert(choose, Some(v));
                }
            }

            // The sets the Boolean model says each choose is a member of
            // gain its value; a committed-false membership it contradicts
            // declines the sort, and a committed-false membership of the
            // choose elsewhere forbids the value for that set from now on.
            for &(choose, own) in &chooses_here {
                let Some(Some(v)) = choose_values.get(&choose) else {
                    continue;
                };
                for &other in sets {
                    if other == own {
                        continue;
                    }
                    match committed_members.get(&(choose, other)).copied().flatten() {
                        Some(true) => {
                            if excluded.get(&other).is_some_and(|xs| xs.contains(v)) {
                                return false;
                            }
                            let class = peers_of(other, peers);
                            grew |=
                                grow_set(other, *v, &class, classes, values, fresh, used, &keep);
                        }
                        Some(false) => {
                            if values
                                .get(&other)
                                .cloned()
                                .flatten()
                                .is_some_and(|m| m.contains(v))
                            {
                                return false;
                            }
                            excluded.entry(other).or_default().insert(*v);
                        }
                        None => {}
                    }
                }
            }
            if !grew {
                break;
            }
            // Every compound over a grown class reads its operands again.
            for &t in order {
                if !is_opaque_set(t, manager) {
                    values.remove(&t);
                }
            }
            for &t in order {
                structural_value(t, values, peers, elem_values, ite_branch, manager);
            }
        }

        if choose_values.values().any(Option::is_none) {
            return false;
        }
        for (choose, value) in choose_values {
            if let Some(v) = value {
                used.insert(v);
                elem_values.insert(choose, Some(v));
                model.set(choose, v);
            }
        }

        true
    }

    fn synth_publish_opaque_sets(
        &self,
        elem_sort: SortId,
        sets: &[TermId],
        model: &mut dyn ModelSink,
        manager: &mut TermManager,
        st: &SortSynth,
    ) -> Vec<TermId> {
        let eq_true = &st.eq_true;
        let peers = &st.peers;
        let values = &st.values;
        let peers_of = synth_peers_of;
        // ======== publish: opaque terms only (compounds fold structurally) ========
        let mut installed: Vec<TermId> = Vec::new();
        let debug = tracing::enabled!(target: "nixie_solver::model", tracing::Level::DEBUG);
        if debug {
            let eq_atoms: Vec<TermId> = eq_true.iter().map(|&(a, b)| manager.mk_eq(a, b)).collect();
            let printer = nixie_core::smtlib::Printer::new(manager);
            for &t in sets {
                tracing::debug!(target: "nixie_solver::model",
                    "[set-model] candidate {} opaque={} value={:?} peers={:?}",
                    printer.print_term(t),
                    is_opaque_set(t, manager),
                    values
                        .get(&t)
                        .cloned()
                        .flatten()
                        .map(|v| v.iter().map(|e| printer.print_term(*e)).collect::<Vec<_>>()),
                    peers_of(t, peers)
                        .iter()
                        .map(|p| printer.print_term(*p))
                        .collect::<Vec<_>>()
                );
            }
            for (&(a, b), atom) in eq_true.iter().zip(&eq_atoms) {
                let atom = *atom;
                let sat_value = self.host.sat_atom_value(atom);
                tracing::debug!(target: "nixie_solver::model",
                    "[set-model] eq true: {} = {} | atom model entry: {:?} (defaulted {}) sat {:?}",
                    printer.print_term(a),
                    printer.print_term(b),
                    model.get(atom).map(|v| printer.print_term(v)),
                    model.get(atom).is_some_and(|_| model.is_defaulted(atom)),
                    sat_value
                );
            }
        }
        for &t in sets {
            if !is_opaque_set(t, manager) {
                continue;
            }
            if let Some(Some(elems)) = values.get(&t) {
                // Sort sanity: every element of a synthesized value must
                // carry the set's element sort. The datatype
                // reconstruction defaults tuple-sorted variables with
                // constructors of the wrong arity (an internally-declared
                // tuple sort resolved by prefix), and printing such a
                // value would publish an ill-sorted – wrong – model.
                // Declining is the honest answer.
                // An element may spell a declared constant the model values
                // (a record field reading another state variable): the
                // printed value is closed with those values, and a set
                // whose element spells a constant without one is left to
                // the printer's default – an open value would not read back
                // (issue #205).
                let mut closed: Vec<TermId> = Vec::with_capacity(elems.len());
                let mut closable = true;
                for &e in elems {
                    let mut map: FxHashMap<TermId, TermId> = FxHashMap::default();
                    for var in nixie_core::ast::traversal::collect_free_vars(e, manager) {
                        match model.get(var).filter(|v| is_value_term(*v, manager)) {
                            Some(value) => {
                                map.insert(var, value);
                            }
                            None => closable = false,
                        }
                    }
                    if !closable {
                        break;
                    }
                    closed.push(if map.is_empty() {
                        e
                    } else {
                        manager.substitute(e, &map)
                    });
                }
                if !closable {
                    continue;
                }
                let elems = &closed;
                let well_sorted = elems
                    .iter()
                    .all(|&e| manager.get(e).is_some_and(|d| d.sort == elem_sort));
                if !well_sorted {
                    continue;
                }
                let mut elems = elems.clone();
                elems.sort_unstable();
                let set_sort = manager
                    .get(t)
                    .map(|d| d.sort)
                    .unwrap_or_else(|| manager.sorts.set(elem_sort));
                let mut acc = manager.mk_set_empty_at(set_sort);
                for &e in &elems {
                    let singleton = manager.mk_set_singleton(e);
                    acc = manager.mk_set_union(acc, singleton);
                }

                model.set(t, acc);
                installed.push(t);
            }
        }

        installed
    }

    fn synth_verify_or_rollback(
        &self,
        survey: &ModelSurvey,
        elem_sort: SortId,
        elements: &[TermId],
        sets: &[TermId],
        installed: &[TermId],
        model: &mut dyn ModelSink,
        manager: &mut TermManager,
        st: &SortSynth,
    ) {
        let debug = tracing::enabled!(target: "nixie_solver::model", tracing::Level::DEBUG);
        let target = &st.target;
        let eq_true = &st.eq_true;
        let eq_false = &st.eq_false;
        let subset_true = &st.subset_true;
        let subset_false = &st.subset_false;
        // ======== verify, then roll back on any definite mismatch ========
        // Commitments first (the atoms are cheap to read while `manager`
        // is freely borrowable); the view second.
        let mut member_checks: Vec<(TermId, TermId, bool)> = Vec::new();
        for &t in sets {
            for &e in elements {
                let atom = manager.mk_set_member(e, t);
                if let Some(b) = self.committed_bool_model(atom, model, manager) {
                    member_checks.push((e, t, b));
                }
            }
        }
        let mut choose_checks: Vec<(TermId, TermId, bool)> = Vec::new();
        for &(choose, set) in &survey.chooses {
            if !sets.contains(&set) {
                continue;
            }
            let atom = manager.mk_set_member(choose, set);
            if let Some(b) = self.committed_bool_model(atom, model, manager) {
                choose_checks.push((choose, set, b));
            }
        }
        let mut eq_checks: Vec<(TermId, TermId)> = eq_true.clone();
        eq_checks.retain(|(a, b)| sets.contains(a) && sets.contains(b));
        let mut subset_checks: Vec<(TermId, TermId)> = subset_true.clone();
        subset_checks.retain(|(a, b)| sets.contains(a) && sets.contains(b));
        let target_checks: Vec<(TermId, i64)> = sets
            .iter()
            .filter(|&&t| !is_rel_shaped(t, manager))
            .filter_map(|t| target.get(t).map(|c| (*t, *c)))
            .collect();

        let printer = nixie_core::smtlib::Printer::new(manager);
        let ok = {
            let mut view = SetView::new(model, manager);
            let mut ok = true;
            for &(t, want) in &target_checks {
                if view.card(t) != Some(want) {
                    if debug {
                        tracing::debug!(target: "nixie_solver::model",
                            "[set-model] declined: |{}| = {:?}, target {want}",
                            printer.print_term(t),
                            view.card(t)
                        );
                    }
                    ok = false;
                    break;
                }
            }
            if ok {
                for &(a, b) in &eq_checks {
                    if view.set_eq(a, b) == Some(false) {
                        if debug {
                            tracing::debug!(target: "nixie_solver::model",
                                "[set-model] declined: {} = {} is committed, values {:?} / {:?}",
                                printer.print_term(a),
                                printer.print_term(b),
                                view.elements(a),
                                view.elements(b)
                            );
                        }
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                for &(a, b) in &subset_checks {
                    if view.subset(a, b) == Some(false) {
                        if debug {
                            tracing::debug!(target: "nixie_solver::model",
                                "[set-model] declined: committed subset {} ⊆ {} fails",
                                printer.print_term(a),
                                printer.print_term(b)
                            );
                        }
                        ok = false;
                        break;
                    }
                }
            }
            // The denials. The reduction owes every denied pair a place
            // where the two sides differ, so a denied equality whose two
            // values are one set means an axiom was never stated – the
            // atom was free, and the assertion that rests on it is false
            // in these values (issue #194: `p = {}`, `d = {}` and
            // `p \cap d` held apart from `{}`, published as three empty
            // sets). Declining keeps that out of the model whatever left
            // the atom free.
            if ok {
                for &(a, b) in eq_false {
                    if view.set_eq(a, b) == Some(true) {
                        if debug {
                            tracing::debug!(target: "nixie_solver::model",
                                "[set-model] declined: {} = {} is denied, both values {:?}",
                                printer.print_term(a),
                                printer.print_term(b),
                                view.elements(a)
                            );
                        }
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                for &(a, b) in subset_false {
                    if view.subset(a, b) == Some(true) {
                        if debug {
                            tracing::debug!(target: "nixie_solver::model",
                                "[set-model] declined: denied subset {} ⊆ {} holds",
                                printer.print_term(a),
                                printer.print_term(b)
                            );
                        }
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                for &(e, t, committed) in &member_checks {
                    if view.member(e, t) == Some(!committed) {
                        if debug {
                            tracing::debug!(target: "nixie_solver::model",
                                "[set-model] declined: {} ∈ {} is committed {committed}, value {:?}",
                                printer.print_term(e),
                                printer.print_term(t),
                                view.elements(t)
                            );
                        }
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                for &(choose, set, committed) in &choose_checks {
                    if view.member(choose, set) == Some(!committed) {
                        if debug {
                            tracing::debug!(target: "nixie_solver::model",
                                "[set-model] declined: choose {} ∈ {} is committed {committed}",
                                printer.print_term(choose),
                                printer.print_term(set)
                            );
                        }
                        ok = false;
                        break;
                    }
                }
            }
            ok
        };

        if !ok {
            if debug {
                tracing::debug!(target: "nixie_solver::model",
                    "[set-model] sort {elem_sort:?} rolled back, {} entries",
                    installed.len()
                );
            }
            for t in installed {
                model.remove(*t);
            }
        } else if debug {
            tracing::debug!(target: "nixie_solver::model",
                "[set-model] sort {elem_sort:?} installed {} of {} sets: {:?}",
                installed.len(),
                sets.len(),
                installed
                    .iter()
                    .map(|t| printer.print_term(*t))
                    .collect::<Vec<_>>()
            );
        }
    }

    /// Synthesize values for the relation compounds, cross-sort.
    ///
    /// Operands and compound live in different element sorts (the
    /// transposed, paired, joined or diagonalized tuple sorts), so these
    /// run after every sort's opaque values are installed, reading the
    /// operands through [`SetView`] (which resolves installed entries,
    /// including rel entries from earlier fixpoint rounds – nesting) and
    /// building the compound's canonical value with the tuple builders.
    /// Every installed entry is verified against its arithmetic
    /// cardinality target and its committed membership atoms; a definite
    /// mismatch rolls the rel entries back (the per-sort values stay).
    fn synthesize_rel_values(
        &self,
        survey: &ModelSurvey,
        model: &mut dyn ModelSink,
        manager: &mut TermManager,
    ) {
        // The rel terms of the survey, outermost-last is unnecessary – a
        // bounded fixpoint handles any nesting order.
        let rel_terms: Vec<TermId> = survey
            .sets
            .iter()
            .copied()
            .filter(|&t| is_rel_shaped(t, manager))
            .collect();
        if rel_terms.is_empty() {
            return;
        }

        let mut installed: Vec<TermId> = Vec::new();
        // Fixpoint: nested rel compounds read rel entries from earlier
        // rounds; the round count is bounded by the nesting depth.
        for _round in 0..4 {
            let mut changed = false;
            for &t in &rel_terms {
                if model.get(t).is_some() {
                    continue;
                }
                let value: Option<Vec<TermId>> = {
                    let mut view = SetView::new(model, manager);
                    match manager.get(t).map(|d| d.kind.clone()) {
                        Some(TermKind::SetRelTranspose(r)) => view.elements(r).map(|elems| {
                            elems
                                .iter()
                                .map(|&v| reverse_tuple_value(v, manager))
                                .collect()
                        }),
                        Some(TermKind::SetRelIden(x)) => view.elements(x).map(|elems| {
                            elems
                                .iter()
                                .map(|&v| duplicate_tuple_value(v, manager))
                                .collect()
                        }),
                        Some(TermKind::SetRelProduct(a, b)) => {
                            match (view.elements(a), view.elements(b)) {
                                (Some(xs), Some(ys)) => {
                                    const MAX_REL_PRODUCT: usize = 4096;
                                    if xs.len().saturating_mul(ys.len()) > MAX_REL_PRODUCT {
                                        None
                                    } else {
                                        let mut out = Vec::with_capacity(xs.len() * ys.len());
                                        let mut ok = true;
                                        'outer: for &u in &xs {
                                            for &v in &ys {
                                                match concat_values(u, v, manager) {
                                                    Some(glued) => out.push(glued),
                                                    None => {
                                                        ok = false;
                                                        break 'outer;
                                                    }
                                                }
                                            }
                                        }
                                        if ok { Some(out) } else { None }
                                    }
                                }
                                _ => None,
                            }
                        }
                        Some(TermKind::SetRelJoin(r1, r2)) => {
                            const MAX_JOIN_VALUE_PAIRS: usize = 4096;
                            match (view.elements(r1), view.elements(r2)) {
                                // Pair budget, mirroring the product arm's:
                                // an on-demand query over big operand values
                                // must decline, not blow up (`None` is the
                                // honest echo).
                                (Some(us), Some(vs))
                                    if us.len().saturating_mul(vs.len())
                                        <= MAX_JOIN_VALUE_PAIRS =>
                                {
                                    let mut out = Vec::new();
                                    let mut ok = true;
                                    'join: for &u in &us {
                                        for &v in &vs {
                                            match join_glue_values(u, v, manager) {
                                                Some(Some(glued)) => out.push(glued),
                                                Some(None) => {}
                                                None => {
                                                    ok = false;
                                                    break 'join;
                                                }
                                            }
                                        }
                                    }
                                    if ok { Some(out) } else { None }
                                }
                                _ => None,
                            }
                        }
                        _ => None,
                    }
                };
                if let Some(mut elems) = value {
                    elems.sort_unstable();
                    elems.dedup();
                    let set_sort = manager.get(t).map(|d| d.sort);
                    let elem_ok = set_element_sort(t, manager).is_some_and(|es| {
                        elems
                            .iter()
                            .all(|&e| manager.get(e).is_some_and(|d| d.sort == es))
                    });
                    if !elem_ok {
                        continue;
                    }
                    if let Some(set_sort) = set_sort {
                        let mut acc = manager.mk_set_empty_at(set_sort);
                        for &e in &elems {
                            let singleton = manager.mk_set_singleton(e);
                            acc = manager.mk_set_union(acc, singleton);
                        }
                        model.set(t, acc);
                        installed.push(t);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // ======== verify the installed rel entries ========
        // Targets: the arithmetic solver's word for the compound's size.
        let int_entry = |t: TermId, manager: &TermManager| -> Option<i64> {
            match manager.get(t).map(|d| &d.kind) {
                Some(TermKind::IntConst(n)) => num_traits::ToPrimitive::to_i64(n),
                _ => None,
            }
        };
        let mut ok = true;
        for &t in &installed {
            let card = manager.mk_set_card(t);
            let want: Option<i64> = self.host.arith().value(card).map_or_else(
                || model.get(card).and_then(|v| int_entry(v, manager)),
                |r| Some(r.to_integer()),
            );
            let Some(want) = want else {
                continue;
            };
            let got = {
                let mut view = SetView::new(model, manager);
                view.card(t)
            };
            if got != Some(want) {
                ok = false;
                break;
            }
        }
        // Committed membership atoms over the rel compounds.
        if ok {
            'checks: for &t in &installed {
                let Some(es) = set_element_sort(t, manager) else {
                    continue;
                };
                let empty: Vec<TermId> = Vec::new();
                let elems = survey.elements.get(&es).unwrap_or(&empty);
                for &e in elems {
                    let atom = manager.mk_set_member(e, t);
                    let Some(committed) = self.committed_bool_model(atom, model, manager) else {
                        continue;
                    };
                    let got = {
                        let mut view = SetView::new(model, manager);
                        view.member(e, t)
                    };
                    if got == Some(!committed) {
                        ok = false;
                        break 'checks;
                    }
                }
            }
        }
        if !ok {
            for t in &installed {
                model.remove(*t);
            }
        }
    }

    /// The partner of a **committed-true** equality mentioning `e`, if
    /// one exists: the term whose value `e`'s value must equal.
    fn skolem_pinned_to(&self, e: TermId, manager: &TermManager) -> Option<TermId> {
        let mut found = None;
        self.host.for_each_constraint(&mut |val, constraint| {
            if found.is_some() || val != LBool::True {
                return;
            }
            if let AtomConstraint::Eq(l, r) = constraint {
                if l == e {
                    found = self.genuine_pin_target(r, e, manager);
                } else if r == e {
                    found = self.genuine_pin_target(l, e, manager);
                }
            }
        });
        found
    }

    /// Whether some *other* element currently carries the same value as
    /// `e` with a committed membership that differs on a set both have
    /// decided – the value-collision repair's criterion, asked before a
    /// default is overridden.
    fn value_disagrees(
        &self,
        e: TermId,
        value: TermId,
        elements: &[TermId],
        sets: &[TermId],
        elem_values: &FxHashMap<TermId, Option<TermId>>,
        model: &dyn ModelSink,
        manager: &mut TermManager,
    ) -> bool {
        let reference = self.membership_vector(e, sets, model, manager);
        elements
            .iter()
            .filter(|&o| *o != e && elem_values.get(o) == Some(&Some(value)))
            .map(|o| self.membership_vector(*o, sets, model, manager))
            .any(|other| {
                reference
                    .iter()
                    .zip(other.iter())
                    .any(|(a, b)| matches!((a, b), (Some(x), Some(y)) if x != y))
            })
    }

    /// An element's committed membership in every set of its sort, in
    /// `sets` order (`None` where the encoder gave the atom no variable).
    fn membership_vector(
        &self,
        t: TermId,
        sets: &[TermId],
        model: &dyn ModelSink,
        manager: &mut TermManager,
    ) -> Vec<Option<bool>> {
        sets.iter()
            .map(|&set| self.committed_bool_model(manager.mk_set_member(t, set), model, manager))
            .collect()
    }

    /// The partner of a committed-true equality, when it actually pins
    /// `e`'s value. A partner that *contains* `e` pins nothing: the tuple
    /// surjectivity axioms state `e = (sel₁ e, sel₂ e)` for every
    /// tuple-sorted term, and treating that self-referential equality as
    /// a pin made the collision repair refuse to re-mint skolems whose
    /// stale default collided with a genuine element – the whole sort's
    /// display then declined (found on a tuple-variable join: the
    /// extensionality witness `@set_ext` sat "pinned" to its own
    /// selector rebuild beside `t = (1,2)`). Explicit-stack walk: the
    /// partner is small, but user input nests arbitrarily.
    fn genuine_pin_target(
        &self,
        partner: TermId,
        e: TermId,
        manager: &TermManager,
    ) -> Option<TermId> {
        if partner == e {
            return None;
        }
        let mut stack = vec![partner];
        let mut seen: FxHashSet<TermId> = FxHashSet::default();
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            if t == e {
                return None;
            }
            let Some(data) = manager.get(t) else { continue };
            stack.extend(nixie_core::ast::traversal::get_children(&data.kind));
        }
        Some(partner)
    }

    /// Whether an element's *value* is genuinely pinned by a constraint:
    ///
    /// * a **committed-true equality** mentioning it – an asserted or
    ///   derived `e = v` fixes the value (a *refuted* equality fixes
    ///   nothing; the counting guards are exactly this shape, and every
    ///   derived tuple element sits in one, so treating guards as pins
    ///   made the collision repair decline the whole sort);
    /// * any **order/disequality constraint** mentioning it – those bound
    ///   arithmetic values and only exist for numeric elements.
    fn element_value_is_pinned(&self, e: TermId, manager: &TermManager) -> bool {
        let mut pinned = false;
        self.host.for_each_constraint(&mut |val, constraint| {
            if pinned {
                return;
            }
            match constraint {
                AtomConstraint::Eq(l, r) => {
                    if (l == e || r == e) && val == LBool::True {
                        let partner = if l == e { r } else { l };
                        if self.genuine_pin_target(partner, e, manager).is_some() {
                            pinned = true;
                        }
                    }
                }
                AtomConstraint::Lt(l, r)
                | AtomConstraint::Le(l, r)
                | AtomConstraint::Gt(l, r)
                | AtomConstraint::Ge(l, r) => {
                    if l == e || r == e {
                        pinned = true;
                    }
                }
            }
        });
        pinned
    }

    /// The committed truth of a Boolean atom: the model entry first, then
    /// the SAT assignment.
    fn committed_bool_model(
        &self,
        atom: TermId,
        model: &dyn ModelSink,
        manager: &TermManager,
    ) -> Option<bool> {
        if let Some(v) = model.get(atom) {
            match manager.get(v).map(|d| &d.kind) {
                Some(TermKind::True) => return Some(true),
                Some(TermKind::False) => return Some(false),
                _ => {}
            }
        }
        match self.host.sat_atom_value(atom)? {
            LBool::True => Some(true),
            LBool::False => Some(false),
            _ => None,
        }
    }

    /// Mint a fresh **scalar** component value (no set nesting: a
    /// component of a tuple, not an element of a set-of-tuples).
    fn mint_component_value(
        &self,
        sort: SortId,
        used: &FxHashSet<TermId>,
        manager: &mut TermManager,
    ) -> Option<TermId> {
        let kind = manager.sorts.get(sort).map(|s| s.kind.clone());
        let mut candidate: i64 = 0;
        loop {
            let term = match &kind {
                Some(SortKind::Int) => manager.mk_int(num_bigint::BigInt::from(candidate)),
                Some(SortKind::Real) => manager.mk_real(Rational64::from_integer(candidate)),
                Some(SortKind::BitVec(w)) => {
                    manager.mk_bitvec(num_bigint::BigInt::from(candidate), *w)
                }
                Some(SortKind::String) => {
                    manager.mk_string_lit(&format!("__nixie_set_elem_{candidate}"))
                }
                _ => return None,
            };
            if !used.contains(&term) {
                return Some(term);
            }
            candidate += 1;
        }
    }

    /// Mint a fresh element value of `sort`, distinct from every value in
    /// `used`. `None` for sorts with no mintable witness.
    fn mint_element_value(
        &self,
        sort: SortId,
        used: &mut FxHashSet<TermId>,
        manager: &mut TermManager,
    ) -> Option<TermId> {
        // Walk down through Set nesting to a directly mintable base sort
        // (iteratively: sort nesting is finite but unbounded).
        let mut chain: Vec<SortId> = vec![sort];
        loop {
            let next = match manager.sorts.get(*chain.last()?).map(|s| s.kind.clone()) {
                Some(SortKind::Set(inner)) => inner,
                _ => break,
            };
            chain.push(next);
        }
        let base = *chain.last()?;
        let base_kind = manager.sorts.get(base).map(|s| s.kind.clone());
        // A tuple base (a relation's witnesses and join skolems are
        // exactly this shape): a fresh component per field.
        if matches!(&base_kind, Some(SortKind::Datatype(_))) {
            let fields = match manager.tuple_field_sorts_of(base) {
                Some(f) if !f.is_empty() && f.len() <= 8 => f,
                _ => return None,
            };
            let mut parts: Vec<TermId> = Vec::with_capacity(fields.len());
            for &field in &fields {
                // Each minted component enters `used` before the next, so
                // consecutive mints differ componentwise – without this
                // every minted tuple was `(0, 0)` and the second collision
                // repair mint failed outright (found as the join model's
                // `repair mint fail`).
                let component = self.mint_component_value(field, used, manager)?;
                used.insert(component);
                parts.push(component);
            }
            let mut term = manager.mk_tuple(&parts);
            for _level in chain[..chain.len() - 1].iter().rev() {
                term = manager.mk_set_singleton(term);
            }
            if used.contains(&term) {
                return None;
            }
            return Some(term);
        }
        let mut candidate: i64 = 0;
        let base_term = loop {
            let term = match &base_kind {
                Some(SortKind::Int) => manager.mk_int(num_bigint::BigInt::from(candidate)),
                Some(SortKind::Real) => manager.mk_real(Rational64::from_integer(candidate)),
                Some(SortKind::BitVec(w)) => {
                    manager.mk_bitvec(num_bigint::BigInt::from(candidate), *w)
                }
                Some(SortKind::String) => {
                    manager.mk_string_lit(&format!("__nixie_set_elem_{candidate}"))
                }
                _ => return None,
            };
            if !used.contains(&term) {
                break term;
            }
            candidate += 1;
        };
        // Wrap back up through the Set levels: a fresh singleton per level.
        let mut term = base_term;
        for level in chain[..chain.len() - 1].iter().rev() {
            let _ = level;
            term = manager.mk_set_singleton(term);
        }
        if used.contains(&term) {
            return None;
        }
        Some(term)
    }
}

/// The structural value of one set term from its operands (or its class
/// value for opaque terms). Iterative over the term DAG.
fn structural_value(
    t: TermId,
    values: &mut FxHashMap<TermId, Option<Vec<TermId>>>,
    peers: &FxHashMap<TermId, Vec<TermId>>,
    elem_values: &FxHashMap<TermId, Option<TermId>>,
    ite_branch: &FxHashMap<TermId, TermId>,
    manager: &mut TermManager,
) {
    if values.contains_key(&t) {
        return;
    }
    // The class peers of any one term: the list that contains it.
    let peers_of = |cur: TermId| -> Vec<TermId> {
        peers
            .values()
            .find(|v| v.contains(&cur))
            .cloned()
            .unwrap_or_else(|| vec![cur])
    };
    enum Frame {
        Open(TermId),
        Combine(TermId, usize),
    }
    let mut frames: Vec<Frame> = vec![Frame::Open(t)];
    let mut vals: Vec<Option<Vec<TermId>>> = Vec::new();
    while let Some(frame) = frames.pop() {
        match frame {
            Frame::Open(cur) => {
                if let Some(v) = values.get(&cur).cloned() {
                    vals.push(v);
                    continue;
                }
                let Some(kind) = manager.get(cur).map(|d| d.kind.clone()) else {
                    vals.push(None);
                    continue;
                };
                match kind {
                    TermKind::SetEmpty(_) => vals.push(Some(Vec::new())),
                    TermKind::SetSingleton(y) => {
                        // The element's value, resolved (and minted, where
                        // needed) before this pass ran.
                        vals.push(elem_values.get(&y).copied().flatten().map(|v| vec![v]));
                    }
                    TermKind::SetUniv(set_sort) => {
                        vals.push(universe_elements_of(manager, set_sort));
                    }
                    TermKind::Ite(_, _, _) => {
                        // Fold through the committed branch (the condition's
                        // Boolean model value, recorded in `ite_branch`
                        // before this pass); `combine` passes it through.
                        let base = vals.len();
                        frames.push(Frame::Combine(cur, base));
                        // An undecidable condition leaves the term without
                        // a value: an empty passthrough below.
                        let branch = ite_branch_of(cur, ite_branch);
                        let base = vals.len();
                        frames.push(Frame::Combine(cur, base));
                        if let Some(branch) = branch {
                            frames.push(Frame::Open(branch));
                        }
                    }
                    TermKind::SetUnion(a, b)
                    | TermKind::SetInter(a, b)
                    | TermKind::SetMinus(a, b) => {
                        let base = vals.len();
                        frames.push(Frame::Combine(cur, base));
                        frames.push(Frame::Open(b));
                        frames.push(Frame::Open(a));
                    }
                    TermKind::SetComplement(inner) => {
                        let base = vals.len();
                        frames.push(Frame::Combine(cur, base));
                        frames.push(Frame::Open(inner));
                    }
                    // Opaque: any **peer's** value – of `cur`, not of the
                    // term the walk started at. A union's operand is a mux
                    // variable whose class holds a singleton, and reading the
                    // union's own peers there (a domain variable and the
                    // union itself, neither valued yet) left the operand, and
                    // with it the union and the domain, unassigned.
                    _ => {
                        let peer_value = peers_of(cur)
                            .iter()
                            .filter_map(|p| values.get(p).cloned())
                            .find(Option::is_some)
                            .flatten();
                        vals.push(peer_value);
                    }
                }
            }
            Frame::Combine(cur, base) => {
                let parts = vals.split_off(base);
                let combined = combine_lists(cur, parts, manager);
                values.insert(cur, combined.clone());
                vals.push(combined);
            }
        }
    }
    if let Some(v) = vals.pop().flatten()
        && !values.contains_key(&t)
    {
        values.insert(t, Some(v));
    }
}

/// The committed branch of an ite set term: the one `ite_branch` recorded
/// from the condition's Boolean model value.  Without a decided condition
/// the term has no value of its own to fold through – before issue #85 this
/// fell back to "the branch whose value is known, else the then-branch",
/// which valued `(ite c A B)` as `A` under `c = false` and printed a choose
/// of it that was no member of the set the term denoted.
fn ite_branch_of(t: TermId, ite_branch: &FxHashMap<TermId, TermId>) -> Option<TermId> {
    ite_branch.get(&t).copied()
}

/// Combine operand lists per the compound's kind.
fn combine_lists(
    term: TermId,
    parts: Vec<Option<Vec<TermId>>>,
    manager: &mut TermManager,
) -> Option<Vec<TermId>> {
    match manager.get(term).map(|d| d.kind.clone()) {
        Some(TermKind::SetUnion(_, _)) => {
            let mut out: Vec<TermId> = Vec::new();
            for part in parts {
                out.extend(part?);
            }
            out.sort_unstable();
            out.dedup();
            Some(out)
        }
        Some(TermKind::SetInter(_, _)) => {
            let mut iter = parts.into_iter();
            let mut acc = iter.next()??;
            for part in iter {
                let other = part?;
                acc.retain(|v| other.contains(v));
            }
            Some(acc)
        }
        Some(TermKind::SetMinus(_, _)) => {
            let mut iter = parts.into_iter();
            let mut acc = iter.next()??;
            for part in iter {
                let sub = part?;
                acc.retain(|v| !sub.contains(v));
            }
            Some(acc)
        }
        Some(TermKind::SetComplement(_)) => {
            // The universe minus the operand, over an enumerable sort.
            let inner = parts.into_iter().next()??;
            let set_sort = manager.get(term)?.sort;
            let universe = universe_elements_of(manager, set_sort)?;
            let mut out: Vec<TermId> = universe
                .into_iter()
                .filter(|v| !inner.contains(v))
                .collect();
            out.sort_unstable();
            Some(out)
        }
        // Passthrough of the taken branch.
        Some(TermKind::Ite(_, _, _)) => parts.into_iter().next().flatten(),
        _ => None,
    }
}

/// Kahn topological order (subclasses first); cycle remainders appended in
/// arrival order (verification catches any inconsistency this leaves).
fn topo_order(nodes: &[TermId], edges: &[(TermId, TermId)]) -> Vec<TermId> {
    let mut indegree: FxHashMap<TermId, usize> = FxHashMap::default();
    for &n in nodes {
        indegree.entry(n).or_insert(0);
    }
    for &(from, to) in edges {
        if indegree.contains_key(&to) {
            *indegree.entry(to).or_insert(0) += 1;
        }
        let _ = from;
    }
    let mut queue: Vec<TermId> = nodes
        .iter()
        .copied()
        .filter(|n| indegree.get(n).is_some_and(|d| *d == 0))
        .collect();
    let mut out: Vec<TermId> = Vec::with_capacity(nodes.len());
    while let Some(n) = queue.pop() {
        out.push(n);
        for &(from, to) in edges {
            if from == n
                && let Some(d) = indegree.get_mut(&to)
            {
                *d -= 1;
                if *d == 0 {
                    queue.push(to);
                }
            }
        }
    }
    for &n in nodes {
        if !out.contains(&n) {
            out.push(n);
        }
    }
    out
}

fn set_element_sort(t: TermId, manager: &TermManager) -> Option<SortId> {
    let sort = manager.get(t)?.sort;
    match manager.sorts.get(sort).map(|s| &s.kind) {
        Some(SortKind::Set(e)) => Some(*e),
        _ => None,
    }
}

/// The components of a *value* term: a tuple constructor's arguments, or
/// the value itself as a one-field tuple (plain-set elements in products).
fn value_components(v: TermId, manager: &mut TermManager) -> Vec<TermId> {
    match manager.get(v).map(|d| d.kind.clone()) {
        Some(TermKind::DtConstructor { args, .. }) if !args.is_empty() => args.to_vec(),
        _ => vec![v],
    }
}

/// The component-reversed tuple of a value.
fn reverse_tuple_value(v: TermId, manager: &mut TermManager) -> TermId {
    let mut parts = value_components(v, manager);
    parts.reverse();
    manager.mk_tuple(&parts)
}

/// The diagonal pair of a value.
fn duplicate_tuple_value(v: TermId, manager: &mut TermManager) -> TermId {
    manager.mk_tuple(&[v, v])
}

/// The full concatenation of two values (the product's pairing).
fn concat_values(u: TermId, v: TermId, manager: &mut TermManager) -> Option<TermId> {
    let mut parts = value_components(u, manager);
    parts.extend(value_components(v, manager));
    Some(manager.mk_tuple(&parts))
}

/// The join glue of two values: `u`'s components except the last, then
/// `v`'s except the first – when the boundary components match. The outer
/// `None` marks a malformed value; the inner `None` a non-matching pair.
fn join_glue_values(u: TermId, v: TermId, manager: &mut TermManager) -> Option<Option<TermId>> {
    let us = value_components(u, manager);
    let vs = value_components(v, manager);
    let (Some(last_u), Some(first_v)) = (us.last().copied(), vs.first().copied()) else {
        return None;
    };
    if last_u != first_v {
        return Some(None);
    }
    let mut parts: Vec<TermId> = us[..us.len().saturating_sub(1)].to_vec();
    parts.extend(vs[1..].to_vec());
    Some(Some(manager.mk_tuple(&parts)))
}

/// Whether a term is one of the reduction's own existential witnesses: a
/// disequality pair witness (`@set_ext_*`) or a join middle
/// (`@set_join_*`). Their values are the solver's to choose; any default
/// they carry can be overridden by a fresh distinct witness.
fn is_our_set_skolem(t: TermId, manager: &TermManager) -> bool {
    match manager.get(t).map(|d| &d.kind) {
        Some(TermKind::Var(n)) => {
            let name = manager.resolve_str(*n);
            nixie_core::reserved::is_reserved_tag(name, "set-ext")
                || nixie_core::reserved::is_reserved_tag(name, "set-join")
        }
        _ => false,
    }
}

/// The integer a numeral term spells.
fn int_const(t: TermId, manager: &TermManager) -> Option<i64> {
    match manager.get(t).map(|d| &d.kind) {
        Some(TermKind::IntConst(n)) => num_traits::ToPrimitive::to_i64(n),
        _ => None,
    }
}

/// The two sides of an arithmetic constraint.
fn constraint_sides(c: &AtomConstraint) -> [TermId; 2] {
    match c {
        AtomConstraint::Eq(l, r)
        | AtomConstraint::Lt(l, r)
        | AtomConstraint::Le(l, r)
        | AtomConstraint::Gt(l, r)
        | AtomConstraint::Ge(l, r) => [*l, *r],
    }
}

/// What a constraint side that is not a choose's proxy reads.
#[derive(Clone, Copy, Debug)]
enum FixedSide {
    /// A numeral, or a term outside the picks with the tableau's value.
    Int(i64),
    /// An `ite` over the proxies: its committed branch's term.
    Branch(TermId),
}

/// Whether every arithmetic constraint over the chooses' proxies holds
/// under the picks so far (a constraint with an unpicked side is open, and
/// open constraints are not violated).
fn choose_constraints_hold(
    constraints: &[AtomConstraint],
    proxy_of: &FxHashMap<TermId, TermId>,
    picks: &FxHashMap<TermId, i64>,
    fixed: &FxHashMap<TermId, FixedSide>,
) -> bool {
    let side = |t: TermId| -> Option<i64> {
        let mut cur = t;
        for _ in 0..8 {
            // A choose's own proxy (the purification `choose = $p` names
            // both) reads the choose's pick.
            if let Some(proxy) = proxy_of.get(&cur) {
                return picks.get(proxy).copied();
            }
            if proxy_of.values().any(|p| *p == cur) {
                return picks.get(&cur).copied();
            }
            match fixed.get(&cur) {
                Some(FixedSide::Int(n)) => return Some(*n),
                Some(FixedSide::Branch(next)) if *next != cur => cur = *next,
                _ => return None,
            }
        }
        None
    };
    constraints.iter().all(|c| {
        // A constraint between a choose and its own proxy (`choose = $p`,
        // the purification) is a tautology on the picks.
        let (l, r) = (constraint_sides(c)[0], constraint_sides(c)[1]);
        let (l, r) = (
            proxy_of.get(&l).copied().unwrap_or(l),
            proxy_of.get(&r).copied().unwrap_or(r),
        );
        if l == r {
            return true;
        }
        let Some(a) = side(l) else {
            return true;
        };
        let Some(b) = side(r) else {
            return true;
        };
        match c {
            AtomConstraint::Eq(..) => a == b,
            AtomConstraint::Lt(..) => a < b,
            AtomConstraint::Le(..) => a <= b,
            AtomConstraint::Gt(..) => a > b,
            AtomConstraint::Ge(..) => a >= b,
        }
    })
}

/// Whether `v` can be this choose's value: every set the choose is
/// committed out of leaves it out, and every set the choose is committed
/// into may hold it (nothing that set must leave out has it already).
fn value_allowed(
    v: TermId,
    choose: TermId,
    sets: &[TermId],
    committed_members: &FxHashMap<(TermId, TermId), Option<bool>>,
    excluded: &FxHashMap<TermId, FxHashSet<TermId>>,
    values: &FxHashMap<TermId, Option<Vec<TermId>>>,
) -> bool {
    sets.iter().all(|&other| {
        let holds = values
            .get(&other)
            .cloned()
            .flatten()
            .is_some_and(|m| m.contains(&v));
        match committed_members.get(&(choose, other)).copied().flatten() {
            Some(false) => !holds,
            Some(true) => !excluded.get(&other).is_some_and(|xs| xs.contains(&v)),
            None => true,
        }
    })
}

/// Whether `v` can be the value of every choose in `group` (the chooses
/// of one set value, which share one value): see [`candidate_allowed`] for
/// each.
fn group_allowed(
    v: TermId,
    group: &[(TermId, TermId)],
    sets: &[TermId],
    committed_members: &FxHashMap<(TermId, TermId), Option<bool>>,
    excluded: &FxHashMap<TermId, FxHashSet<TermId>>,
    values: &FxHashMap<TermId, Option<Vec<TermId>>>,
    proxy_of: &FxHashMap<TermId, TermId>,
    picks: &FxHashMap<TermId, i64>,
    fixed: &FxHashMap<TermId, FixedSide>,
    constraints: &[AtomConstraint],
    int_sort: SortId,
    manager: &TermManager,
) -> bool {
    group.iter().all(|&(choose, _)| {
        candidate_allowed(
            v,
            choose,
            sets,
            committed_members,
            excluded,
            values,
            proxy_of,
            picks,
            fixed,
            constraints,
            int_sort,
            manager,
        )
    })
}

/// Whether `v` can be `choose`'s value: the memberships permit it (see
/// [`value_allowed`]) and, over the integers, the arithmetic constraints
/// on the chooses hold with it picked for the choose's proxy.
fn candidate_allowed(
    v: TermId,
    choose: TermId,
    sets: &[TermId],
    committed_members: &FxHashMap<(TermId, TermId), Option<bool>>,
    excluded: &FxHashMap<TermId, FxHashSet<TermId>>,
    values: &FxHashMap<TermId, Option<Vec<TermId>>>,
    proxy_of: &FxHashMap<TermId, TermId>,
    picks: &FxHashMap<TermId, i64>,
    fixed: &FxHashMap<TermId, FixedSide>,
    constraints: &[AtomConstraint],
    int_sort: SortId,
    manager: &TermManager,
) -> bool {
    if !value_allowed(v, choose, sets, committed_members, excluded, values) {
        return false;
    }
    match (proxy_of.get(&choose), int_const(v, manager)) {
        (Some(proxy), Some(n)) if manager.get(v).is_some_and(|d| d.sort == int_sort) => {
            let mut trial = picks.clone();
            trial.insert(*proxy, n);
            choose_constraints_hold(constraints, proxy_of, &trial, fixed)
        }
        _ => true,
    }
}

/// Whether `t` is one of the encoder's purification proxies (`$p*`-style
/// reserved names): the arithmetic pass gives an unconstrained one a
/// default, so its model entry is no value of the term it stands for.
fn is_encoder_var(t: TermId, manager: &TermManager) -> bool {
    matches!(
        manager.get(t).map(|d| &d.kind),
        Some(TermKind::Var(n)) if nixie_core::reserved::is_encoder_proxy(manager.resolve_str(*n))
    )
}

/// Whether a set term is one of the four relation operators.
fn is_rel_shaped(t: TermId, manager: &TermManager) -> bool {
    matches!(
        manager.get(t).map(|d| &d.kind),
        Some(
            TermKind::SetRelJoin(_, _)
                | TermKind::SetRelProduct(_, _)
                | TermKind::SetRelTranspose(_)
                | TermKind::SetRelIden(_)
        )
    )
}

/// Whether `t` can serve directly as a *value*: a ground constant, or a
/// tuple constructor (whose own components are resolved recursively by
/// the callers' sweeps).
fn is_value_term(t: TermId, manager: &TermManager) -> bool {
    matches!(
        manager.get(t).map(|d| &d.kind),
        Some(
            TermKind::True
                | TermKind::False
                | TermKind::IntConst(_)
                | TermKind::RealConst(_)
                | TermKind::BitVecConst { .. }
                | TermKind::StringLit(_)
                | TermKind::FfConst { .. }
                | TermKind::FpLit { .. }
                | TermKind::FpPlusInfinity { .. }
                | TermKind::FpMinusInfinity { .. }
                | TermKind::FpPlusZero { .. }
                | TermKind::FpMinusZero { .. }
                | TermKind::FpNaN { .. }
                | TermKind::DtConstructor { .. }
                | TermKind::SetEmpty(_)
                | TermKind::SetSingleton(_)
                | TermKind::SetUnion(_, _)
        )
    )
}

/// Whether a term is an opaque set (its membership atoms are free, its
/// value decided by the model): a variable, an application, a select.
fn is_opaque_set(t: TermId, manager: &TermManager) -> bool {
    matches!(
        manager.get(t).map(|d| &d.kind),
        Some(
            TermKind::Var(_)
                | TermKind::Apply { .. }
                | TermKind::Select(_, _)
                | TermKind::DtSelector { .. }
        )
    )
}

/// Structural depth of a set term (operands first bottoms out by sorting
/// on this). Iterative; bounded by the term's own finite size.
fn term_depth(t: TermId, manager: &TermManager) -> usize {
    let mut max_depth = 0usize;
    let mut depths: FxHashMap<TermId, usize> = FxHashMap::default();
    let mut stack = vec![(t, 0usize)];
    while let Some((cur, d)) = stack.pop() {
        max_depth = max_depth.max(d);
        if depths.get(&cur).is_some_and(|seen| *seen >= d) {
            continue;
        }
        depths.insert(cur, d);
        if let Some(kind) = manager.get(cur).map(|dd| dd.kind.clone()) {
            let children: Vec<TermId> = match kind {
                TermKind::SetUnion(a, b) | TermKind::SetInter(a, b) | TermKind::SetMinus(a, b) => {
                    vec![a, b]
                }
                TermKind::SetComplement(a) | TermKind::SetSingleton(a) => vec![a],
                TermKind::Ite(c, a, b) => vec![c, a, b],
                _ => Vec::new(),
            };
            for child in children {
                stack.push((child, d + 1));
            }
        }
    }
    max_depth
}

/// Nesting depth of a sort through `Set` constructors (`Set (Set Int)` is
/// deeper than `Set Int`). Iterative.
fn sort_nesting_depth(sort: SortId, manager: &TermManager) -> u32 {
    let mut depth = 0u32;
    let mut current = sort;
    while let Some(kind) = manager.sorts.get(current).map(|s| s.kind.clone()) {
        match kind {
            SortKind::Set(inner) => {
                depth += 1;
                current = inner;
            }
            _ => break,
        }
    }
    depth
}

/// All current scalar component values reachable through tuple spellings and
/// their cached model values. DAG sharing and model aliases are visited once.
fn tuple_component_values(
    elements: &[TermId],
    model: &dyn ModelSink,
    manager: &TermManager,
) -> FxHashSet<TermId> {
    let mut used = FxHashSet::default();
    let mut seen = FxHashSet::default();
    let mut pending = elements.to_vec();
    while let Some(term) = pending.pop() {
        if !seen.insert(term) {
            continue;
        }
        if let Some(value) = model.get(term) {
            pending.push(value);
        }
        match manager.get(term).map(|node| &node.kind) {
            Some(TermKind::DtConstructor { args, .. }) => pending.extend(args.iter().copied()),
            Some(_) if is_value_term(term, manager) => {
                used.insert(term);
            }
            _ => {}
        }
    }
    used
}

#[cfg(test)]
mod component_value_tests;
