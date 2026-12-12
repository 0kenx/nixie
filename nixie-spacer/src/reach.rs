//! Reachability analysis utilities.
//!
//! Provides reach facts, model-based generalization, and counterexample handling.
//!
//! Reference: Z3's `muz/spacer/spacer_context.h` reach_fact class.

use crate::chc::{PredId, RuleId};
use nixie_core::TermId;
#[cfg(test)]
use rustc_hash::FxHashSet;
use smallvec::SmallVec;
use std::sync::atomic::{AtomicU32, Ordering};

/// Unique identifier for a reach fact
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct ReachFactId(pub u32);

/// A reach fact: a concrete reachable state
#[derive(Debug, Clone)]
pub(crate) struct ReachFact {
    /// The reachable state formula
    pub fact: TermId,
    /// The rule that produced this fact
    #[cfg(test)]
    rule: RuleId,
    /// Justification: reach facts used to derive this one
    #[cfg(test)]
    justification: SmallVec<[ReachFactId; 2]>,
    /// Whether this is from the initial state
    is_init: bool,
}

impl ReachFact {
    /// Create a new reach fact
    pub fn new(
        _id: ReachFactId,
        _pred: PredId,
        fact: TermId,
        _rule: RuleId,
        is_init: bool,
    ) -> Self {
        // The engine keeps the fact and whether it is initial; the rule that
        // produced it and the facts that justify it are the tests' to read.
        Self {
            fact,
            #[cfg(test)]
            rule: _rule,
            #[cfg(test)]
            justification: SmallVec::new(),
            is_init,
        }
    }

    /// Check if this is from the initial state
    #[inline]
    #[must_use]
    pub fn is_init(&self) -> bool {
        self.is_init
    }

    /// Get the rule that produced this fact
    #[inline]
    #[must_use]
    #[cfg(test)]
    pub fn rule(&self) -> RuleId {
        self.rule
    }

    /// Add a justification (predecessor reach fact)
    #[cfg(test)]
    pub(crate) fn add_justification(&mut self, fact: ReachFactId) {
        self.justification.push(fact);
    }

    /// Get the justifications
    #[cfg(test)]
    pub fn justifications(&self) -> &[ReachFactId] {
        &self.justification
    }
}

/// Manager for reach facts per predicate
#[derive(Debug)]
pub(crate) struct ReachFactStore {
    /// All reach facts
    facts: Vec<ReachFact>,
    /// Facts by predicate
    by_pred: rustc_hash::FxHashMap<PredId, SmallVec<[ReachFactId; 8]>>,
    /// Init facts (facts from initial state)
    init_facts: SmallVec<[ReachFactId; 4]>,
    /// Next fact ID
    next_id: AtomicU32,
}

impl Default for ReachFactStore {
    fn default() -> Self {
        Self::new()
    }
}

impl ReachFactStore {
    /// Create a new reach fact store
    pub fn new() -> Self {
        Self {
            facts: Vec::new(),
            by_pred: rustc_hash::FxHashMap::default(),
            init_facts: SmallVec::new(),
            next_id: AtomicU32::new(0),
        }
    }

    /// Add a new reach fact
    pub fn add(&mut self, pred: PredId, fact: TermId, rule: RuleId, is_init: bool) -> ReachFactId {
        let id = ReachFactId(self.next_id.fetch_add(1, Ordering::Relaxed));
        let reach_fact = ReachFact::new(id, pred, fact, rule, is_init);

        self.facts.push(reach_fact);
        self.by_pred.entry(pred).or_default().push(id);

        if is_init {
            self.init_facts.push(id);
        }

        id
    }

    /// Get a reach fact by ID
    #[must_use]
    pub fn get(&self, id: ReachFactId) -> Option<&ReachFact> {
        self.facts.get(id.0 as usize)
    }

    /// Get a mutable reach fact by ID
    #[cfg(test)]
    pub fn get_mut(&mut self, id: ReachFactId) -> Option<&mut ReachFact> {
        self.facts.get_mut(id.0 as usize)
    }

    /// Get all reach facts for a predicate
    pub(crate) fn for_pred(&self, pred: PredId) -> impl Iterator<Item = &ReachFact> {
        self.by_pred
            .get(&pred)
            .into_iter()
            .flat_map(|ids| ids.iter())
            .filter_map(|&id| self.get(id))
    }

    /// Clear all reach facts
    pub fn clear(&mut self) {
        self.facts.clear();
        self.by_pred.clear();
        self.init_facts.clear();
        self.next_id = AtomicU32::new(0);
    }
}

/// A counterexample trace
#[derive(Debug, Clone)]
pub struct Counterexample {
    /// States in the trace (from init to error)
    states: Vec<CexState>,
    /// Whether this is a spurious counterexample
    spurious: bool,
}

/// A state in a counterexample trace
#[derive(Debug, Clone)]
pub struct CexState {
    /// The predicate
    pub pred: PredId,
    /// The concrete state
    pub state: TermId,
    /// The rule used to reach this state
    pub rule: Option<RuleId>,
    /// Variable assignments in this state
    pub assignments: SmallVec<[(TermId, TermId); 4]>,
}

impl Counterexample {
    /// Create a new counterexample
    pub fn new() -> Self {
        Self {
            states: Vec::new(),
            spurious: false,
        }
    }

    /// Add a state to the trace
    pub fn push(&mut self, state: CexState) {
        self.states.push(state);
    }

    /// Get the states
    pub fn states(&self) -> &[CexState] {
        &self.states
    }

    /// Get the length of the trace
    #[must_use]
    pub fn len(&self) -> usize {
        self.states.len()
    }

    /// Check if empty
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.states.is_empty()
    }

    /// Mark as spurious
    #[cfg(test)]
    pub(crate) fn mark_spurious(&mut self) {
        self.spurious = true;
    }

    /// Check if spurious
    #[must_use]
    pub fn is_spurious(&self) -> bool {
        self.spurious
    }

    /// Reverse the trace (for backward construction)
    pub fn reverse(&mut self) {
        self.states.reverse();
    }
}

impl Default for Counterexample {
    fn default() -> Self {
        Self::new()
    }
}

/// Model-based projection result
#[derive(Debug, Clone)]
pub struct Projection {
    /// The projected formula
    pub formula: TermId,
    /// Variables that were projected out
    pub projected_vars: SmallVec<[TermId; 4]>,
    /// Auxiliary variables introduced
    pub aux_vars: SmallVec<[TermId; 4]>,
}

impl Projection {
    /// Create a new projection
    pub fn new(formula: TermId) -> Self {
        Self {
            formula,
            projected_vars: SmallVec::new(),
            aux_vars: SmallVec::new(),
        }
    }
}

/// Generalization result
#[derive(Debug, Clone)]
pub struct Generalization {
    /// The generalized formula (cube)
    pub cube: SmallVec<[TermId; 8]>,
    /// Whether inductive generalization was applied
    pub inductive: bool,
    /// Literals dropped during generalization
    pub dropped: SmallVec<[TermId; 4]>,
}

impl Generalization {
    /// Create a new generalization
    pub fn new(cube: impl IntoIterator<Item = TermId>) -> Self {
        Self {
            cube: cube.into_iter().collect(),
            inductive: false,
            dropped: SmallVec::new(),
        }
    }

    /// Mark as inductively generalized
    #[cfg(test)]
    pub(crate) fn mark_inductive(&mut self) {
        self.inductive = true;
    }

    /// Record a dropped literal
    #[cfg(test)]
    pub(crate) fn drop_literal(&mut self, lit: TermId) {
        self.dropped.push(lit);
    }
}

/// Under-approximation of reachable states
#[derive(Debug)]
#[cfg(test)]
pub(crate) struct UnderApproximation {
    /// Reachable states per predicate (disjunction)
    states: rustc_hash::FxHashMap<PredId, FxHashSet<TermId>>,
}

#[cfg(test)]
impl Default for UnderApproximation {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
impl UnderApproximation {
    /// Create a new under-approximation
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            states: rustc_hash::FxHashMap::default(),
        }
    }

    /// Add a reachable state
    #[cfg(test)]
    pub fn add(&mut self, pred: PredId, state: TermId) {
        self.states.entry(pred).or_default().insert(state);
    }

    /// Check if a state is in the under-approximation
    #[must_use]
    #[cfg(test)]
    pub fn contains(&self, pred: PredId, state: TermId) -> bool {
        self.states.get(&pred).is_some_and(|s| s.contains(&state))
    }
}

/// Over-approximation of reachable states (from frames)
#[derive(Debug)]
#[cfg(test)]
pub(crate) struct OverApproximation {
    /// Blocked states per predicate per level (conjunction of negated cubes)
    blocked: rustc_hash::FxHashMap<PredId, rustc_hash::FxHashMap<u32, Vec<TermId>>>,
}

#[cfg(test)]
impl Default for OverApproximation {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
impl OverApproximation {
    /// Create a new over-approximation
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            blocked: rustc_hash::FxHashMap::default(),
        }
    }

    /// Add a blocked state (lemma)
    #[cfg(test)]
    pub(crate) fn add_blocked(&mut self, pred: PredId, level: u32, lemma: TermId) {
        self.blocked
            .entry(pred)
            .or_default()
            .entry(level)
            .or_default()
            .push(lemma);
    }

    /// Get blocked states at a level (lemmas that hold at level or higher)
    #[cfg(test)]
    pub(crate) fn blocked_at(&self, pred: PredId, level: u32) -> impl Iterator<Item = TermId> + '_ {
        self.blocked.get(&pred).into_iter().flat_map(move |levels| {
            levels
                .iter()
                .filter(move |&(l, _)| *l >= level)
                .flat_map(|(_, lemmas)| lemmas.iter().copied())
        })
    }
}

#[cfg(test)]
mod tests;
