//! Frame management for PDR (Property Directed Reachability).
//!
//! Frames F_0, F_1, ..., F_N represent over-approximations of reachable states.
//!
//! Key invariants:
//! - F_0 = Init (initial states)
//! - F_i ⊇ F_{i+1} (monotonicity: each frame is an over-approximation of the next)
//! - F_i ∧ T ⊆ F_{i+1} (consecution: transitions from F_i stay in F_{i+1})
//!
//! Reference: Z3's `muz/spacer/spacer_context.h` frames class.

use crate::chc::{ChcSystem, PredId};
use crate::smt::{SmtError, SmtSolver, build_frame_formula};
use nixie_core::{TermId, TermManager};
use rustc_hash::FxHashSet;
use smallvec::SmallVec;
use std::cmp::Ordering;
#[cfg(test)]
use std::collections::BinaryHeap;

/// Represents infinity level for inductive lemmas
pub(crate) const INFTY_LEVEL: u32 = u32::MAX;

/// Check if a level is infinity
#[inline]
pub(crate) fn is_infty_level(level: u32) -> bool {
    level == INFTY_LEVEL
}

/// A lemma in the frame sequence
#[derive(Debug, Clone)]
pub struct Lemma {
    /// Unique identifier for this lemma
    pub id: LemmaId,
    /// The lemma formula (negation of blocked states)
    pub formula: TermId,
    /// Current level of the lemma
    level: u32,
    /// Initial level when the lemma was created
    #[cfg(test)]
    init_level: u32,
    /// Number of times this lemma has been bumped (priority boost)
    bumped: u16,
    /// Whether this lemma came from an external source
    external: bool,
    /// Whether this lemma is blocked by a counter-example to pushing
    blocked: bool,
}

impl Lemma {
    /// Create a new lemma at a given level
    pub fn new(id: LemmaId, formula: TermId, level: u32) -> Self {
        Self {
            id,
            formula,
            level,
            #[cfg(test)]
            init_level: level,
            bumped: 0,
            external: false,
            blocked: false,
        }
    }

    /// Check if this lemma is inductive (at infinity level)
    #[inline]
    #[must_use]
    pub(crate) fn is_inductive(&self) -> bool {
        is_infty_level(self.level)
    }

    /// Get the current level
    #[inline]
    #[must_use]
    pub fn level(&self) -> u32 {
        self.level
    }

    /// Get the initial level
    #[inline]
    #[must_use]
    #[cfg(test)]
    pub(crate) fn init_level(&self) -> u32 {
        self.init_level
    }

    /// Set the level (for propagation)
    #[inline]
    pub fn set_level(&mut self, level: u32) {
        self.level = level;
    }

    /// Bump the lemma priority
    #[inline]
    pub fn bump(&mut self) {
        self.bumped = self.bumped.saturating_add(1);
    }

    /// Get the bump count
    #[inline]
    #[must_use]
    pub fn bumped(&self) -> u16 {
        self.bumped
    }

    /// Check if this is an external lemma
    #[inline]
    #[must_use]
    pub fn is_external(&self) -> bool {
        self.external
    }

    /// Check if blocked by CTP
    #[inline]
    #[must_use]
    pub fn is_blocked(&self) -> bool {
        self.blocked
    }
}

/// Unique identifier for a lemma
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LemmaId(pub u32);

impl LemmaId {
    /// Create a new lemma ID
    #[must_use]
    pub const fn new(id: u32) -> Self {
        Self(id)
    }

    /// Get the raw ID value
    #[must_use]
    pub const fn raw(self) -> u32 {
        self.0
    }
}

/// Comparison for lemmas by level (for sorting)
impl PartialEq for Lemma {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}

impl Eq for Lemma {}

impl PartialOrd for Lemma {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Lemma {
    fn cmp(&self, other: &Self) -> Ordering {
        self.level
            .cmp(&other.level)
            .then_with(|| self.id.cmp(&other.id))
    }
}

/// Frame sequence for a single predicate transformer
#[derive(Debug)]
pub struct PredicateFrames {
    /// The predicate this frame sequence is for
    pub pred: PredId,
    /// All lemmas (both active and pinned)
    lemmas: Vec<Lemma>,
    /// Active lemma IDs (not subsumed)
    active: FxHashSet<LemmaId>,
    /// Background invariants
    bg_invariants: SmallVec<[LemmaId; 4]>,
    /// Number of frames
    num_frames: u32,
    /// Next lemma ID
    next_lemma_id: u32,
    /// Whether lemmas are sorted
    sorted: bool,
}

impl PredicateFrames {
    /// Create a new frame sequence for a predicate
    pub fn new(pred: PredId) -> Self {
        Self {
            pred,
            lemmas: Vec::new(),
            active: FxHashSet::default(),
            bg_invariants: SmallVec::new(),
            num_frames: 1, // Start with F_0
            next_lemma_id: 0,
            sorted: true,
        }
    }

    /// Get the number of frames
    #[inline]
    #[must_use]
    pub fn num_frames(&self) -> u32 {
        self.num_frames
    }

    /// Add a new frame
    pub(crate) fn add_frame(&mut self) {
        self.num_frames += 1;
    }

    /// Add a lemma at a given level
    pub fn add_lemma(&mut self, formula: TermId, level: u32) -> LemmaId {
        let id = LemmaId(self.next_lemma_id);
        self.next_lemma_id += 1;

        let lemma = Lemma::new(id, formula, level);
        self.lemmas.push(lemma);
        self.active.insert(id);
        self.sorted = false;

        id
    }

    /// Get a lemma by ID
    #[must_use]
    pub fn get_lemma(&self, id: LemmaId) -> Option<&Lemma> {
        self.lemmas.get(id.0 as usize)
    }

    /// Get a mutable lemma by ID
    pub(crate) fn get_lemma_mut(&mut self, id: LemmaId) -> Option<&mut Lemma> {
        self.lemmas.get_mut(id.0 as usize)
    }

    /// Get all active lemmas
    #[inline]
    pub(crate) fn active_lemmas(&self) -> impl Iterator<Item = &Lemma> {
        self.active.iter().filter_map(|&id| self.get_lemma(id))
    }

    /// Get lemmas at a specific level
    pub(crate) fn lemmas_at_level(&self, level: u32) -> impl Iterator<Item = &Lemma> {
        self.active_lemmas().filter(move |l| l.level() == level)
    }

    /// Get lemmas at or above a level (for frame queries)
    pub(crate) fn lemmas_geq_level(&self, level: u32) -> impl Iterator<Item = &Lemma> {
        self.active_lemmas().filter(move |l| l.level() >= level)
    }

    /// Get all inductive lemmas
    #[inline]
    pub(crate) fn inductive_lemmas(&self) -> impl Iterator<Item = &Lemma> {
        self.active_lemmas().filter(|l| l.is_inductive())
    }

    /// Propagate a lemma to a higher level
    pub fn propagate(&mut self, id: LemmaId, new_level: u32) -> bool {
        if let Some(lemma) = self.get_lemma_mut(id)
            && new_level > lemma.level()
        {
            lemma.set_level(new_level);
            self.sorted = false;
            return true;
        }
        false
    }

    /// Propagate lemmas to infinity (inductive)
    pub(crate) fn propagate_to_infinity(&mut self, from_level: u32) {
        for lemma in &mut self.lemmas {
            if self.active.contains(&lemma.id) && lemma.level() >= from_level {
                lemma.set_level(INFTY_LEVEL);
            }
        }
        self.sorted = false;
    }

    /// Deactivate a lemma (mark as subsumed)
    pub fn deactivate(&mut self, id: LemmaId) {
        self.active.remove(&id);
    }

    /// Check if a lemma is active
    #[must_use]
    pub fn is_active(&self, id: LemmaId) -> bool {
        self.active.contains(&id)
    }

    /// Get number of active lemmas
    #[must_use]
    pub(crate) fn num_active_lemmas(&self) -> usize {
        self.active.len()
    }

    /// Get number of inductive lemmas
    #[must_use]
    pub(crate) fn num_inductive(&self) -> usize {
        self.inductive_lemmas().count()
    }

    /// Clear all lemmas (reset)
    pub fn clear(&mut self) {
        self.lemmas.clear();
        self.active.clear();
        self.bg_invariants.clear();
        self.num_frames = 1;
        self.next_lemma_id = 0;
        self.sorted = true;
    }

    /// Compress frames by removing lemmas at lower levels that have been pushed
    /// This is a memory optimization to reduce the number of stored lemmas
    /// Returns the number of lemmas removed
    pub fn compress(&mut self, keep_above_level: u32) -> usize {
        let mut removed = 0;

        // Collect lemmas to remove (those below keep_above_level and not inductive)
        let to_remove: Vec<_> = self
            .active
            .iter()
            .filter_map(|&id| {
                self.get_lemma(id).and_then(|l| {
                    if l.level() < keep_above_level && !l.is_inductive() {
                        Some(id)
                    } else {
                        None
                    }
                })
            })
            .collect();

        // Deactivate these lemmas
        for id in to_remove {
            self.deactivate(id);
            removed += 1;
        }

        removed
    }

    /// Get memory usage statistics
    #[must_use]
    pub fn memory_stats(&self) -> (usize, usize, usize) {
        (
            self.lemmas.len(),        // Total lemmas
            self.active.len(),        // Active lemmas
            self.bg_invariants.len(), // Background invariants
        )
    }
}

/// Global frame manager for all predicates
#[derive(Debug)]
pub struct FrameManager {
    /// Per-predicate frame sequences
    frames: rustc_hash::FxHashMap<PredId, PredicateFrames>,
    /// Current global frame level
    current_level: u32,
}

impl Default for FrameManager {
    fn default() -> Self {
        Self::new()
    }
}

impl FrameManager {
    /// Create a new frame manager
    pub fn new() -> Self {
        Self {
            frames: rustc_hash::FxHashMap::default(),
            current_level: 0,
        }
    }

    /// Get or create frames for a predicate
    pub fn get_or_create(&mut self, pred: PredId) -> &mut PredicateFrames {
        self.frames
            .entry(pred)
            .or_insert_with(|| PredicateFrames::new(pred))
    }

    /// Get frames for a predicate
    #[must_use]
    pub fn get(&self, pred: PredId) -> Option<&PredicateFrames> {
        self.frames.get(&pred)
    }

    /// Get mutable frames for a predicate
    pub fn get_mut(&mut self, pred: PredId) -> Option<&mut PredicateFrames> {
        self.frames.get_mut(&pred)
    }

    /// Get the current global level
    #[inline]
    #[must_use]
    pub fn current_level(&self) -> u32 {
        self.current_level
    }

    /// Advance to the next level
    pub fn next_level(&mut self) {
        self.current_level += 1;
        for frames in self.frames.values_mut() {
            frames.add_frame();
        }
    }

    /// Add a lemma for a predicate at a level
    pub fn add_lemma(&mut self, pred: PredId, formula: TermId, level: u32) -> LemmaId {
        self.get_or_create(pred).add_lemma(formula, level)
    }

    /// Try to propagate all frames, checking genuine inductiveness (via
    /// `SmtSolver::is_lemma_inductive`) for each lemma before promoting
    /// it to a higher level.
    ///
    /// This previously called `PredicateFrames::propagate_level` (which
    /// bumped every lemma's recorded level unconditionally, with no
    /// inductiveness check at all; nothing calls it any more and the sweep
    /// of issue #129 deleted it) directly, so `all_propagated` was
    /// always `true` and this method always declared a fixpoint on its
    /// very first level -- silently fabricating a safety proof for any
    /// external caller of this public API. It now mirrors exactly what
    /// the crate's real PDR solve loop (`Spacer::propagate` in
    /// `pdr.rs`) already does correctly: each lemma is checked with a
    /// genuine consecution query before being pushed.
    ///
    /// Returns `Ok(true)` if a fixpoint is detected (every lemma at the
    /// current level is genuinely inductive), `Ok(false)` otherwise.
    pub fn propagate(
        &mut self,
        terms: &mut TermManager,
        system: &ChcSystem,
    ) -> Result<bool, SmtError> {
        for level in 1..=self.current_level {
            let mut all_pushed = true;

            let pred_ids: Vec<PredId> = self.frames.keys().copied().collect();
            for pred_id in pred_ids {
                let lemmas_to_push: Vec<LemmaId> = match self.frames.get(&pred_id) {
                    Some(pred_frames) => pred_frames.lemmas_at_level(level).map(|l| l.id).collect(),
                    None => Vec::new(),
                };

                for lemma_id in lemmas_to_push {
                    let Some(lemma_formula) = self
                        .frames
                        .get(&pred_id)
                        .and_then(|pf| pf.get_lemma(lemma_id))
                        .map(|l| l.formula)
                    else {
                        continue;
                    };

                    let frame_formula = build_frame_formula(terms, self, pred_id, level);
                    let mut smt = SmtSolver::new(terms, system);
                    let can_push =
                        smt.is_lemma_inductive(pred_id, lemma_formula, level, frame_formula)?;

                    if can_push {
                        if let Some(pred_frames) = self.frames.get_mut(&pred_id) {
                            pred_frames.propagate(lemma_id, level + 1);
                        }
                    } else {
                        all_pushed = false;
                    }
                }
            }

            // If all lemmas at this level were genuinely pushed, we have
            // a fixpoint.
            if all_pushed && level == self.current_level {
                // Promote all lemmas at this level to infinity
                for frames in self.frames.values_mut() {
                    frames.propagate_to_infinity(level);
                }
                return Ok(true);
            }
        }

        Ok(false)
    }

    /// Compress all frames by removing old lemmas
    /// Returns the total number of lemmas removed
    pub fn compress(&mut self, keep_above_level: u32) -> usize {
        let mut total_removed = 0;
        for frames in self.frames.values_mut() {
            total_removed += frames.compress(keep_above_level);
        }
        total_removed
    }

    /// Reset all frames
    pub fn reset(&mut self) {
        for frames in self.frames.values_mut() {
            frames.clear();
        }
        self.current_level = 0;
    }

    /// Get statistics
    pub fn stats(&self) -> FrameStats {
        let mut total_lemmas = 0;
        let mut total_inductive = 0;
        let mut max_level = 0;

        for frames in self.frames.values() {
            total_lemmas += frames.num_active_lemmas();
            total_inductive += frames.num_inductive();
            max_level = max_level.max(frames.num_frames());
        }

        FrameStats {
            total_lemmas,
            total_inductive,
            num_predicates: self.frames.len(),
            max_level,
            current_level: self.current_level,
        }
    }
}

/// Statistics about the frame sequence
#[derive(Debug, Clone)]
pub struct FrameStats {
    /// Total number of active lemmas
    pub total_lemmas: usize,
    /// Number of inductive lemmas
    pub total_inductive: usize,
    /// Number of predicates with frames
    pub num_predicates: usize,
    /// Maximum frame level
    pub max_level: u32,
    /// Current level
    pub current_level: u32,
}

/// Priority queue for lemmas (by level, lower first)
#[derive(Debug)]
#[cfg(test)]
pub(crate) struct LemmaQueue {
    heap: BinaryHeap<std::cmp::Reverse<(u32, LemmaId, PredId)>>,
}

#[cfg(test)]
impl Default for LemmaQueue {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
impl LemmaQueue {
    /// Create a new lemma queue
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            heap: BinaryHeap::new(),
        }
    }

    /// Push a lemma to the queue
    #[cfg(test)]
    pub fn push(&mut self, level: u32, lemma: LemmaId, pred: PredId) {
        self.heap.push(std::cmp::Reverse((level, lemma, pred)));
    }

    /// Pop the lemma with lowest level
    #[cfg(test)]
    pub fn pop(&mut self) -> Option<(u32, LemmaId, PredId)> {
        self.heap.pop().map(|r| r.0)
    }

    /// Check if empty
    #[must_use]
    #[cfg(test)]
    pub fn is_empty(&self) -> bool {
        self.heap.is_empty()
    }
}

#[cfg(test)]
mod tests;
