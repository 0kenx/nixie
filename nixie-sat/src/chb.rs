//! CHB (Conflict History-Based) branching heuristic
//!
//! CHB is a modern branching heuristic that maintains a score for each variable
//! based on how recently it participated in conflicts.

use crate::literal::Var;
use crate::prelude::*;
use core::cmp::Ordering;

/// Variable with its CHB score
#[derive(Debug, Clone)]
struct VarScore {
    var: Var,
    score: f64,
}

impl PartialEq for VarScore {
    fn eq(&self, other: &Self) -> bool {
        self.score == other.score && self.var == other.var
    }
}

impl Eq for VarScore {}

impl PartialOrd for VarScore {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for VarScore {
    fn cmp(&self, other: &Self) -> Ordering {
        // Higher scores first (max heap)
        self.score
            .partial_cmp(&other.score)
            .unwrap_or(Ordering::Equal)
            .then_with(|| other.var.index().cmp(&self.var.index()))
    }
}

/// CHB branching heuristic
#[derive(Debug, Clone)]
#[allow(
    clippy::upper_case_acronyms,
    reason = "the acronym is the term's name in the literature it comes from; spelling it out would hide it"
)]
pub struct CHB {
    /// Variable scores based on conflict history
    scores: Vec<f64>,
    /// Step size for score updates (alpha)
    step_size: f64,
    /// Step size decay factor
    step_decay: f64,
    /// Minimum step size
    min_step_size: f64,
    /// Priority queue of variables
    heap: BinaryHeap<VarScore>,
    /// Track which variables are in the heap
    in_heap: Vec<bool>,
    /// Position map for faster updates
    positions: FxHashMap<Var, usize>,
}

impl CHB {
    /// Create a new CHB heuristic
    pub fn new(num_vars: usize) -> Self {
        Self {
            scores: vec![0.0; num_vars],
            step_size: 0.4,
            step_decay: 0.000001,
            min_step_size: 0.06,
            heap: BinaryHeap::new(),
            in_heap: vec![false; num_vars],
            positions: FxHashMap::default(),
        }
    }

    /// Insert a variable into the heap
    pub fn insert(&mut self, var: Var) {
        let idx = var.index();
        if idx >= self.scores.len() {
            self.scores.resize(idx + 1, 0.0);
            self.in_heap.resize(idx + 1, false);
        }

        if !self.in_heap[idx] {
            self.heap.push(VarScore {
                var,
                score: self.scores[idx],
            });
            self.in_heap[idx] = true;
        }
    }

    /// Bump a batch of variables at once.
    ///
    /// More efficient than calling `bump()` individually because we only
    /// rebuild the heap once after all score updates.
    pub fn bump_batch(&mut self, vars: &[Var]) {
        for &var in vars {
            let idx = var.index();
            if idx < self.scores.len() {
                self.scores[idx] += self.step_size;
            }
        }
        // Rebuild heap once after all bumps (lazy but correct)
        self.rebuild_heap();
    }

    /// Decay step size after each conflict
    pub fn decay(&mut self) {
        self.step_size -= self.step_decay;
        if self.step_size < self.min_step_size {
            self.step_size = self.min_step_size;
        }
    }

    /// Get the variable with the highest score
    pub fn pop_max(&mut self) -> Option<Var> {
        while let Some(vs) = self.heap.pop() {
            let idx = vs.var.index();
            if idx < self.in_heap.len() && self.in_heap[idx] {
                self.in_heap[idx] = false;
                return Some(vs.var);
            }
        }
        None
    }

    /// Check if a variable is in the heap
    pub fn contains(&self, var: Var) -> bool {
        let idx = var.index();
        idx < self.in_heap.len() && self.in_heap[idx]
    }

    /// Clear the heuristic
    pub fn clear(&mut self) {
        self.scores.clear();
        self.heap.clear();
        self.in_heap.clear();
        self.positions.clear();
        self.step_size = 0.4;
    }

    /// Rebuild the heap with current scores
    pub fn rebuild_heap(&mut self) {
        self.heap.clear();
        for (idx, &score) in self.scores.iter().enumerate() {
            if self.in_heap[idx] {
                self.heap.push(VarScore {
                    var: Var::new(idx as u32),
                    score,
                });
            }
        }
    }
}

#[cfg(test)]
mod tests {}
