//! Incremental proof construction.
//!
//! This module provides infrastructure for building proofs incrementally during
//! solving, with support for backtracking, scoping, and efficient recording.

use crate::proof::{Proof, ProofNodeId};
use rustc_hash::FxHashMap;
use std::collections::VecDeque;

/// A scoped proof builder for incremental construction
///
/// Supports:
/// - Push/pop scoping (for backtracking)
/// - Efficient deduplication
/// - Premise tracking
#[derive(Debug)]
pub struct IncrementalProofBuilder {
    /// The main proof being constructed
    proof: Proof,
    /// Stack of scope markers (number of nodes when scope was pushed)
    scopes: Vec<ScopeFrame>,
    /// Mapping from solver-specific clause IDs to proof nodes
    clause_map: FxHashMap<u32, ProofNodeId>,
    /// Whether proof recording is enabled
    enabled: bool,
}

/// A scope frame in the incremental builder
#[derive(Debug, Clone)]
struct ScopeFrame {
    /// Clause mappings added in this scope
    clause_mappings: Vec<(u32, ProofNodeId)>,
}

impl IncrementalProofBuilder {
    /// Create a new incremental proof builder
    #[must_use]
    pub fn new() -> Self {
        Self {
            proof: Proof::new(),
            scopes: Vec::new(),
            clause_map: FxHashMap::default(),
            enabled: true,
        }
    }

    /// Enable proof recording
    pub fn enable(&mut self) {
        self.enabled = true;
    }

    /// Disable proof recording
    pub fn disable(&mut self) {
        self.enabled = false;
    }

    /// Check if proof recording is enabled
    #[must_use]
    pub const fn is_enabled(&self) -> bool {
        self.enabled
    }

    /// Push a new scope (for backtracking)
    pub fn push_scope(&mut self) {
        self.scopes.push(ScopeFrame {
            clause_mappings: Vec::new(),
        });
    }

    /// Pop a scope (backtrack)
    pub fn pop_scope(&mut self) {
        if let Some(frame) = self.scopes.pop() {
            // Remove clause mappings added in this scope
            for (clause_id, _) in &frame.clause_mappings {
                self.clause_map.remove(clause_id);
            }

            // Note: We don't remove proof nodes as they might be referenced
            // by nodes in outer scopes. Compression will clean them up later.
        }
    }

    /// Get the current scope level
    #[must_use]
    pub fn scope_level(&self) -> usize {
        self.scopes.len()
    }

    /// Record an axiom (input clause)
    pub fn record_axiom(&mut self, clause_id: u32, conclusion: impl Into<String>) -> ProofNodeId {
        if !self.enabled {
            return ProofNodeId(0); // Dummy ID
        }

        let node_id = self.proof.add_axiom(conclusion);
        self.clause_map.insert(clause_id, node_id);

        // Track in current scope if any
        if let Some(scope) = self.scopes.last_mut() {
            scope.clause_mappings.push((clause_id, node_id));
        }

        node_id
    }

    /// Record an inference step
    pub fn record_inference(
        &mut self,
        clause_id: u32,
        rule: impl Into<String>,
        premise_ids: &[u32],
        conclusion: impl Into<String>,
    ) -> ProofNodeId {
        if !self.enabled {
            return ProofNodeId(0); // Dummy ID
        }

        // Map solver clause IDs to proof node IDs
        let premises: Vec<ProofNodeId> = premise_ids
            .iter()
            .filter_map(|id| self.clause_map.get(id).copied())
            .collect();

        let node_id = self.proof.add_inference(rule, premises, conclusion);
        self.clause_map.insert(clause_id, node_id);

        // Track in current scope if any
        if let Some(scope) = self.scopes.last_mut() {
            scope.clause_mappings.push((clause_id, node_id));
        }

        node_id
    }

    /// Record an inference step with arguments
    pub fn record_inference_with_args(
        &mut self,
        clause_id: u32,
        rule: impl Into<String>,
        premise_ids: &[u32],
        args: Vec<String>,
        conclusion: impl Into<String>,
    ) -> ProofNodeId {
        if !self.enabled {
            return ProofNodeId(0); // Dummy ID
        }

        let premises: Vec<ProofNodeId> = premise_ids
            .iter()
            .filter_map(|id| self.clause_map.get(id).copied())
            .collect();

        let node_id = self
            .proof
            .add_inference_with_args(rule, premises, args, conclusion);
        self.clause_map.insert(clause_id, node_id);

        if let Some(scope) = self.scopes.last_mut() {
            scope.clause_mappings.push((clause_id, node_id));
        }

        node_id
    }

    /// Get the proof node for a solver clause ID
    #[must_use]
    pub fn get_clause_proof(&self, clause_id: u32) -> Option<ProofNodeId> {
        self.clause_map.get(&clause_id).copied()
    }

    /// Get the proof (immutable)
    #[must_use]
    pub const fn proof(&self) -> &Proof {
        &self.proof
    }

    /// Take the proof, leaving an empty one
    pub fn take_proof(&mut self) -> Proof {
        self.clause_map.clear();
        self.scopes.clear();
        std::mem::take(&mut self.proof)
    }

    /// Reset the builder
    pub fn reset(&mut self) {
        self.proof.clear();
        self.scopes.clear();
        self.clause_map.clear();
    }

    /// Get statistics about the incremental construction
    #[must_use]
    pub fn stats(&self) -> IncrementalStats {
        IncrementalStats {
            total_nodes: self.proof.len(),
            scope_level: self.scopes.len(),
            clause_mappings: self.clause_map.len(),
            enabled: self.enabled,
        }
    }
}

impl Default for IncrementalProofBuilder {
    fn default() -> Self {
        Self::new()
    }
}

/// Statistics about incremental proof construction
#[derive(Debug, Clone, Copy)]
pub struct IncrementalStats {
    /// Total number of proof nodes
    pub total_nodes: usize,
    /// Current scope level
    pub scope_level: usize,
    /// Number of clause mappings
    pub clause_mappings: usize,
    /// Whether recording is enabled
    pub enabled: bool,
}

/// A proof recorder that can be used during SAT/SMT solving
///
/// This provides a simple interface for recording proof steps during search
#[derive(Debug)]
pub struct ProofRecorder {
    /// The incremental builder
    builder: IncrementalProofBuilder,
    /// Next clause ID
    next_clause_id: u32,
    /// Queue of recorded steps (for batching)
    queue: VecDeque<RecordedStep>,
    /// Whether to batch steps
    batch_mode: bool,
}

/// A recorded proof step
#[derive(Debug, Clone)]
enum RecordedStep {
    Axiom {
        clause_id: u32,
        conclusion: String,
    },
    Inference {
        clause_id: u32,
        rule: String,
        premises: Vec<u32>,
        conclusion: String,
        args: Vec<String>,
    },
}

#[cfg(feature = "profiling")]
use nixie_core::profiling::{ProfilingCategory, ScopedTimer};

impl ProofRecorder {
    /// Create a new proof recorder
    #[must_use]
    pub fn new() -> Self {
        Self {
            builder: IncrementalProofBuilder::new(),
            next_clause_id: 0,
            queue: VecDeque::new(),
            batch_mode: false,
        }
    }

    /// Enable batch mode (queue steps instead of adding immediately)
    pub fn enable_batch_mode(&mut self) {
        self.batch_mode = true;
    }

    /// Disable batch mode
    pub fn disable_batch_mode(&mut self) {
        self.batch_mode = false;
    }

    /// Allocate a new clause ID
    pub fn alloc_clause_id(&mut self) -> u32 {
        let id = self.next_clause_id;
        self.next_clause_id += 1;
        id
    }

    /// Record an input clause
    pub fn record_input(&mut self, conclusion: impl Into<String>) -> u32 {
        let clause_id = self.alloc_clause_id();
        self.record_step(RecordedStep::Axiom {
            clause_id,
            conclusion: conclusion.into(),
        });

        clause_id
    }

    /// Record a derived clause
    pub fn record_derived(
        &mut self,
        rule: impl Into<String>,
        premises: &[u32],
        conclusion: impl Into<String>,
    ) -> u32 {
        let clause_id = self.alloc_clause_id();
        self.record_step(RecordedStep::Inference {
            clause_id,
            rule: rule.into(),
            premises: premises.to_vec(),
            conclusion: conclusion.into(),
            args: Vec::new(),
        });

        clause_id
    }

    fn record_step(&mut self, step: RecordedStep) {
        #[cfg(feature = "profiling")]
        let _timer = ScopedTimer::new(ProfilingCategory::ProofGeneration);
        if self.batch_mode {
            self.queue.push_back(step);
            return;
        }

        match step {
            RecordedStep::Axiom {
                clause_id,
                conclusion,
            } => {
                self.builder.record_axiom(clause_id, conclusion);
            }
            RecordedStep::Inference {
                clause_id,
                rule,
                premises,
                conclusion,
                args,
            } => {
                self.builder
                    .record_inference_with_args(clause_id, rule, &premises, args, conclusion);
            }
        }
    }

    /// Flush the batched steps
    pub fn flush(&mut self) {
        while let Some(step) = self.queue.pop_front() {
            match step {
                RecordedStep::Axiom {
                    clause_id,
                    conclusion,
                } => {
                    self.builder.record_axiom(clause_id, conclusion);
                }
                RecordedStep::Inference {
                    clause_id,
                    rule,
                    premises,
                    conclusion,
                    args,
                } => {
                    self.builder
                        .record_inference_with_args(clause_id, rule, &premises, args, conclusion);
                }
            }
        }
    }

    /// Get the builder
    #[must_use]
    pub const fn builder(&self) -> &IncrementalProofBuilder {
        &self.builder
    }

    /// Get the mutable builder
    pub fn builder_mut(&mut self) -> &mut IncrementalProofBuilder {
        &mut self.builder
    }

    /// Take the proof
    pub fn take_proof(&mut self) -> Proof {
        self.flush();
        self.builder.take_proof()
    }
}

impl Default for ProofRecorder {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
