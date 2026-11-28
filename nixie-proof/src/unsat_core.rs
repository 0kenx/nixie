//! Unsat core extraction from proofs.
//!
//! An unsat core is a minimal subset of assertions that is sufficient to prove
//! unsatisfiability. This module provides algorithms to extract unsat cores from
//! proof trees, which is useful for:
//! - Debugging unsatisfiable formulas
//! - Identifying conflicting constraints
//! - Minimizing problem instances

use crate::proof::{Proof, ProofNodeId, ProofStep};
use rustc_hash::FxHashSet;
use std::collections::VecDeque;

/// An unsat core - a minimal set of axioms needed to prove unsatisfiability
#[derive(Debug, Clone)]
pub struct UnsatCore {
    /// The proof node IDs that form the core
    core_nodes: Vec<ProofNodeId>,
    /// The axioms (input assertions) in the core
    axioms: Vec<ProofNodeId>,
    /// Size of the original proof
    original_size: usize,
    /// Size of the core
    core_size: usize,
}

impl UnsatCore {
    /// Get the core node IDs
    #[must_use]
    pub fn nodes(&self) -> &[ProofNodeId] {
        &self.core_nodes
    }

    /// Get the axiom node IDs in the core
    #[must_use]
    pub fn axioms(&self) -> &[ProofNodeId] {
        &self.axioms
    }

    /// Get the reduction ratio (core_size / original_size)
    #[must_use]
    pub fn reduction_ratio(&self) -> f64 {
        if self.original_size > 0 {
            self.core_size as f64 / self.original_size as f64
        } else {
            1.0
        }
    }

    /// Check if the core is empty
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.core_nodes.is_empty()
    }

    /// Get the size of the core
    #[must_use]
    pub fn len(&self) -> usize {
        self.core_size
    }
}

/// Extract an unsat core from a proof
///
/// This performs a backward traversal from the contradiction (false/empty clause)
/// to find all axioms that contribute to the proof.
#[must_use]
pub fn extract_unsat_core(proof: &Proof, contradiction: ProofNodeId) -> UnsatCore {
    let mut core_nodes = FxHashSet::default();
    let mut axioms = Vec::new();
    let mut queue = VecDeque::new();

    // Start from the contradiction
    queue.push_back(contradiction);
    core_nodes.insert(contradiction);

    // Backward BFS through proof
    while let Some(node_id) = queue.pop_front() {
        if let Some(node) = proof.get_node(node_id) {
            match &node.step {
                ProofStep::Axiom { .. } => {
                    // This is an input axiom - part of the core
                    axioms.push(node_id);
                }
                ProofStep::Inference { premises, .. } => {
                    // Add all premises to the core
                    for &premise_id in premises {
                        if core_nodes.insert(premise_id) {
                            queue.push_back(premise_id);
                        }
                    }
                }
            }
        }
    }

    let core_vec: Vec<ProofNodeId> = core_nodes.into_iter().collect();

    UnsatCore {
        core_nodes: core_vec.clone(),
        axioms,
        original_size: proof.len(),
        core_size: core_vec.len(),
    }
}

/// Extract a minimal unsat core by trying to remove axioms
///
/// This is more expensive but produces a smaller core by checking if each axiom
/// is necessary.
pub fn extract_minimal_unsat_core(proof: &Proof, contradiction: ProofNodeId) -> UnsatCore {
    // First get the full core
    let full_core = extract_unsat_core(proof, contradiction);

    // Try to minimize by removing each axiom and checking if still valid
    let mut minimal_axioms = full_core.axioms.clone();

    // Simple greedy minimization
    let mut i = 0;
    while i < minimal_axioms.len() {
        let candidate = minimal_axioms[i];

        // Try removing this axiom
        minimal_axioms.remove(i);

        // Check if we can still prove contradiction with remaining axioms
        let still_valid = can_prove_with_axioms(proof, contradiction, &minimal_axioms);

        if still_valid {
            // Good, keep it removed
        } else {
            // Need this axiom, put it back
            minimal_axioms.insert(i, candidate);
            i += 1;
        }
    }

    // Recompute core with minimal axioms
    let mut core_nodes = FxHashSet::default();
    let mut queue = VecDeque::new();

    queue.push_back(contradiction);
    core_nodes.insert(contradiction);

    while let Some(node_id) = queue.pop_front() {
        if let Some(node) = proof.get_node(node_id) {
            match &node.step {
                ProofStep::Axiom { .. } => {
                    // Already in minimal_axioms
                }
                ProofStep::Inference { premises, .. } => {
                    for &premise_id in premises {
                        // Only include if it leads to minimal axioms
                        if is_reachable_from_axioms(proof, premise_id, &minimal_axioms)
                            && core_nodes.insert(premise_id)
                        {
                            queue.push_back(premise_id);
                        }
                    }
                }
            }
        }
    }

    let core_vec: Vec<ProofNodeId> = core_nodes.into_iter().collect();

    UnsatCore {
        core_nodes: core_vec.clone(),
        axioms: minimal_axioms,
        original_size: proof.len(),
        core_size: core_vec.len(),
    }
}

/// Check if we can prove the goal using only the given axioms
fn can_prove_with_axioms(proof: &Proof, goal: ProofNodeId, allowed_axioms: &[ProofNodeId]) -> bool {
    let mut visited = FxHashSet::default();
    let mut queue = VecDeque::new();

    queue.push_back(goal);
    visited.insert(goal);

    while let Some(node_id) = queue.pop_front() {
        if let Some(node) = proof.get_node(node_id) {
            match &node.step {
                ProofStep::Axiom { .. } => {
                    if !allowed_axioms.contains(&node_id) {
                        return false; // Uses an axiom not in our set
                    }
                }
                ProofStep::Inference { premises, .. } => {
                    for &premise_id in premises {
                        if visited.insert(premise_id) {
                            queue.push_back(premise_id);
                        }
                    }
                }
            }
        }
    }

    true
}

/// Check if a node is reachable from the given axioms
fn is_reachable_from_axioms(proof: &Proof, node_id: ProofNodeId, axioms: &[ProofNodeId]) -> bool {
    if axioms.contains(&node_id) {
        return true;
    }

    let mut visited = FxHashSet::default();
    let mut queue = VecDeque::new();

    queue.push_back(node_id);
    visited.insert(node_id);

    while let Some(current) = queue.pop_front() {
        if let Some(node) = proof.get_node(current) {
            match &node.step {
                ProofStep::Axiom { .. } => {
                    if axioms.contains(&current) {
                        return true;
                    }
                }
                ProofStep::Inference { premises, .. } => {
                    for &premise_id in premises {
                        if axioms.contains(&premise_id) {
                            return true;
                        }
                        if visited.insert(premise_id) {
                            queue.push_back(premise_id);
                        }
                    }
                }
            }
        }
    }

    false
}

/// Get axiom labels/conclusions from unsat core
#[must_use]
pub fn get_core_labels(proof: &Proof, core: &UnsatCore) -> Vec<String> {
    core.axioms()
        .iter()
        .filter_map(|&node_id| {
            proof.get_node(node_id).and_then(|node| match &node.step {
                ProofStep::Axiom { conclusion } => Some(conclusion.clone()),
                _ => None,
            })
        })
        .collect()
}

#[cfg(test)]
mod tests;
