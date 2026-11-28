//! UNSAT core extraction and minimization
//!
//! When a SAT solver determines that a formula is unsatisfiable, it's often
//! useful to extract a minimal subset of clauses that are still unsatisfiable.
//! This is called an UNSAT core.
//!
//! Applications:
//! - Debugging: Understanding why a formula is UNSAT
//! - Optimization: Identifying minimal conflicts
//! - Proof generation: Smaller UNSAT cores lead to smaller proofs

use crate::literal::Lit;
use crate::prelude::*;
use crate::solver::{Solver, SolverResult};

/// UNSAT core extractor
pub struct UnsatCore {
    /// Core clause indices (indices into the original clause set)
    core_clauses: Vec<usize>,
}

impl UnsatCore {
    /// Create a new UNSAT core
    #[must_use]
    pub fn new() -> Self {
        Self {
            core_clauses: Vec::new(),
        }
    }

    /// Extract UNSAT core using assumption-based method
    ///
    /// This method:
    /// 1. Associates each original clause with a unique assumption literal
    /// 2. Solves with all assumptions
    /// 3. If UNSAT, extracts the conflicting assumptions
    /// 4. Maps assumptions back to original clauses
    ///
    /// # Arguments
    ///
    /// * `clauses` - The original clauses
    ///
    /// # Returns
    ///
    /// Vector of clause indices that form an UNSAT core, or None if SAT
    pub fn extract(clauses: &[Vec<Lit>]) -> Option<Vec<usize>> {
        if clauses.is_empty() {
            return None;
        }

        let mut solver = Solver::new();

        // Create assumption literals (one per clause)
        let mut assumptions = Vec::with_capacity(clauses.len());
        for _ in 0..clauses.len() {
            let var = solver.new_var();
            assumptions.push(Lit::pos(var));
        }

        // Add clauses with assumption guards
        // For each clause C, add: assumption => C
        // Which is: ~assumption \/ C
        for (i, clause) in clauses.iter().enumerate() {
            let mut guarded_clause = vec![assumptions[i].negate()];
            guarded_clause.extend_from_slice(clause);
            solver.add_clause(guarded_clause.iter().copied());
        }

        // Solve with all assumptions
        let (result, conflict) = solver.solve_with_assumptions(&assumptions);

        match result {
            SolverResult::Unsat => {
                // Extract conflict core
                if let Some(core) = conflict {
                    let mut core_indices = Vec::new();

                    for lit in core {
                        // Find which assumption this corresponds to
                        if let Some(idx) = assumptions.iter().position(|&a| a == lit) {
                            core_indices.push(idx);
                        }
                    }

                    Some(core_indices)
                } else {
                    // No specific conflict, all clauses are in the core
                    Some((0..clauses.len()).collect())
                }
            }
            _ => None,
        }
    }

    /// Minimize an UNSAT core using deletion-based algorithm
    ///
    /// Tries to remove each clause from the core and checks if it's still UNSAT.
    /// If yes, the clause is not needed; if no, keep it.
    ///
    /// # Arguments
    ///
    /// * `clauses` - The original clauses
    /// * `core` - Initial UNSAT core (indices into clauses)
    ///
    /// # Returns
    ///
    /// Minimized UNSAT core
    pub fn minimize(clauses: &[Vec<Lit>], core: &[usize]) -> Vec<usize> {
        if core.is_empty() {
            return Vec::new();
        }

        let mut current_core: HashSet<usize> = core.iter().copied().collect();

        // Try removing each clause
        for &idx in core {
            // Temporarily remove this clause
            current_core.remove(&idx);

            // Check if still UNSAT
            let mut solver = Solver::new();
            for &i in &current_core {
                solver.add_clause(clauses[i].iter().copied());
            }

            match solver.solve() {
                SolverResult::Unsat => {
                    // Still UNSAT without this clause, keep it removed
                }
                _ => {
                    // Need this clause, add it back
                    current_core.insert(idx);
                }
            }
        }

        let mut result: Vec<usize> = current_core.into_iter().collect();
        result.sort_unstable();
        result
    }

    /// Minimize using binary search (faster for large cores)
    ///
    /// Divides the core into two halves and recursively minimizes.
    ///
    /// # Arguments
    ///
    /// * `clauses` - The original clauses
    /// * `core` - Initial UNSAT core (indices into clauses)
    ///
    /// # Returns
    ///
    /// Minimized UNSAT core
    pub fn minimize_binary(clauses: &[Vec<Lit>], core: &[usize]) -> Vec<usize> {
        if core.len() <= 1 {
            return core.to_vec();
        }

        let mid = core.len() / 2;
        let left = &core[..mid];
        let right = &core[mid..];

        // Try left half alone
        if Self::is_unsat(clauses, left) {
            return Self::minimize_binary(clauses, left);
        }

        // Try right half alone
        if Self::is_unsat(clauses, right) {
            return Self::minimize_binary(clauses, right);
        }

        // Need both halves, minimize each recursively
        let mut min_left = Self::minimize_binary(clauses, left);
        let mut min_right = Self::minimize_binary(clauses, right);
        min_left.append(&mut min_right);
        min_left.sort_unstable();
        min_left
    }

    /// Check if a subset of clauses is UNSAT
    fn is_unsat(clauses: &[Vec<Lit>], indices: &[usize]) -> bool {
        let mut solver = Solver::new();
        for &idx in indices {
            solver.add_clause(clauses[idx].iter().copied());
        }
        matches!(solver.solve(), SolverResult::Unsat)
    }

    /// Get the core clause indices
    #[must_use]
    pub fn core(&self) -> &[usize] {
        &self.core_clauses
    }

    /// Compute core size reduction ratio
    #[must_use]
    pub fn reduction_ratio(original_size: usize, core_size: usize) -> f64 {
        if original_size == 0 {
            0.0
        } else {
            1.0 - (core_size as f64 / original_size as f64)
        }
    }
}

impl Default for UnsatCore {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
