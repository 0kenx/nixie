//! Dynamic LBD (Literal Block Distance) Updates
//!
//! This module implements dynamic LBD updates for learned clauses during search.
//! LBD is a key metric for clause quality - clauses with lower LBD are more likely
//! to be useful for future conflicts.
//!
//! The dynamic LBD update strategy:
//! - Periodically recompute LBD of learned clauses
//! - If LBD decreases, the clause is becoming more "glue-like" and should be kept
//! - Update clause tier based on improved LBD
//!
//! Reference: "Glucose" SAT solver by Gilles Audemard and Laurent Simon

use crate::clause::{ClauseDatabase, ClauseId, ClauseTier};
use crate::literal::Lit;
use crate::prelude::*;

/// Statistics for dynamic LBD updates
#[derive(Debug, Default, Clone)]
pub struct DynamicLbdStats {
    /// Number of LBD updates performed
    pub updates_performed: u64,
    /// Number of clauses with improved LBD
    pub lbd_improved: u64,
    /// Number of clauses promoted to higher tier due to LBD improvement
    pub tier_promotions: u64,
}

/// Dynamic LBD manager
pub struct DynamicLbdManager {
    /// Interval between LBD updates (in conflicts)
    update_interval: u64,
    /// Conflict counter
    conflicts: u64,
    /// Statistics
    stats: DynamicLbdStats,
    /// Temporary set for LBD computation
    seen_levels: HashSet<u32>,
}

impl DynamicLbdManager {
    /// Create a new dynamic LBD manager
    pub fn new(update_interval: u64) -> Self {
        Self {
            update_interval,
            conflicts: 0,
            stats: DynamicLbdStats::default(),
            seen_levels: HashSet::new(),
        }
    }

    /// Get statistics
    #[must_use]
    pub fn stats(&self) -> &DynamicLbdStats {
        &self.stats
    }

    /// Increment conflict counter
    pub fn on_conflict(&mut self) {
        self.conflicts += 1;
    }

    /// Check if it's time to update LBDs
    #[must_use]
    pub fn should_update(&self) -> bool {
        self.conflicts.is_multiple_of(self.update_interval)
    }

    /// Compute LBD for a clause given variable decision levels
    ///
    /// LBD (Literal Block Distance) is the number of distinct decision levels
    /// in the clause. Lower LBD means the clause is more "glue-like" and
    /// connects more decision levels.
    fn compute_lbd(&mut self, lits: &[Lit], level: &[u32]) -> u32 {
        self.seen_levels.clear();

        for &lit in lits {
            let var_level = level[lit.var().index()];
            if var_level > 0 {
                self.seen_levels.insert(var_level);
            }
        }

        self.seen_levels.len() as u32
    }

    /// Update LBD for a single clause
    ///
    /// Returns true if the LBD was improved
    pub fn update_clause_lbd(
        &mut self,
        clause_id: ClauseId,
        clauses: &mut ClauseDatabase,
        level: &[u32],
    ) -> bool {
        let Some(clause) = clauses.get(clause_id) else {
            return false;
        };

        // Only update learned clauses
        if !clause.learned || clause.deleted {
            return false;
        }

        let old_lbd = clause.lbd;
        let old_tier = clause.tier;
        let lits: Vec<Lit> = clause.lits.to_vec();

        // Compute new LBD
        let new_lbd = self.compute_lbd(&lits, level);

        // Update if improved
        if new_lbd < old_lbd && clauses.get(clause_id).is_some() {
            clauses.set_lbd(clause_id, new_lbd);

            // Promote to Core tier if LBD is very low (glue clause)
            if new_lbd <= 2
                && clauses
                    .get(clause_id)
                    .is_some_and(|c| c.tier != ClauseTier::Core)
            {
                clauses.promote_to_core(clause_id);
                self.stats.tier_promotions += 1;
            }
            // Promote from Local to Mid if LBD improved significantly
            else if new_lbd < old_lbd && old_tier == ClauseTier::Local {
                clauses.set_tier(clause_id, ClauseTier::Mid);
                self.stats.tier_promotions += 1;
            }

            self.stats.lbd_improved += 1;
            return true;
        }

        false
    }

    /// Update LBDs for all learned clauses
    ///
    /// Returns the number of clauses with improved LBD
    pub fn update_all_lbds(&mut self, clauses: &mut ClauseDatabase, level: &[u32]) -> u64 {
        let mut improved = 0;

        // Collect clause IDs first to avoid borrow checker issues
        let clause_ids: Vec<ClauseId> = clauses
            .iter_ids()
            .filter(|&id| {
                if let Some(clause) = clauses.get(id) {
                    clause.learned && !clause.deleted
                } else {
                    false
                }
            })
            .collect();

        for clause_id in clause_ids {
            if self.update_clause_lbd(clause_id, clauses, level) {
                improved += 1;
            }
        }

        self.stats.updates_performed += 1;
        improved
    }

    /// Update LBDs if it's time to do so
    ///
    /// Returns the number of clauses with improved LBD, or 0 if not time to update
    pub fn maybe_update(&mut self, clauses: &mut ClauseDatabase, level: &[u32]) -> u64 {
        if self.should_update() {
            self.update_all_lbds(clauses, level)
        } else {
            0
        }
    }

    /// Reset conflict counter
    pub fn reset_conflicts(&mut self) {
        self.conflicts = 0;
    }
}

#[cfg(test)]
mod tests;
