// NLSAT status (0.3.0): pub(crate), not part of the public API. WIRED: the
// solver runs `eliminate_subsumed` once before search (`solver::inprocess::preprocess`)
// to drop subsumed original clauses. `` remains for the
// incremental occurrence-list helpers (is_subsumed_by_existing / find_subsumed_clauses)
// that the one-shot pass does not use.
//! Clause Subsumption
//!
//! This module implements clause subsumption checking and backward subsumption.
//! A clause C subsumes clause D if C ⊆ D (all literals in C appear in D).
//! Subsumed clauses can be safely removed from the clause database.
//!
//! Reference: Efficient clause subsumption in modern SAT solvers

use crate::clause::Clause;
use crate::types::Literal;
use std::collections::{HashMap, HashSet};

/// Configuration for subsumption
#[derive(Debug, Clone)]
pub struct SubsumptionConfig {
    /// Enable subsumption checking
    pub enabled: bool,
}

impl Default for SubsumptionConfig {
    fn default() -> Self {
        Self { enabled: true }
    }
}

/// Statistics for subsumption
#[derive(Debug, Default, Clone)]
pub struct SubsumptionStats {
    /// Number of subsumption checks performed
    pub checks: usize,
    /// Number of clauses removed by subsumption
    pub clauses_removed: usize,
}

impl SubsumptionStats {
    /// Create new statistics
    pub fn new() -> Self {
        Self::default()
    }
}

/// Subsumption checker
pub struct SubsumptionChecker {
    config: SubsumptionConfig,
    stats: SubsumptionStats,
    /// Mapping from literal to clause indices containing it
    lit_to_clauses: HashMap<Literal, Vec<usize>>,
}

impl SubsumptionChecker {
    /// Create a new subsumption checker
    pub fn new(config: SubsumptionConfig) -> Self {
        Self {
            config,
            stats: SubsumptionStats::new(),
            lit_to_clauses: HashMap::new(),
        }
    }

    /// Build occurrence list for all literals
    fn build_occurrence_list(&mut self, clauses: &[Clause]) {
        self.lit_to_clauses.clear();

        for (idx, clause) in clauses.iter().enumerate() {
            for &lit in clause.literals() {
                self.lit_to_clauses.entry(lit).or_default().push(idx);
            }
        }
    }

    /// Check if clause c1 subsumes clause c2 (c1 ⊆ c2)
    fn subsumes(&mut self, c1: &Clause, c2: &Clause) -> bool {
        self.stats.checks += 1;

        // Quick check: c1 cannot subsume c2 if c1 is larger
        if c1.len() > c2.len() {
            return false;
        }

        // Convert c2 literals to a set for fast lookup
        let c2_lits: HashSet<Literal> = c2.literals().iter().copied().collect();

        // Check if all literals in c1 are present in c2
        for &lit in c1.literals() {
            if !c2_lits.contains(&lit) {
                return false;
            }
        }

        true
    }

    /// Perform full subsumption elimination on a clause set
    pub fn eliminate_subsumed(&mut self, clauses: Vec<Clause>) -> Vec<Clause> {
        if !self.config.enabled {
            return clauses;
        }

        self.build_occurrence_list(&clauses);

        let mut keep = vec![true; clauses.len()];
        let mut changed = true;

        while changed {
            changed = false;

            for i in 0..clauses.len() {
                if !keep[i] {
                    continue;
                }

                for j in (i + 1)..clauses.len() {
                    if !keep[j] {
                        continue;
                    }

                    if self.subsumes(&clauses[i], &clauses[j]) {
                        keep[j] = false;
                        self.stats.clauses_removed += 1;
                        changed = true;
                    } else if self.subsumes(&clauses[j], &clauses[i]) {
                        keep[i] = false;
                        self.stats.clauses_removed += 1;
                        changed = true;
                        break;
                    }
                }
            }
        }

        clauses
            .into_iter()
            .zip(keep.iter())
            .filter_map(|(c, &k)| if k { Some(c) } else { None })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn make_clause(literals: Vec<Literal>) -> Clause {
        let max_var = literals.iter().map(|lit| lit.var()).max().unwrap_or(0);
        Clause::new(literals, max_var, false, 0)
    }

    #[test]
    fn test_subsumes_basic() {
        let config = SubsumptionConfig::default();
        let mut checker = SubsumptionChecker::new(config);

        // (x1) subsumes (x1 ∨ x2)
        let c1 = make_clause(vec![Literal::positive(1)]);
        let c2 = make_clause(vec![Literal::positive(1), Literal::positive(2)]);

        assert!(checker.subsumes(&c1, &c2));
        assert!(!checker.subsumes(&c2, &c1));
    }
}
