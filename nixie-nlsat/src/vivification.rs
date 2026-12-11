// NLSAT status (0.3.0): pub(crate), not part of the public API. WIRED: the
// solver strengthens learned clauses at decision level 0 via real unit
// propagation (`solver::inprocess::vivify_learned`), recording results through
// `Vivifier::note_vivified`. The in-module `vivify_clause` (self-subsuming/
// tautology removal over a bare slice) is retained as a lightweight fallback.
//! Vivification for clause strengthening.
//!
//! Vivification is a powerful clause strengthening technique that uses
//! unit propagation to find literals that can be removed from clauses.
//! It's particularly effective at reducing clause sizes without losing
//! logical information.
//!
//! Reference: "Vivification" by Piette et al. (IJCAI 2008)

/// Statistics for vivification.
#[derive(Debug, Clone, Default)]
pub struct VivificationStats {
    /// Number of clauses vivified.
    pub clauses_vivified: u64,
    /// Number of literals removed.
    pub literals_removed: u64,
}

/// Configuration for vivification.
#[derive(Debug, Clone)]
pub(crate) struct VivificationConfig {
    /// Enable vivification.
    pub enabled: bool,
    /// Maximum clause size for vivification.
    pub max_clause_size: usize,
}

impl Default for VivificationConfig {
    fn default() -> Self {
        Self {
            enabled: true,
            max_clause_size: 30,
        }
    }
}

/// Vivification engine.
pub(crate) struct Vivifier {
    config: VivificationConfig,
    stats: VivificationStats,
}

impl Vivifier {
    /// Create a new vivifier with default configuration.
    pub fn new() -> Self {
        Self::with_config(VivificationConfig::default())
    }

    /// Create a new vivifier with the given configuration.
    pub fn with_config(config: VivificationConfig) -> Self {
        Self {
            config,
            stats: VivificationStats::default(),
        }
    }

    /// Record that a clause was strengthened by the solver's unit-propagation
    /// based vivification (which runs against the full clause database rather
    /// than a bare slice; see `NlsatSolver::vivify_learned`), removing
    /// `literals_removed` literals.
    pub(crate) fn note_vivified(&mut self, literals_removed: u64) {
        self.stats.clauses_vivified += 1;
        self.stats.literals_removed += literals_removed;
    }

    /// Get the configuration.
    pub fn config(&self) -> &VivificationConfig {
        &self.config
    }
}

impl Default for Vivifier {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
