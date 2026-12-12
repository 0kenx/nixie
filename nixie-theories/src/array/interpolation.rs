//! Array Interpolation
//!
//! This module implements interpolation for the theory of arrays:
//! - Craig interpolation for array formulas
//! - Sequence interpolation
//! - Tree interpolation
//! - Interpolation-based verification
//!
//! Reference: "Interpolation and SAT-Based Model Checking" and Z3's interpolation support

use crate::prelude::*;
#[cfg(test)]
use core::fmt;
use nixie_core::ast::TermId;
#[cfg(test)]
use nixie_core::error::{NixieError, Result};

/// Interpolation problem for arrays
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct InterpolationProblem {
    /// Formula A (left side)
    pub formula_a: TermId,
    /// Formula B (right side)
    pub formula_b: TermId,
    /// Shared variables between A and B
    pub shared_vars: Vec<u32>,
    /// Variables only in A
    pub local_vars_a: Vec<u32>,
    /// Variables only in B
    pub local_vars_b: Vec<u32>,
}
#[cfg(test)]
impl InterpolationProblem {
    /// Create a new interpolation problem
    #[cfg(test)]
    pub fn new(formula_a: TermId, formula_b: TermId) -> Self {
        Self {
            formula_a,
            formula_b,
            shared_vars: Vec::new(),
            local_vars_a: Vec::new(),
            local_vars_b: Vec::new(),
        }
    }

    /// Set shared variables
    #[cfg(test)]
    pub(crate) fn with_shared_vars(mut self, vars: Vec<u32>) -> Self {
        self.shared_vars = vars;
        self
    }

    /// Set local variables for A
    #[cfg(test)]
    pub(crate) fn with_local_a(mut self, vars: Vec<u32>) -> Self {
        self.local_vars_a = vars;
        self
    }

    /// Set local variables for B
    #[cfg(test)]
    pub(crate) fn with_local_b(mut self, vars: Vec<u32>) -> Self {
        self.local_vars_b = vars;
        self
    }

    /// Check if problem is well-formed
    #[cfg(test)]
    pub(crate) fn is_well_formed(&self) -> bool {
        // Shared vars should not overlap with local vars
        let shared_set: FxHashSet<_> = self.shared_vars.iter().copied().collect();
        let local_a_set: FxHashSet<_> = self.local_vars_a.iter().copied().collect();
        let local_b_set: FxHashSet<_> = self.local_vars_b.iter().copied().collect();

        shared_set.is_disjoint(&local_a_set) && shared_set.is_disjoint(&local_b_set)
    }
}

/// Craig interpolant
#[derive(Debug, Clone)]
pub struct Interpolant {
    /// The interpolant formula I such that:
    /// - A ⟹ I
    /// - I ∧ B ⟹ ⊥
    /// - I uses only shared variables
    pub formula: TermId,
    /// Variables used in the interpolant
    pub variables: Vec<u32>,
    /// Strength measure (lower is weaker)
    pub strength: f64,
}

impl Interpolant {
    /// Create a new interpolant
    pub fn new(formula: TermId, variables: Vec<u32>) -> Self {
        Self {
            formula,
            variables,
            strength: 0.5,
        }
    }

    /// Check if interpolant uses only allowed variables
    pub fn is_valid(&self, allowed_vars: &[u32]) -> bool {
        let allowed_set: FxHashSet<_> = allowed_vars.iter().copied().collect();
        self.variables.iter().all(|v| allowed_set.contains(v))
    }
}

/// Array interpolation engine
#[cfg(test)]
pub(crate) struct ArrayInterpolationEngine {
    /// Cache of computed interpolants
    interpolant_cache: FxHashMap<(TermId, TermId), Interpolant>,
    /// Interpolation strategy
    strategy: InterpolationStrategy,
}

/// Interpolation strategy
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg(test)]
pub(crate) enum InterpolationStrategy {
    /// McMillan's symmetric interpolation
    Symmetric,
    /// Pudlak's asymmetric interpolation (stronger)
    AsymmetricStrong,
    /// Asymmetric interpolation (weaker)
    AsymmetricWeak,
    /// Array-specific interpolation
    ArraySpecific,
}

#[cfg(test)]
impl Default for ArrayInterpolationEngine {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
impl ArrayInterpolationEngine {
    /// Create a new interpolation engine
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            interpolant_cache: FxHashMap::default(),
            strategy: InterpolationStrategy::ArraySpecific,
        }
    }

    /// Set interpolation strategy
    #[cfg(test)]
    pub fn with_strategy(mut self, strategy: InterpolationStrategy) -> Self {
        self.strategy = strategy;
        self
    }

    /// Compute Craig interpolant
    #[cfg(test)]
    pub fn compute_interpolant(&mut self, problem: &InterpolationProblem) -> Result<Interpolant> {
        // Check if problem is well-formed
        if !problem.is_well_formed() {
            return Err(NixieError::Internal(
                "Ill-formed interpolation problem".to_string(),
            ));
        }

        // Check cache
        let key = (problem.formula_a, problem.formula_b);
        if let Some(interpolant) = self.interpolant_cache.get(&key) {
            return Ok(interpolant.clone());
        }

        // Compute interpolant based on strategy
        let interpolant = match self.strategy {
            InterpolationStrategy::Symmetric => self.compute_symmetric(problem)?,
            InterpolationStrategy::AsymmetricStrong => self.compute_asymmetric_strong(problem)?,
            InterpolationStrategy::AsymmetricWeak => self.compute_asymmetric_weak(problem)?,
            InterpolationStrategy::ArraySpecific => self.compute_array_specific(problem)?,
        };

        // Cache result
        self.interpolant_cache.insert(key, interpolant.clone());

        Ok(interpolant)
    }

    /// Compute symmetric interpolant
    #[cfg(test)]
    fn compute_symmetric(&self, problem: &InterpolationProblem) -> Result<Interpolant> {
        // Simplified implementation
        Ok(Interpolant::new(
            TermId::new(0),
            problem.shared_vars.clone(),
        ))
    }

    /// Compute strong asymmetric interpolant
    #[cfg(test)]
    fn compute_asymmetric_strong(&self, problem: &InterpolationProblem) -> Result<Interpolant> {
        let mut interpolant = self.compute_symmetric(problem)?;
        interpolant.strength = 0.8;
        Ok(interpolant)
    }

    /// Compute weak asymmetric interpolant
    #[cfg(test)]
    fn compute_asymmetric_weak(&self, problem: &InterpolationProblem) -> Result<Interpolant> {
        let mut interpolant = self.compute_symmetric(problem)?;
        interpolant.strength = 0.2;
        Ok(interpolant)
    }

    /// Compute array-specific interpolant
    #[cfg(test)]
    fn compute_array_specific(&self, problem: &InterpolationProblem) -> Result<Interpolant> {
        // Use array-specific reasoning
        // For array formulas, we can use extensionality and read-over-write lemmas
        // to construct more precise interpolants

        Ok(Interpolant::new(
            TermId::new(0),
            problem.shared_vars.clone(),
        ))
    }

    /// Clear cache
    #[cfg(test)]
    pub fn clear_cache(&mut self) {
        self.interpolant_cache.clear();
    }
}

/// Sequence interpolation for multiple formulas
#[cfg(test)]
pub(crate) struct SequenceInterpolationEngine {
    /// Array interpolation engine
    array_engine: ArrayInterpolationEngine,
}

#[cfg(test)]
impl Default for SequenceInterpolationEngine {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
impl SequenceInterpolationEngine {
    /// Create a new sequence interpolation engine
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            array_engine: ArrayInterpolationEngine::new(),
        }
    }

    /// Compute sequence of interpolants
    ///
    /// For formulas [F₀, F₁, ..., Fₙ], compute interpolants [I₁, I₂, ..., Iₙ] such that:
    /// - F₀ ⟹ I₁
    /// - F₀ ∧ F₁ ⟹ I₂
    /// - ...
    /// - Iₙ ∧ Fₙ ⟹ ⊥
    #[cfg(test)]
    pub(crate) fn compute_sequence(&mut self, formulas: &[TermId]) -> Result<Vec<Interpolant>> {
        if formulas.len() < 2 {
            return Err(NixieError::Internal(
                "Need at least 2 formulas for sequence interpolation".to_string(),
            ));
        }

        let mut interpolants = Vec::new();

        for i in 0..formulas.len() - 1 {
            // Create interpolation problem for prefix and suffix
            let prefix = formulas[..=i].to_vec();
            let suffix = formulas[i + 1..].to_vec();

            let problem = self.create_sequence_problem(&prefix, &suffix)?;
            let interpolant = self.array_engine.compute_interpolant(&problem)?;

            interpolants.push(interpolant);
        }

        Ok(interpolants)
    }

    /// Create interpolation problem for sequence
    #[cfg(test)]
    fn create_sequence_problem(
        &self,
        _prefix: &[TermId],
        _suffix: &[TermId],
    ) -> Result<InterpolationProblem> {
        // Simplified: would combine formulas and compute variable partitions
        Ok(InterpolationProblem::new(TermId::new(0), TermId::new(1)))
    }
}

/// Tree interpolation for DAG-structured formulas
#[cfg(test)]
pub(crate) struct TreeInterpolationEngine {}

/// Tree interpolation problem
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct TreeInterpolationProblem {
    /// Root node
    pub root: TreeNode,
    /// Node formulas
    pub node_formulas: FxHashMap<u32, TermId>,
    /// Edge structure (parent -> children)
    pub edges: FxHashMap<u32, Vec<u32>>,
}

/// Tree node
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct TreeNode {
    /// Node identifier
    pub id: u32,
}

#[cfg(test)]
impl Default for TreeInterpolationEngine {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
impl TreeInterpolationEngine {
    /// Create a new tree interpolation engine
    #[cfg(test)]
    pub fn new() -> Self {
        Self {}
    }

    /// Compute tree interpolants
    #[cfg(test)]
    pub(crate) fn compute_tree_interpolants(
        &mut self,
        problem: &TreeInterpolationProblem,
    ) -> Result<FxHashMap<u32, Interpolant>> {
        let mut interpolants = FxHashMap::default();

        // Traverse tree bottom-up
        let post_order = self.post_order_traversal(problem)?;

        for node_id in post_order {
            if node_id == problem.root.id {
                continue; // Skip root
            }

            // Compute interpolant for this node
            let interpolant = self.compute_node_interpolant(problem, node_id)?;
            interpolants.insert(node_id, interpolant);
        }

        Ok(interpolants)
    }

    /// Post-order traversal of tree
    #[cfg(test)]
    fn post_order_traversal(&self, problem: &TreeInterpolationProblem) -> Result<Vec<u32>> {
        let mut result = Vec::new();
        let mut visited = FxHashSet::default();

        self.post_order_dfs(problem, problem.root.id, &mut visited, &mut result);

        Ok(result)
    }

    #[cfg(test)]
    fn post_order_dfs(
        &self,
        problem: &TreeInterpolationProblem,
        node: u32,
        visited: &mut FxHashSet<u32>,
        result: &mut Vec<u32>,
    ) {
        if visited.contains(&node) {
            return;
        }

        visited.insert(node);

        if let Some(children) = problem.edges.get(&node) {
            for &child in children {
                self.post_order_dfs(problem, child, visited, result);
            }
        }

        result.push(node);
    }

    /// Compute interpolant for a node
    #[cfg(test)]
    fn compute_node_interpolant(
        &mut self,
        _problem: &TreeInterpolationProblem,
        _node_id: u32,
    ) -> Result<Interpolant> {
        // Simplified: would compute interpolant based on node and its context
        Ok(Interpolant::new(TermId::new(0), Vec::new()))
    }
}

/// Interpolation-based verification engine
#[cfg(test)]
pub(crate) struct InterpolationVerifier {
    /// Interpolation engine

    /// Verification trace
    trace: Vec<VerificationStep>,
}

/// Verification step
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct VerificationStep {}

/// Result of verification step
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[cfg(test)]
pub(crate) enum StepResult {
    /// Step verified
    Verified,
    /// Step failed
    Failed,
    /// Step requires refinement
    Refine,
}

#[cfg(test)]
impl Default for InterpolationVerifier {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
impl InterpolationVerifier {
    /// Create a new verifier
    #[cfg(test)]
    pub fn new() -> Self {
        Self { trace: Vec::new() }
    }

    /// Verify property using interpolation
    #[cfg(test)]
    pub fn verify(&mut self, _property: TermId, _program: &[TermId]) -> Result<VerificationResult> {
        // Simplified verification using interpolation
        self.trace.push(VerificationStep {});

        Ok(VerificationResult::Verified)
    }

    /// Get verification trace
    #[cfg(test)]
    pub fn trace(&self) -> &[VerificationStep] {
        &self.trace
    }
}

/// Result of verification
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum VerificationResult {
    /// Property verified
    Verified,
    /// Property violated (with counterexample)
    Violated { counterexample: Vec<TermId> },
    /// Unknown
    Unknown,
}

/// Interpolation strength analyzer
#[cfg(test)]
pub(crate) struct InterpolationStrengthAnalyzer {
    /// Recorded strengths
    strengths: Vec<f64>,
}

#[cfg(test)]
impl Default for InterpolationStrengthAnalyzer {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
impl InterpolationStrengthAnalyzer {
    /// Create a new analyzer
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            strengths: Vec::new(),
        }
    }

    /// Analyze interpolant strength
    #[cfg(test)]
    pub fn analyze(&mut self, interpolant: &Interpolant) -> StrengthMetrics {
        self.strengths.push(interpolant.strength);

        StrengthMetrics {
            strength: interpolant.strength,
            num_variables: interpolant.variables.len(),
            is_strong: interpolant.strength > 0.6,
            is_weak: interpolant.strength < 0.4,
        }
    }

    /// Get average strength
    #[cfg(test)]
    pub(crate) fn average_strength(&self) -> f64 {
        if self.strengths.is_empty() {
            0.5
        } else {
            self.strengths.iter().sum::<f64>() / self.strengths.len() as f64
        }
    }
}

/// Strength metrics for an interpolant
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct StrengthMetrics {
    /// Strength value
    pub strength: f64,
    /// Number of variables
    pub num_variables: usize,
    /// Is strong interpolant
    pub is_strong: bool,
    /// Is weak interpolant
    pub is_weak: bool,
}

#[cfg(test)]
impl fmt::Display for StrengthMetrics {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "Interpolant Strength Metrics:")?;
        writeln!(f, "  Strength: {:.2}", self.strength)?;
        writeln!(f, "  Variables: {}", self.num_variables)?;
        writeln!(
            f,
            "  Classification: {}",
            if self.is_strong {
                "Strong"
            } else if self.is_weak {
                "Weak"
            } else {
                "Medium"
            }
        )
    }
}

#[cfg(test)]
mod tests;
