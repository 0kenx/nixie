//! Model Minimization for Debugging.
//!
//! Given a satisfying model, finds a minimal model by identifying which
//! variable assignments are essential (required for satisfiability) and
//! which are optional (can be removed without breaking satisfiability).
//!
//! ## Strategies
//!
//! - **Linear scan**: Remove assignments one by one, check if still satisfying.
//! - **Binary search**: Use binary partitioning to find minimal set faster.
//!
//! ## References
//!
//! - Z3's `smt/smt_model_generator.cpp`

use crate::prelude::*;

/// A variable assignment in the model.
#[derive(Debug, Clone)]
pub struct ModelAssignment {
    /// Variable identifier.
    pub var_id: u32,
    /// Variable name (for display).
    pub name: String,
    /// The value assigned (as a string representation).
    pub value: String,
    /// Whether this is a boolean variable.
    pub is_bool: bool,
}

/// Result of model minimization.
#[derive(Debug, Clone)]
pub struct ModelMinResult {
    /// Variables that are essential (must be assigned for satisfiability).
    pub essential_vars: Vec<ModelAssignment>,
    /// Variables that are optional (can be removed).
    pub optional_vars: Vec<ModelAssignment>,
    /// Statistics about the minimization process.
    pub stats: MinStats,
}

impl ModelMinResult {
    /// Get the total number of variables in the original model.
    pub fn total_vars(&self) -> usize {
        self.essential_vars.len() + self.optional_vars.len()
    }

    /// Get the reduction ratio (0.0 = no reduction, 1.0 = all optional).
    pub fn reduction_ratio(&self) -> f64 {
        let total = self.total_vars();
        if total == 0 {
            return 0.0;
        }
        self.optional_vars.len() as f64 / total as f64
    }

    /// Format the result as human-readable text.
    pub fn format(&self) -> String {
        let mut out = String::new();

        out.push_str("=== Model Minimization Result ===\n\n");
        out.push_str(&format!(
            "Original model size: {} variables\n",
            self.total_vars()
        ));
        out.push_str(&format!(
            "Essential variables:  {}\n",
            self.essential_vars.len()
        ));
        out.push_str(&format!(
            "Optional variables:   {}\n",
            self.optional_vars.len()
        ));
        out.push_str(&format!(
            "Reduction:            {:.1}%\n\n",
            self.reduction_ratio() * 100.0
        ));

        out.push_str(&format!(
            "Checks performed:     {}\n",
            self.stats.checks_performed
        ));
        out.push_str(&format!(
            "Removals attempted:   {}\n",
            self.stats.removals_attempted
        ));
        out.push_str(&format!(
            "Successful removals:  {}\n\n",
            self.stats.successful_removals
        ));

        if !self.essential_vars.is_empty() {
            out.push_str("Essential variables:\n");
            for v in &self.essential_vars {
                out.push_str(&format!("  {} = {}\n", v.name, v.value));
            }
            out.push('\n');
        }

        if !self.optional_vars.is_empty() {
            out.push_str("Optional variables:\n");
            for v in &self.optional_vars {
                out.push_str(&format!("  {} = {} (removable)\n", v.name, v.value));
            }
        }

        out
    }
}

/// Statistics for the minimization process.
#[derive(Debug, Clone, Default)]
pub struct MinStats {
    /// Number of satisfiability checks performed.
    pub checks_performed: u64,
    /// Number of removal attempts.
    pub removals_attempted: u64,
    /// Number of successful removals.
    pub successful_removals: u64,
}

/// A checker function that determines if a subset of assignments is still satisfying.
///
/// Takes a set of (var_id, value) pairs and returns true if satisfying.
pub type SatisfactionChecker = Box<dyn Fn(&[(u32, String)]) -> bool>;

/// Model minimizer.
#[derive(Debug)]
pub struct ModelMinimizer {
    /// Original model assignments.
    assignments: Vec<ModelAssignment>,
    /// Maximum number of checks before giving up.
    max_checks: u64,
}

impl ModelMinimizer {
    /// Create a new model minimizer.
    pub fn new() -> Self {
        Self {
            assignments: Vec::new(),
            max_checks: 10_000,
        }
    }

    /// Set the maximum number of satisfiability checks.
    pub fn set_max_checks(&mut self, max: u64) {
        self.max_checks = max;
    }

    /// Add assignments from the model.
    pub fn add_assignment(&mut self, assignment: ModelAssignment) {
        self.assignments.push(assignment);
    }

    /// Add multiple assignments.
    pub fn add_assignments(&mut self, assignments: impl IntoIterator<Item = ModelAssignment>) {
        self.assignments.extend(assignments);
    }

    /// Clear all assignments.
    pub fn clear(&mut self) {
        self.assignments.clear();
    }

    /// Get the number of assignments.
    pub fn num_assignments(&self) -> usize {
        self.assignments.len()
    }

    /// Minimize the model using linear scan.
    ///
    /// For each assignment, try removing it and check if the remaining
    /// assignments still satisfy the formula. If so, mark it as optional.
    ///
    /// The `checker` function takes a list of (var_id, value) pairs and
    /// returns true if they form a satisfying assignment.
    pub fn minimize_linear<F>(&self, checker: F) -> ModelMinResult
    where
        F: Fn(&[(u32, String)]) -> bool,
    {
        let mut stats = MinStats::default();
        let mut essential = Vec::new();
        let mut optional = Vec::new();

        // Track which indices are still active.
        let mut active: Vec<bool> = vec![true; self.assignments.len()];

        for i in 0..self.assignments.len() {
            if stats.checks_performed >= self.max_checks {
                // Budget exceeded: mark remaining as essential.
                essential.extend(self.assignments.iter().skip(i).cloned());
                break;
            }

            // Try removing assignment i.
            active[i] = false;
            stats.removals_attempted += 1;

            let subset: Vec<(u32, String)> = self
                .assignments
                .iter()
                .enumerate()
                .filter(|(j, _)| active[*j])
                .map(|(_, a)| (a.var_id, a.value.clone()))
                .collect();

            stats.checks_performed += 1;
            if checker(&subset) {
                // Still satisfying without this assignment.
                stats.successful_removals += 1;
                optional.push(self.assignments[i].clone());
            } else {
                // Needed: restore it.
                active[i] = true;
                essential.push(self.assignments[i].clone());
            }
        }

        ModelMinResult {
            essential_vars: essential,
            optional_vars: optional,
            stats,
        }
    }

    /// Minimize the model using binary search partitioning.
    ///
    /// Splits the assignments in half and checks each half. If one half
    /// alone is satisfying, recurse into it. Otherwise, both are needed.
    /// This can be faster than linear scan for models with many optional vars.
    pub fn minimize_binary<F>(&self, checker: F) -> ModelMinResult
    where
        F: Fn(&[(u32, String)]) -> bool,
    {
        let mut stats = MinStats::default();
        let n = self.assignments.len();

        if n == 0 {
            return ModelMinResult {
                essential_vars: Vec::new(),
                optional_vars: Vec::new(),
                stats,
            };
        }

        // Start with all assignments.
        let all: Vec<usize> = (0..n).collect();
        let mut essential_indices: FxHashSet<usize> = FxHashSet::default();

        // Binary search for minimal set.
        self.binary_search_minimal(all, &checker, &mut essential_indices, &mut stats);

        let mut essential = Vec::new();
        let mut optional = Vec::new();

        for (i, assignment) in self.assignments.iter().enumerate() {
            if essential_indices.contains(&i) {
                essential.push(assignment.clone());
            } else {
                optional.push(assignment.clone());
            }
        }

        ModelMinResult {
            essential_vars: essential,
            optional_vars: optional,
            stats,
        }
    }

    /// Binary search for the minimal satisfying set, driven by an explicit
    /// heap stack.
    ///
    /// This used to be a two-call recursion (`Both halves are needed` below
    /// descends into the left half, mutates the essential set, then descends
    /// into the right half). Its return type is `()`, so it has no channel
    /// through which a depth cap could report truncation – a cap could only
    /// silently return a wrong `ModelMinResult`. The recursion is therefore
    /// converted to an explicit stack that preserves the original traversal
    /// order, the original check counts, and the original mutations of
    /// `essential` exactly; the only behavioural difference is that the native
    /// call stack is no longer the depth bound.
    fn binary_search_minimal<F>(
        &self,
        root: Vec<usize>,
        checker: &F,
        essential: &mut FxHashSet<usize>,
        stats: &mut MinStats,
    ) where
        F: Fn(&[(u32, String)]) -> bool,
    {
        let mut stack: Vec<MinFrame> = vec![MinFrame::Descend(root)];

        while let Some(frame) = stack.pop() {
            match frame {
                MinFrame::ResumeRight { left, right } => {
                    // Continuation of the `both halves are needed` case: the
                    // left descent has finished, so hand the right half back
                    // its own turn with the left half pinned as essential.
                    for idx in &right {
                        essential.remove(idx);
                    }
                    for idx in &left {
                        essential.insert(*idx);
                    }
                    stack.push(MinFrame::Descend(right));
                }
                MinFrame::Descend(indices) => {
                    if indices.is_empty() {
                        continue;
                    }

                    if let [idx] = indices[..] {
                        // Single element: check if it is essential.
                        let without = self.subset_where(|i| essential.contains(&i) && i != idx);

                        stats.checks_performed += 1;
                        stats.removals_attempted += 1;

                        if checker(&without) {
                            stats.successful_removals += 1;
                        } else {
                            essential.insert(idx);
                        }
                        continue;
                    }

                    if stats.checks_performed >= self.max_checks {
                        // Budget exceeded: mark all as essential.
                        essential.extend(indices.iter().copied());
                        continue;
                    }

                    let mid = indices.len() / 2;
                    let right: Vec<usize> = indices[mid..].to_vec();
                    let mut left = indices;
                    left.truncate(mid);

                    // Try with only the left half + current essential.
                    let left_set: FxHashSet<usize> = left.iter().copied().collect();
                    let left_subset =
                        self.subset_where(|i| left_set.contains(&i) || essential.contains(&i));

                    stats.checks_performed += 1;
                    if checker(&left_subset) {
                        // Left half alone is sufficient: right half is optional.
                        stats.successful_removals += right.len() as u64;
                        // Descend into left to minimize further.
                        stack.push(MinFrame::Descend(left));
                        continue;
                    }

                    // Try right half alone.
                    let right_set: FxHashSet<usize> = right.iter().copied().collect();
                    let right_subset =
                        self.subset_where(|i| right_set.contains(&i) || essential.contains(&i));

                    stats.checks_performed += 1;
                    if checker(&right_subset) {
                        // Right half alone is sufficient: left half is optional.
                        stats.successful_removals += left.len() as u64;
                        stack.push(MinFrame::Descend(right));
                        continue;
                    }

                    // Both halves are needed: descend into each.
                    // First add all of right to essential, then minimize left;
                    // the resume frame then swaps the roles and takes right.
                    essential.extend(right.iter().copied());
                    stack.push(MinFrame::ResumeRight {
                        left: left.clone(),
                        right,
                    });
                    stack.push(MinFrame::Descend(left));
                }
            }
        }
    }

    /// Project the assignments whose index satisfies `keep` into the
    /// `(var_id, value)` pair list the checker expects.
    fn subset_where(&self, keep: impl Fn(usize) -> bool) -> Vec<(u32, String)> {
        self.assignments
            .iter()
            .enumerate()
            .filter(|(i, _)| keep(*i))
            .map(|(_, a)| (a.var_id, a.value.clone()))
            .collect()
    }
}

/// One pending step of the iterative [`ModelMinimizer::binary_search_minimal`]
/// driver.
///
/// The recursion this replaces had a resume point in the middle of one arm
/// (descend left, mutate the essential set, descend right), so that arm needs
/// its own frame rather than a plain worklist entry.
#[derive(Debug)]
enum MinFrame {
    /// Process this index range as the original recursive call would.
    Descend(Vec<usize>),
    /// Continuation for the `both halves are needed` arm: unpin `right`,
    /// pin `left`, then process `right`.
    ResumeRight {
        /// Left half, pinned as essential before the right half is processed.
        left: Vec<usize>,
        /// Right half, processed after the swap.
        right: Vec<usize>,
    },
}

impl Default for ModelMinimizer {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
