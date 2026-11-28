//! Recursive CHC support and analysis.
//!
//! This module provides utilities for detecting and handling recursive
//! predicates in CHC systems, which are common in verification of
//! recursive functions and data structures.
//!
//! Reference: Z3's recursive predicate handling in Spacer

use crate::chc::{ChcSystem, PredId, Rule};
use std::collections::{HashMap, HashSet};
use thiserror::Error;
use tracing::{debug, trace};

/// Errors in recursive CHC analysis
#[derive(Error, Debug)]
pub enum RecursiveError {
    /// Invalid recursion pattern
    #[error("invalid recursion pattern: {0}")]
    InvalidPattern(String),
    /// Cyclic dependency detected
    #[error("cyclic dependency in non-recursive context")]
    CyclicDependency,
}

/// Type of recursion in a predicate
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecursionKind {
    /// Not recursive
    NonRecursive,
    /// Directly recursive (predicate appears in its own rules)
    DirectRecursive,
    /// Mutually recursive with other predicates
    MutuallyRecursive,
    /// Nested recursion (recursive calls within recursive calls)
    NestedRecursive,
}

/// Information about a recursive predicate
#[derive(Debug, Clone)]
pub struct RecursiveInfo {
    /// The predicate ID
    pub pred: PredId,
    /// Kind of recursion
    pub kind: RecursionKind,
    /// Predicates this one depends on
    pub dependencies: HashSet<PredId>,
    /// Predicates that depend on this one
    pub dependents: HashSet<PredId>,
    /// Recursive rules (rules that contain the predicate in both head and body)
    pub recursive_rules: Vec<usize>, // Rule indices
    /// Base case rules (non-recursive rules)
    pub base_rules: Vec<usize>,
}

impl RecursiveInfo {
    /// Create new recursive info
    pub fn new(pred: PredId) -> Self {
        Self {
            pred,
            kind: RecursionKind::NonRecursive,
            dependencies: HashSet::new(),
            dependents: HashSet::new(),
            recursive_rules: Vec::new(),
            base_rules: Vec::new(),
        }
    }

    /// Check if predicate is recursive
    pub fn is_recursive(&self) -> bool {
        self.kind != RecursionKind::NonRecursive
    }

    /// Check if predicate has base cases
    pub fn has_base_cases(&self) -> bool {
        !self.base_rules.is_empty()
    }

    /// Get recursion depth (number of predicates in mutual recursion)
    pub fn recursion_depth(&self) -> usize {
        match self.kind {
            RecursionKind::NonRecursive => 0,
            RecursionKind::DirectRecursive => 1,
            RecursionKind::MutuallyRecursive => self.dependencies.len(),
            RecursionKind::NestedRecursive => self.dependencies.len() + 1,
        }
    }
}

/// Analyzer for recursive CHC systems
pub struct RecursiveAnalyzer<'a> {
    /// The CHC system to analyze
    system: &'a ChcSystem,
    /// Recursive information for each predicate
    info: HashMap<PredId, RecursiveInfo>,
}

impl<'a> RecursiveAnalyzer<'a> {
    /// Create a new recursive analyzer
    pub fn new(system: &'a ChcSystem) -> Self {
        Self {
            system,
            info: HashMap::new(),
        }
    }

    /// Analyze the CHC system for recursion
    pub fn analyze(&mut self) -> Result<(), RecursiveError> {
        debug!("Analyzing CHC system for recursion");

        // Initialize info for all predicates
        for pred in self.system.predicates() {
            self.info.insert(pred.id, RecursiveInfo::new(pred.id));
        }

        // Build dependency graph
        self.build_dependency_graph()?;

        // Detect recursion kinds
        self.detect_recursion_kinds()?;

        // Classify rules
        self.classify_rules()?;

        debug!(
            "Found {} recursive predicates",
            self.info
                .values()
                .filter(|info| info.is_recursive())
                .count()
        );

        Ok(())
    }

    /// Build the dependency graph between predicates
    fn build_dependency_graph(&mut self) -> Result<(), RecursiveError> {
        for rule in self.system.rules() {
            if let Some(head_pred) = rule.head_predicate() {
                // Collect body predicates first
                let body_preds: Vec<PredId> =
                    rule.body.predicates.iter().map(|app| app.pred).collect();

                // Get or create info for head predicate
                let head_info = self
                    .info
                    .entry(head_pred)
                    .or_insert_with(|| RecursiveInfo::new(head_pred));

                // Add dependencies from body predicates
                for body_pred in &body_preds {
                    head_info.dependencies.insert(*body_pred);
                }

                // Now update body predicates (separate borrow)
                for body_pred in body_preds {
                    let body_info = self
                        .info
                        .entry(body_pred)
                        .or_insert_with(|| RecursiveInfo::new(body_pred));
                    body_info.dependents.insert(head_pred);
                }
            }
        }

        Ok(())
    }

    /// Detect recursion kinds for each predicate
    fn detect_recursion_kinds(&mut self) -> Result<(), RecursiveError> {
        // Clone the info to avoid borrow issues
        let pred_ids: Vec<PredId> = self.info.keys().copied().collect();

        for pred_id in pred_ids {
            let kind = self.detect_predicate_recursion(pred_id)?;

            if let Some(info) = self.info.get_mut(&pred_id) {
                info.kind = kind;
                trace!("Predicate {:?} has recursion kind {:?}", pred_id, kind);
            }
        }

        Ok(())
    }

    /// Detect recursion kind for a specific predicate
    fn detect_predicate_recursion(&self, pred: PredId) -> Result<RecursionKind, RecursiveError> {
        let info = self
            .info
            .get(&pred)
            .ok_or_else(|| RecursiveError::InvalidPattern("predicate not found".to_string()))?;

        // Check for direct recursion
        if info.dependencies.contains(&pred) {
            // Check for nested recursion (depends on other recursive predicates)
            let has_recursive_deps = info.dependencies.iter().any(|dep| {
                if let Some(dep_info) = self.info.get(dep) {
                    dep_info.dependencies.contains(&pred) || dep_info.dependencies.contains(dep)
                } else {
                    false
                }
            });

            if has_recursive_deps {
                return Ok(RecursionKind::NestedRecursive);
            } else {
                return Ok(RecursionKind::DirectRecursive);
            }
        }

        // Check for mutual recursion
        for dep in &info.dependencies {
            if let Some(dep_info) = self.info.get(dep)
                && dep_info.dependencies.contains(&pred)
            {
                return Ok(RecursionKind::MutuallyRecursive);
            }
        }

        Ok(RecursionKind::NonRecursive)
    }

    /// Classify rules as recursive or base cases
    fn classify_rules(&mut self) -> Result<(), RecursiveError> {
        for (rule_idx, rule) in self.system.rules().enumerate() {
            if let Some(head_pred) = rule.head_predicate() {
                let is_recursive = self.is_rule_recursive(rule);

                if let Some(info) = self.info.get_mut(&head_pred) {
                    if is_recursive {
                        info.recursive_rules.push(rule_idx);
                    } else {
                        info.base_rules.push(rule_idx);
                    }
                }
            }
        }

        Ok(())
    }

    /// Check if a rule is recursive
    fn is_rule_recursive(&self, rule: &Rule) -> bool {
        if let Some(head_pred) = rule.head_predicate() {
            // Check if head predicate appears in body
            rule.body
                .predicates
                .iter()
                .any(|body_app| body_app.pred == head_pred)
        } else {
            false
        }
    }

    /// Get recursive info for a predicate
    pub fn get_info(&self, pred: PredId) -> Option<&RecursiveInfo> {
        self.info.get(&pred)
    }

    /// Get all recursive predicates
    pub fn recursive_predicates(&self) -> impl Iterator<Item = &RecursiveInfo> {
        self.info.values().filter(|info| info.is_recursive())
    }

    /// Get strongly connected components (mutual recursion groups).
    ///
    /// Tarjan's algorithm, run iteratively over an explicit heap stack.
    ///
    /// Three defects in the previous version are fixed here:
    ///
    /// * **Unbounded recursion.** `strongconnect` recursed once per graph
    ///   edge followed, and the graph is the CHC predicate-dependency graph
    ///   whose size comes from the input file, so a long predicate chain
    ///   overflowed the stack. The procedure produced its result through a
    ///   `&mut Vec`, i.e. no error channel, so a depth cap could only have
    ///   returned silently wrong SCCs.
    /// * **Wrong lowlink.** The tree-edge case took `min` against the
    ///   successor's *index* instead of its *lowlink*, so a cycle closed
    ///   below a successor did not propagate upwards and mutually recursive
    ///   predicate groups were split apart. Spacer uses these groups to
    ///   decide which predicates need joint treatment, so mis-grouping is a
    ///   correctness bug, not just a performance one.
    /// * **`stack.contains(&dep)` linear scan** on every edge, making the
    ///   walk `O(V·E)`; membership is a hash set now.
    pub fn strongly_connected_components(&self) -> Vec<Vec<PredId>> {
        /// One suspended `strongconnect` activation.
        struct Frame {
            /// The node being explored.
            node: PredId,
            /// Its successors, in a stable order.
            successors: Vec<PredId>,
            /// How many successors have been consumed.
            next: usize,
            /// The node's Tarjan lowlink.
            lowlink: usize,
            /// The node's Tarjan index.
            index: usize,
        }

        /// What the current frame asks the driver loop to do next.
        enum Step {
            /// Start exploring this unvisited successor.
            Descend(PredId),
            /// Nothing to do; re-enter the loop.
            Continue,
            /// The current frame is exhausted.
            Finish,
        }

        let mut sccs: Vec<Vec<PredId>> = Vec::new();
        let mut indices: HashMap<PredId, usize> = HashMap::new();
        let mut counter: usize = 0;
        let mut scc_stack: Vec<PredId> = Vec::new();
        let mut on_stack: HashSet<PredId> = HashSet::new();

        let successors_of = |pred: PredId| -> Vec<PredId> {
            self.info
                .get(&pred)
                .map(|info| info.dependencies.iter().copied().collect())
                .unwrap_or_default()
        };

        let mut roots: Vec<PredId> = self.info.keys().copied().collect();
        roots.sort_unstable();

        for root in roots {
            if indices.contains_key(&root) {
                continue;
            }

            let mut frames: Vec<Frame> = vec![{
                indices.insert(root, counter);
                scc_stack.push(root);
                on_stack.insert(root);
                let frame = Frame {
                    node: root,
                    successors: successors_of(root),
                    next: 0,
                    lowlink: counter,
                    index: counter,
                };
                counter = counter.saturating_add(1);
                frame
            }];

            while !frames.is_empty() {
                let step = match frames.last_mut() {
                    Some(frame) => match frame.successors.get(frame.next).copied() {
                        Some(dep) => {
                            frame.next += 1;
                            match indices.get(&dep) {
                                Some(&dep_index) => {
                                    if on_stack.contains(&dep) {
                                        frame.lowlink = frame.lowlink.min(dep_index);
                                    }
                                    Step::Continue
                                }
                                None => Step::Descend(dep),
                            }
                        }
                        None => Step::Finish,
                    },
                    None => break,
                };

                match step {
                    Step::Continue => {}
                    Step::Descend(dep) => {
                        indices.insert(dep, counter);
                        scc_stack.push(dep);
                        on_stack.insert(dep);
                        frames.push(Frame {
                            node: dep,
                            successors: successors_of(dep),
                            next: 0,
                            lowlink: counter,
                            index: counter,
                        });
                        counter = counter.saturating_add(1);
                    }
                    Step::Finish => {
                        let Some(frame) = frames.pop() else {
                            break;
                        };

                        if frame.lowlink == frame.index {
                            let mut scc = Vec::new();
                            while let Some(node) = scc_stack.pop() {
                                on_stack.remove(&node);
                                scc.push(node);
                                if node == frame.node {
                                    break;
                                }
                            }
                            // Keep genuine mutual-recursion groups and
                            // self-recursive singletons only.
                            let keep = scc.len() > 1
                                || scc.first().is_some_and(|first| {
                                    self.info
                                        .get(first)
                                        .is_some_and(|i| i.dependencies.contains(first))
                                });
                            if keep {
                                sccs.push(scc);
                            }
                        }

                        // Returning from the recursive call propagated the
                        // callee's *lowlink* -- not its index -- upwards.
                        if let Some(parent) = frames.last_mut() {
                            parent.lowlink = parent.lowlink.min(frame.lowlink);
                        }
                    }
                }
            }
        }

        sccs
    }
}

#[cfg(test)]
mod tests;
