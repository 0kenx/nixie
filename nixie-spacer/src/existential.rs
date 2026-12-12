//! Existential quantifier handling for CHCs.
//!
//! This module provides support for CHC rules with existential quantifiers,
//! which are common in verification problems involving non-deterministic choice
//! or abstraction.
//!
//! ## Existentially Quantified CHCs
//!
//! Standard form: `forall X. (body => exists Y. head(X, Y))`
//!
//! Existential variables appear only in the head of rules and represent
//! non-deterministic values or abstracted program variables.
//!
//! ## Handling Strategy
//!
//! 1. **Skolemization**: Convert existentials to fresh constants/functions
//! 2. **Projection**: Project out existential variables when learning lemmas
//! 3. **Witness extraction**: Find concrete values for existentials in counterexamples
//!
//! Reference: Existential handling in Z3's Spacer

use crate::chc::{PredId, PredicateApp, Rule, RuleHead};
use crate::pdr::SpacerError;
use nixie_core::{SortId, TermId, TermKind, TermManager};
use smallvec::SmallVec;
use std::collections::HashMap;
use thiserror::Error;

/// Errors related to existential quantifier handling
#[derive(Error, Debug)]
pub enum ExistentialError {
    /// Unsupported existential pattern
    #[error("unsupported existential pattern: {0}")]
    Unsupported(String),
    /// Skolemization failed
    #[error("skolemization failed: {0}")]
    SkolemizationFailed(String),
    /// Projection failed
    #[error("projection failed: {0}")]
    ProjectionFailed(String),
    /// Spacer error
    #[error("spacer error: {0}")]
    Spacer(#[from] SpacerError),
}

/// Result type for existential operations
pub type ExistentialResult<T> = Result<T, ExistentialError>;

/// Information about existential variables in a rule
#[derive(Debug, Clone)]
pub struct ExistentialInfo {
    /// Variables that are existentially quantified
    pub existential_vars: SmallVec<[(String, SortId); 4]>,
    /// Variables that are universally quantified
    pub universal_vars: SmallVec<[(String, SortId); 4]>,
    /// Whether this rule has any existentials
    pub has_existentials: bool,
}

impl ExistentialInfo {
    /// Analyze a rule for existential variables.
    ///
    /// Existentials are variables that appear in the head's predicate
    /// arguments but are not among the rule's declared universal
    /// variables (`rule.vars`). Actually walking the head's argument
    /// terms (rather than just comparing argument *counts*) requires
    /// resolving each argument's `TermId` back to a variable name/sort,
    /// hence the `terms` parameter.
    ///
    /// This used to leave `existential_vars` permanently empty (`SmallVec::new()`,
    /// never pushed to) and only derive `has_existentials` from a crude
    /// `arg_count > declared_var_count` heuristic -- so any caller that
    /// fed `existential_vars` into [`ExistentialProjector::project`] or
    /// [`SkolemContext::skolemize`] would silently skolemize/project
    /// *nothing*, even on a rule `has_existentials` correctly flagged as
    /// having them.
    pub fn analyze(rule: &Rule, terms: &TermManager) -> Self {
        // Start with all declared universal variables
        let universal_vars: SmallVec<[(String, SortId); 4]> = rule.vars.clone();

        // Collect all variable names that are universal (declared)
        let universal_names: rustc_hash::FxHashSet<&str> =
            rule.vars.iter().map(|(name, _)| name.as_str()).collect();

        // For existentials, walk the head predicate application's
        // argument terms: any argument that is itself a plain variable
        // not among the declared universals is existential.
        let mut existential_vars: SmallVec<[(String, SortId); 4]> = SmallVec::new();
        if let crate::chc::RuleHead::Predicate(app) = &rule.head {
            let mut seen: rustc_hash::FxHashSet<String> = rustc_hash::FxHashSet::default();
            for &arg in &app.args {
                let Some(term) = terms.get(arg) else {
                    continue;
                };
                let TermKind::Var(name_spur) = &term.kind else {
                    // A compound (non-variable) head argument cannot itself
                    // be *the* existentially-bound variable; any existentials
                    // nested inside it are out of scope for this per-argument
                    // scan.
                    continue;
                };
                let name = terms.resolve_str(*name_spur);
                if !universal_names.contains(name) && seen.insert(name.to_string()) {
                    existential_vars.push((name.to_string(), term.sort));
                }
            }
        }

        let has_existentials = !existential_vars.is_empty();

        Self {
            existential_vars,
            universal_vars,
            has_existentials,
        }
    }

    /// Get the number of existential variables
    pub fn num_existentials(&self) -> usize {
        self.existential_vars.len()
    }
}

/// Skolemization context for existential variables
pub struct SkolemContext {
    /// Mapping from existential variables to Skolem functions/constants
    skolem_map: HashMap<String, TermId>,
    /// Fresh counter for Skolem names
    fresh_counter: u32,
}

impl SkolemContext {
    /// Create a new Skolemization context
    pub fn new() -> Self {
        Self {
            skolem_map: HashMap::new(),
            fresh_counter: 0,
        }
    }

    /// Skolemize an existential variable
    ///
    /// For `exists Y. phi(X, Y)` with free variables X, we create:
    /// - A Skolem constant if X is empty: `sk_Y`
    /// - A Skolem function otherwise: `sk_Y(X)`
    pub fn skolemize(
        &mut self,
        terms: &mut TermManager,
        var_name: &str,
        var_sort: SortId,
        free_vars: &[(String, SortId)],
    ) -> ExistentialResult<TermId> {
        // Check if already skolemized
        if let Some(&skolem) = self.skolem_map.get(var_name) {
            return Ok(skolem);
        }

        // Create Skolem term
        // For simplicity, we always create a Skolem constant
        // A full implementation would create Skolem functions for dependent variables
        let sk_name = if free_vars.is_empty() {
            self.fresh_skolem_name(var_name)
        } else {
            // Include dependencies in the name for uniqueness
            let dep_names: Vec<&str> = free_vars.iter().map(|(n, _)| n.as_str()).collect();
            format!(
                "{}_{}",
                self.fresh_skolem_name(var_name),
                dep_names.join("_")
            )
        };

        let skolem = terms.mk_var(&sk_name, var_sort);

        // Cache the Skolem term
        self.skolem_map.insert(var_name.to_string(), skolem);

        Ok(skolem)
    }

    /// Get fresh Skolem name
    fn fresh_skolem_name(&mut self, base: &str) -> String {
        let name = format!("sk_{}_{}", base, self.fresh_counter);
        self.fresh_counter += 1;
        name
    }
}

impl Default for SkolemContext {
    fn default() -> Self {
        Self::new()
    }
}

/// Existential variable projector
///
/// Projects existential variables out of formulas using quantifier elimination
/// or approximation techniques.
pub struct ExistentialProjector;

impl ExistentialProjector {
    /// Project out existential variables from a formula
    ///
    /// Given a formula `phi(X, Y)` where Y are existential variables,
    /// compute an over-approximation `psi(X)` such that:
    /// - `phi(X, Y)` implies `psi(X)` for all Y
    /// - `psi` contains only variables from X
    pub fn project(
        terms: &mut TermManager,
        formula: TermId,
        existential_vars: &[(String, SortId)],
    ) -> ExistentialResult<TermId> {
        // If no existential variables, return formula as-is
        if existential_vars.is_empty() {
            return Ok(formula);
        }

        // Strategy 1: Syntactic projection (sound over-approximation)
        // If formula is a conjunction, drop all conjuncts containing existentials
        // and keep the rest. This is a sound over-approximation.
        Self::syntactic_projection(terms, formula, existential_vars)
    }

    /// Syntactic projection: drop literals containing existential variables
    ///
    /// This is a sound over-approximation - the result may be weaker than
    /// necessary but is guaranteed to be an over-approximation.
    ///
    /// The disjunction case descends into every disjunct, so the recursion
    /// depth used to equal the `Or`-nesting depth of parsed input; it is an
    /// explicit work stack now. The old code also swallowed a failed
    /// sub-projection with `unwrap_or_else(|_| mk_true())`, turning an
    /// error into a silent `true`; errors propagate with `?` instead.
    fn syntactic_projection(
        terms: &mut TermManager,
        formula: TermId,
        existential_vars: &[(String, SortId)],
    ) -> ExistentialResult<TermId> {
        use nixie_core::TermKind;

        /// One step of the explicit projection stack.
        enum Work {
            /// Project this subformula.
            Eval(TermId),
            /// Combine the top `n` results into a disjunction.
            Disjoin(usize),
        }

        let mut work: Vec<Work> = vec![Work::Eval(formula)];
        let mut values: Vec<TermId> = Vec::new();

        while let Some(item) = work.pop() {
            match item {
                Work::Eval(current) => {
                    let Some(kind) = terms.get(current).map(|t| t.kind.clone()) else {
                        // Unknown subformula: `true` over-approximates anything.
                        let top = terms.mk_true();
                        values.push(top);
                        continue;
                    };

                    match kind {
                        TermKind::And(args) => {
                            // Keep only conjuncts free of existentials.
                            let projected: Vec<TermId> = args
                                .iter()
                                .copied()
                                .filter(|&arg| {
                                    !Self::contains_existential(arg, terms, existential_vars)
                                })
                                .collect();
                            let combined = match projected.as_slice() {
                                [] => terms.mk_true(),
                                [only] => *only,
                                _ => terms.mk_and(projected),
                            };
                            values.push(combined);
                        }
                        TermKind::Or(args) => {
                            work.push(Work::Disjoin(args.len()));
                            for &arg in args.iter().rev() {
                                work.push(Work::Eval(arg));
                            }
                        }
                        _ => {
                            // Atomic formula: keep it unless it mentions an
                            // existential, in which case project it to `true`.
                            if Self::contains_existential(current, terms, existential_vars) {
                                let top = terms.mk_true();
                                values.push(top);
                            } else {
                                values.push(current);
                            }
                        }
                    }
                }
                Work::Disjoin(count) => {
                    let args = values.split_off(values.len().saturating_sub(count));
                    let combined = terms.mk_or(args);
                    values.push(combined);
                }
            }
        }

        // Exactly one value is produced for the root; the fallback covers no
        // structurally reachable case, and `true` remains a sound answer.
        Ok(values.pop().unwrap_or_else(|| terms.mk_true()))
    }

    /// Check if a term contains any existential variables
    fn contains_existential(
        term: TermId,
        terms: &TermManager,
        existential_vars: &[(String, SortId)],
    ) -> bool {
        // Enhanced implementation: traverse term AST to check for existential variables
        use std::collections::HashSet;

        // Build set of existential variable names for fast lookup
        let existential_names: HashSet<&str> = existential_vars
            .iter()
            .map(|(name, _)| name.as_str())
            .collect();

        // Check if term contains any existential variable
        Self::contains_existential_rec(term, terms, &existential_names)
    }

    /// Helper for checking existential occurrence.
    ///
    /// This detector is **conservative in one direction only**: answering
    /// "yes, it may contain an existential" merely projects a conjunct away
    /// (a sound over-approximation), whereas answering "no" for a term that
    /// *does* mention an existential variable keeps that variable in the
    /// projected formula – an unsound result, because Spacer then treats a
    /// formula still quantified over Y as if it were over X alone.
    ///
    /// Two defects made the old recursive version answer "no" wrongly:
    ///
    /// * its `match` ended in `_ => false`, so an existential occurring
    ///   under any kind it did not enumerate – `Ite`, `Implies`, `Xor`,
    ///   `Distinct`, `Neg`, `Select`/`Store`, `Apply`, every bitvector and
    ///   string operation, a quantifier body, a `Let` body – was reported
    ///   as absent;
    /// * a dangling `TermId` also answered `false`, i.e. "definitely no
    ///   existential", when nothing at all is known about it.
    ///
    /// Both are fixed here: descent is via
    /// [`nixie_core::ast::traversal::get_children`] (exhaustive over
    /// `TermKind`, so a new variant is a compile error there rather than a
    /// silent `false` here), and an unknown id answers `true` – the
    /// conservative direction. Descending into quantifier bodies without
    /// tracking shadowing is likewise conservative: a *bound* variable that
    /// happens to share a name is reported as an occurrence, which can only
    /// over-project.
    ///
    /// The walk is iterative with a `visited` set (see [`crate::walk`]): the
    /// old form both overflowed the stack on deeply nested input and
    /// re-expanded shared subterms exponentially.
    fn contains_existential_rec(
        term: TermId,
        terms: &TermManager,
        existential_names: &std::collections::HashSet<&str>,
    ) -> bool {
        use nixie_core::TermKind;

        crate::walk::any_node(terms, term, |_, kind| match kind {
            Some(TermKind::Var(name_spur)) => {
                existential_names.contains(terms.resolve_str(*name_spur))
            }
            Some(_) => false,
            // Unknown term: assume the worst rather than claim it is clean.
            None => true,
        })
    }
}

/// Witness extraction for existential variables
///
/// Extracts concrete values (witnesses) for existential variables from
/// counterexamples or models.
pub struct WitnessExtractor;

impl WitnessExtractor {
    /// Extract witnesses for existential variables from a model.
    ///
    /// Matching a witness value to the variable it belongs to requires
    /// inspecting each model-key term's [`TermKind::Var`] name, which in turn
    /// needs the owning [`TermManager`]. This method therefore delegates to
    /// [`WitnessExtractor::extract_witnesses_with_terms`]. A previous version
    /// assigned an arbitrary (hash-ordered) model entry to every existential
    /// variable, producing wrong values under wrong names – an unsound result
    /// that this delegation removes.
    pub fn extract_witnesses(
        terms: &TermManager,
        model: &HashMap<TermId, TermId>,
        existential_vars: &[(String, SortId)],
    ) -> HashMap<String, TermId> {
        Self::extract_witnesses_with_terms(terms, model, existential_vars)
    }

    /// Extract witnesses with term manager access for better name matching
    pub fn extract_witnesses_with_terms(
        terms: &TermManager,
        model: &HashMap<TermId, TermId>,
        existential_vars: &[(String, SortId)],
    ) -> HashMap<String, TermId> {
        use nixie_core::TermKind;

        let mut witnesses = HashMap::new();

        for (var_name, _sort) in existential_vars {
            // Search for the variable term in the model
            for (&term_id, &value) in model {
                if let Some(term) = terms.get(term_id) {
                    // Check if this is a variable with the matching name
                    if let TermKind::Var(name_spur) = &term.kind {
                        // Resolve the Spur to a string for comparison
                        if terms.resolve_str(*name_spur) == var_name {
                            witnesses.insert(var_name.clone(), value);
                            break;
                        }
                    }
                }
            }
        }

        witnesses
    }
}

/// Existential quantifier handler
pub struct ExistentialHandler {
    /// Skolem context
    skolem_ctx: SkolemContext,
    /// Cache of analyzed rules
    rule_cache: HashMap<usize, ExistentialInfo>,
}

impl ExistentialHandler {
    /// Create a new existential handler
    pub fn new() -> Self {
        Self {
            skolem_ctx: SkolemContext::new(),
            rule_cache: HashMap::new(),
        }
    }

    /// Analyze a rule for existentials
    pub fn analyze_rule(
        &mut self,
        rule_id: usize,
        rule: &Rule,
        terms: &TermManager,
    ) -> &ExistentialInfo {
        self.rule_cache
            .entry(rule_id)
            .or_insert_with(|| ExistentialInfo::analyze(rule, terms))
    }

    /// Preprocess a rule by eliminating existentials
    ///
    /// This function:
    /// 1. Identifies existential variables in the rule
    /// 2. Skolemizes them using fresh Skolem constants/functions
    /// 3. Returns a transformed rule with existentials replaced by Skolem terms
    pub fn preprocess_rule(
        &mut self,
        terms: &mut TermManager,
        _pred: PredId,
        rule: &Rule,
    ) -> ExistentialResult<Rule> {
        // Step 1: Analyze rule for existential variables
        // Clone the info to avoid borrow checker issues
        let info = self
            .analyze_rule(rule.id.raw() as usize, rule, terms)
            .clone();

        // If no existentials, return rule unchanged
        if !info.has_existentials || info.existential_vars.is_empty() {
            return Ok(rule.clone());
        }

        // Step 2: Skolemize existential variables
        // The universal variables are the free variables for Skolemization
        let mut skolem_substitution: HashMap<String, TermId> = HashMap::new();

        for (ex_var_name, ex_var_sort) in &info.existential_vars {
            let skolem_term = self.skolem_ctx.skolemize(
                terms,
                ex_var_name,
                *ex_var_sort,
                &info.universal_vars,
            )?;
            skolem_substitution.insert(ex_var_name.clone(), skolem_term);
        }

        // Step 3: Transform the rule by replacing every existential's
        // occurrence in the head with its Skolem term, and adding the
        // Skolem variables to the universal quantifiers.
        //
        // Existentials appear only in the head (per this module's own
        // documented contract), so only the head's predicate-application
        // arguments need rewriting -- the body never references them.
        let mut new_vars = rule.vars.clone();
        for (ex_var_name, ex_var_sort) in &info.existential_vars {
            if let Some(&skolem_term) = skolem_substitution.get(ex_var_name)
                && let Some(term) = terms.get(skolem_term)
                && let TermKind::Var(spur) = &term.kind
            {
                let name = terms.resolve_str(*spur);
                new_vars.push((name.to_string(), *ex_var_sort));
            }
        }

        let new_head = match &rule.head {
            RuleHead::Predicate(app) => {
                let new_args: SmallVec<[TermId; 4]> = app
                    .args
                    .iter()
                    .map(|&arg| {
                        // Replace an argument only if it's itself a plain
                        // variable matching one of the existentials this
                        // rule was just Skolemized for; every other
                        // argument (a universal variable, or any compound
                        // term) passes through unchanged.
                        let Some(term) = terms.get(arg) else {
                            return arg;
                        };
                        let TermKind::Var(name_spur) = &term.kind else {
                            return arg;
                        };
                        let name = terms.resolve_str(*name_spur);
                        skolem_substitution.get(name).copied().unwrap_or(arg)
                    })
                    .collect();
                RuleHead::Predicate(PredicateApp {
                    pred: app.pred,
                    args: new_args,
                })
            }
            RuleHead::Query => RuleHead::Query,
        };

        let transformed_rule = Rule {
            id: rule.id,
            vars: new_vars,
            body: rule.body.clone(),
            head: new_head,
            name: rule.name.clone(),
        };

        Ok(transformed_rule)
    }

    /// Get Skolem context
    pub fn skolem_context(&self) -> &SkolemContext {
        &self.skolem_ctx
    }

    /// Get Skolem context (mutable)
    pub fn skolem_context_mut(&mut self) -> &mut SkolemContext {
        &mut self.skolem_ctx
    }
}

impl Default for ExistentialHandler {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
