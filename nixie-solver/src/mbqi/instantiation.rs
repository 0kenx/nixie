//! Model-Based Instantiation Engine
//!
//! This module implements the core instantiation logic for MBQI. It handles:
//! - Extracting instantiations from models and counterexamples
//! - Conflict-driven instantiation
//! - Pattern matching and trigger selection
//! - Instantiation deduplication and filtering

#![allow(
    missing_docs,
    reason = "docs lag for this module's items (part of the 202-item backlog counted in issue #58); the module docs state the contract"
)]

use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::interner::Spur;
use nixie_core::sort::SortId;
use num_bigint::BigInt;

use super::counterexample::CounterExampleGenerator;
use super::model_completion::CompletedModel;
use super::{Instantiation, InstantiationReason, QuantifiedFormula};

/// Context for instantiation
#[derive(Debug)]
pub struct InstantiationContext {
    /// Term manager
    pub manager: TermManager,
    /// Current model
    pub model: CompletedModel,
    /// Generation counter
    pub generation: u32,
    /// E-graph for equality reasoning (simplified)
    pub equalities: FxHashMap<TermId, TermId>,
}

impl InstantiationContext {
    /// Create a new instantiation context
    pub fn new(manager: TermManager) -> Self {
        Self {
            manager,
            model: CompletedModel::new(),
            generation: 0,
            equalities: FxHashMap::default(),
        }
    }

    /// Set the current model
    pub fn set_model(&mut self, model: CompletedModel) {
        self.model = model;
    }

    /// Increment generation
    pub fn next_generation(&mut self) {
        self.generation += 1;
    }

    /// Add an equality
    pub fn add_equality(&mut self, lhs: TermId, rhs: TermId) {
        self.equalities.insert(lhs, rhs);
        self.equalities.insert(rhs, lhs);
    }

    /// Find representative in equality graph
    pub fn find_representative(&self, term: TermId) -> TermId {
        let mut current = term;
        let mut visited = FxHashSet::default();

        while let Some(&next) = self.equalities.get(&current) {
            if visited.contains(&next) {
                break; // Cycle detected
            }
            visited.insert(current);
            current = next;
        }

        current
    }
}

/// Pattern for instantiation (E-matching style)
#[derive(Debug, Clone)]
pub struct InstantiationPattern {
    /// Terms that form the pattern
    pub terms: Vec<TermId>,
    /// Variables that must be matched
    pub vars: FxHashSet<Spur>,
    /// Number of variables
    pub num_vars: usize,
    /// Pattern quality (higher = better)
    pub quality: f64,
}

impl InstantiationPattern {
    /// Create a new pattern
    pub fn new(terms: Vec<TermId>) -> Self {
        Self {
            terms,
            vars: FxHashSet::default(),
            num_vars: 0,
            quality: 1.0,
        }
    }

    /// Extract patterns from a quantified formula
    pub fn extract_patterns(quantifier: &QuantifiedFormula, manager: &TermManager) -> Vec<Self> {
        let mut patterns = Vec::new();

        // Use explicit patterns if available
        if !quantifier.patterns.is_empty() {
            for pattern_terms in &quantifier.patterns {
                let mut pattern = Self::new(pattern_terms.clone());
                pattern.collect_vars(manager);
                pattern.calculate_quality(manager);
                patterns.push(pattern);
            }
        } else {
            // Auto-generate patterns from the body
            let generated = Self::generate_patterns(quantifier.body, manager);
            patterns.extend(generated);
        }

        patterns
    }

    /// Generate patterns from a term
    fn generate_patterns(term: TermId, manager: &TermManager) -> Vec<Self> {
        let mut patterns = Vec::new();
        let candidates = Self::collect_pattern_candidates(term, manager);

        for candidate in candidates {
            let mut pattern = Self::new(vec![candidate]);
            pattern.collect_vars(manager);
            if pattern.num_vars > 0 {
                pattern.calculate_quality(manager);
                patterns.push(pattern);
            }
        }

        patterns
    }

    /// Collect pattern candidates from a term
    fn collect_pattern_candidates(term: TermId, manager: &TermManager) -> Vec<TermId> {
        let mut candidates = Vec::new();
        let mut visited = FxHashSet::default();
        Self::collect_candidates_iterative(term, &mut candidates, &mut visited, manager);
        candidates
    }

    /// Iteratively collect pattern candidates from a term.
    ///
    /// Pre-order over the deliberately bounded descent set (`Apply` args,
    /// `And`/`Or` args, `Eq`/`Lt`/`Le` sides -- the shapes candidates are
    /// drawn from; other kinds are intentionally not candidate sources), with
    /// an explicit heap stack instead of native recursion so that no input
    /// depth can overflow the call stack. Children are pushed in reverse so
    /// they are visited left-to-right, preserving the recursive walk's
    /// candidate order exactly.
    fn collect_candidates_iterative(
        term: TermId,
        candidates: &mut Vec<TermId>,
        visited: &mut FxHashSet<TermId>,
        manager: &TermManager,
    ) {
        let mut work = vec![term];
        while let Some(t_id) = work.pop() {
            if !visited.insert(t_id) {
                continue;
            }

            let Some(t) = manager.get(t_id) else {
                continue;
            };

            // Function applications are good pattern candidates
            if matches!(t.kind, TermKind::Apply { .. }) {
                candidates.push(t_id);
            }

            match &t.kind {
                TermKind::Apply { args, .. } => {
                    for &arg in args.iter().rev() {
                        work.push(arg);
                    }
                }
                TermKind::And(args) | TermKind::Or(args) => {
                    for &arg in args.iter().rev() {
                        work.push(arg);
                    }
                }
                TermKind::Eq(lhs, rhs) | TermKind::Lt(lhs, rhs) | TermKind::Le(lhs, rhs) => {
                    work.push(*rhs);
                    work.push(*lhs);
                }
                _ => {}
            }
        }
    }

    /// Collect the variables a matcher must bind for this pattern: the free
    /// variables of the pattern terms.
    ///
    /// Delegates to [`utils::free_vars`](crate::mbqi::macros::utils::free_vars)
    /// (the exhaustive, binder-aware, explicit-stack walk in `nixie-core`).
    /// This used to be a local recursive walk that descended only
    /// `Apply`/`Not`/`Neg`/`And`/`Or` and silently dropped everything else,
    /// so a variable sitting under `Eq`, `Ite`, any arithmetic, bit-vector,
    /// array or string operator was never collected: `num_vars` came out
    /// wrong, variable-bearing candidates were discarded by
    /// `generate_patterns` (`num_vars > 0` filter), and a matcher driven by
    /// this set would leave those variables unbound. A variable bound by a
    /// nested binder inside the pattern is correctly *not* collected -- it is
    /// not matchable from outside.
    fn collect_vars(&mut self, manager: &TermManager) {
        self.vars.clear();
        for &term in &self.terms {
            self.vars
                .extend(crate::mbqi::macros::utils::free_vars(term, manager));
        }
        self.num_vars = self.vars.len();
    }

    /// Calculate pattern quality
    fn calculate_quality(&mut self, manager: &TermManager) {
        // Quality factors:
        // - More variables = better (more specific)
        // - Fewer terms = better (simpler)
        // - Contains function applications = better

        let var_factor = 1.0 + (self.num_vars as f64);
        let term_factor = 1.0 / (1.0 + self.terms.len() as f64);
        let func_factor = if self.has_function_applications(manager) {
            2.0
        } else {
            1.0
        };

        self.quality = var_factor * term_factor * func_factor;
    }

    fn has_function_applications(&self, manager: &TermManager) -> bool {
        for &term in &self.terms {
            if let Some(t) = manager.get(term)
                && matches!(t.kind, TermKind::Apply { .. })
            {
                return true;
            }
        }
        false
    }
}

/// Quantifier instantiator
#[derive(Debug)]
pub struct QuantifierInstantiator {
    /// Counterexample generator
    cex_generator: CounterExampleGenerator,
    /// Deduplication cache
    dedup_cache: FxHashSet<InstantiationKey>,
    /// Per-quantifier instantiation depth tracking.
    ///
    /// When a quantifier is instantiated this counter is incremented.  If the
    /// counter reaches `max_depth` (when `max_depth > 0`) further
    /// instantiations of that quantifier are suppressed.
    depth_tracking: FxHashMap<TermId, u32>,
    /// Maximum allowed instantiation depth per quantifier (0 = unlimited).
    pub max_depth: u32,
    /// Statistics
    stats: InstantiatorStats,
}

impl QuantifierInstantiator {
    /// Create a new instantiator (no depth limit)
    pub fn new() -> Self {
        Self {
            cex_generator: CounterExampleGenerator::new(),
            dedup_cache: FxHashSet::default(),
            depth_tracking: FxHashMap::default(),
            max_depth: 0,
            stats: InstantiatorStats::default(),
        }
    }

    /// Create with a specified depth limit
    pub fn with_max_depth(max_depth: u32) -> Self {
        Self {
            cex_generator: CounterExampleGenerator::new(),
            dedup_cache: FxHashSet::default(),
            depth_tracking: FxHashMap::default(),
            max_depth,
            stats: InstantiatorStats::default(),
        }
    }

    /// Return the current depth for a quantifier (0 if not yet instantiated)
    pub fn current_depth(&self, quantifier: TermId) -> u32 {
        self.depth_tracking.get(&quantifier).copied().unwrap_or(0)
    }

    /// Check whether the depth limit permits another instantiation
    fn depth_allows(&self, quantifier: TermId) -> bool {
        if self.max_depth == 0 {
            return true; // unlimited
        }
        self.current_depth(quantifier) < self.max_depth
    }

    /// Increment the depth counter for a quantifier after a successful instantiation.
    pub fn increment_depth(&mut self, quantifier: TermId) {
        let entry = self.depth_tracking.entry(quantifier).or_insert(0);
        *entry = entry.saturating_add(1);
    }

    /// Generate instantiations for a quantifier using model-based approach
    pub fn instantiate_from_model(
        &mut self,
        quantifier: &QuantifiedFormula,
        model: &CompletedModel,
        manager: &mut TermManager,
    ) -> Vec<Instantiation> {
        self.stats.num_instantiation_attempts += 1;

        // Universal quantifiers only: for an existential, body[t/x] is not
        // entailed by (exists x. body), so emitting it as a lemma
        // over-constrains the solver and can flip SAT to UNSAT (same
        // rationale as the is_universal gate in mbqi::integration).
        if !quantifier.is_universal {
            return Vec::new();
        }

        // Depth-bound guard: skip entirely if this quantifier has already been
        // instantiated to the maximum allowed depth.
        if !self.depth_allows(quantifier.term) {
            return Vec::new();
        }

        let mut instantiations = Vec::new();

        // Generate counterexamples
        let cex_result = self.cex_generator.generate(quantifier, model, manager);

        // Convert counterexamples to instantiations
        for cex in cex_result.counterexamples {
            // Recheck depth inside the loop – a single MBQI round may produce
            // many counterexamples but we still want to cap the total.
            if !self.depth_allows(quantifier.term) {
                break;
            }

            // Apply substitution to get ground instance
            let ground_body = self.apply_substitution(quantifier.body, &cex.assignment, manager);

            let inst = cex.to_instantiation(ground_body);

            // Check for duplicates
            if self.is_duplicate(&inst) {
                self.stats.num_duplicates_filtered += 1;
                continue;
            }

            self.record_instantiation(&inst);
            self.increment_depth(quantifier.term);
            instantiations.push(inst);
        }

        self.stats.num_instantiations_generated += instantiations.len();
        instantiations
    }

    /// Generate instantiations using conflict-driven approach
    pub fn instantiate_from_conflict(
        &mut self,
        quantifier: &QuantifiedFormula,
        conflict: &[TermId],
        model: &CompletedModel,
        manager: &mut TermManager,
    ) -> Vec<Instantiation> {
        // Universal quantifiers only (see `instantiate_from_model`).
        if !quantifier.is_universal {
            return Vec::new();
        }

        // Depth-bound guard
        if !self.depth_allows(quantifier.term) {
            return Vec::new();
        }

        let mut instantiations = Vec::new();

        // Analyze the conflict to extract relevant terms
        let conflict_terms = self.extract_relevant_terms(conflict, manager);

        // Try to build instantiations from conflict terms
        for assignment in
            self.build_assignments_from_terms(&quantifier.bound_vars, &conflict_terms, manager)
        {
            if !self.depth_allows(quantifier.term) {
                break;
            }

            let ground_body = self.apply_substitution(quantifier.body, &assignment, manager);

            let inst = Instantiation::with_reason(
                quantifier.term,
                assignment,
                ground_body,
                model.generation,
                InstantiationReason::Conflict,
            );

            if !self.is_duplicate(&inst) {
                self.record_instantiation(&inst);
                self.increment_depth(quantifier.term);
                instantiations.push(inst);
            }
        }

        instantiations
    }

    /// Substitute a quantifier's bound variables in `term`, by variable name.
    ///
    /// Delegates to [`utils::substitute`](crate::mbqi::macros::utils::substitute),
    /// the one shared implementation for this crate, which resolves the
    /// name-keyed map against the term's actual free occurrences and hands the
    /// result to [`TermManager::substitute`].
    ///
    /// This used to be a local recursive walk with a memo table and a
    /// `TermKind` whitelist that ended in `_ => term`, so every kind outside
    /// the whitelist was returned **unchanged** -- the whitelist covered 12 kinds, so
    /// `Xor`, `Distinct`, `Implies`, `Ite`, `Sub`/`Div`/`Mod`/`Neg`,
    /// `Gt`/`Ge`, every bit-vector, string, floating-point and datatype
    /// operator, and every binder fell through. A
    /// bound variable sitting anywhere under such a kind therefore survived
    /// into the "ground instance", which is then not an instance at all: the
    /// engine reported a substitution it had not performed. Four
    /// near-identical copies of that walk existed in this module (here, and in
    /// `instantiation`, `counterexample`, `lazy_instantiation`,
    /// `conflict_driven`); they are all now this one call, because a duplicate
    /// that has diverged four times will diverge again.
    ///
    /// The shared routine additionally descends into
    /// `Forall`/`Exists`/`Let`/`Match` bodies, bindings, cases and trigger
    /// patterns with capture-avoiding alpha-renaming, and walks with an
    /// explicit heap stack rather than native recursion.
    ///
    /// [`TermManager::substitute`]: nixie_core::ast::TermManager::substitute
    fn apply_substitution(
        &self,
        term: TermId,
        subst: &FxHashMap<Spur, TermId>,
        manager: &mut TermManager,
    ) -> TermId {
        crate::mbqi::macros::utils::substitute(term, subst, manager)
    }

    /// Extract relevant terms from a conflict clause.
    ///
    /// Explicit-stack pre-order walk (children pushed in reverse so they are
    /// visited left-to-right, preserving the retired recursion's collection
    /// order); the descent set (`Not`/`Neg`, `And`/`Or`, `Eq`/`Lt` sides,
    /// `Apply` args) is the deliberately bounded shape this heuristic draws
    /// witness values from, unchanged.
    fn extract_relevant_terms(&self, conflict: &[TermId], manager: &TermManager) -> Vec<TermId> {
        let mut terms = Vec::new();
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        let mut work: Vec<TermId> = Vec::new();

        for &root in conflict {
            work.push(root);
            while let Some(t_id) = work.pop() {
                if !visited.insert(t_id) {
                    continue;
                }

                let Some(t) = manager.get(t_id) else {
                    continue;
                };

                // Collect ground terms
                if self.is_ground_value(t_id, manager) {
                    terms.push(t_id);
                }

                match &t.kind {
                    TermKind::Not(arg) | TermKind::Neg(arg) => work.push(*arg),
                    TermKind::And(args) | TermKind::Or(args) => {
                        for &arg in args.iter().rev() {
                            work.push(arg);
                        }
                    }
                    TermKind::Eq(lhs, rhs) | TermKind::Lt(lhs, rhs) => {
                        work.push(*rhs);
                        work.push(*lhs);
                    }
                    TermKind::Apply { args, .. } => {
                        for &arg in args.iter().rev() {
                            work.push(arg);
                        }
                    }
                    _ => {}
                }
            }
        }

        terms
    }

    /// Check if a term is a ground value
    fn is_ground_value(&self, term: TermId, manager: &TermManager) -> bool {
        let Some(t) = manager.get(term) else {
            return false;
        };

        matches!(
            t.kind,
            TermKind::True
                | TermKind::False
                | TermKind::IntConst(_)
                | TermKind::RealConst(_)
                | TermKind::BitVecConst { .. }
        )
    }

    /// Build assignments from terms
    fn build_assignments_from_terms(
        &self,
        bound_vars: &[(Spur, SortId)],
        terms: &[TermId],
        manager: &TermManager,
    ) -> Vec<FxHashMap<Spur, TermId>> {
        let mut assignments = Vec::new();

        // Group terms by sort
        let mut terms_by_sort: FxHashMap<SortId, Vec<TermId>> = FxHashMap::default();
        for &term in terms {
            if let Some(t) = manager.get(term) {
                terms_by_sort.entry(t.sort).or_default().push(term);
            }
        }

        // Build candidate lists for each variable
        let mut candidates = Vec::new();
        for &(_name, sort) in bound_vars {
            let sort_terms = terms_by_sort
                .get(&sort)
                .map(|v| v.as_slice())
                .unwrap_or(&[]);
            candidates.push(sort_terms.to_vec());
        }

        // Enumerate combinations (limited)
        let max_combinations = 10;
        let mut indices = vec![0usize; bound_vars.len()];

        for _ in 0..max_combinations {
            let mut assignment = FxHashMap::default();
            let mut valid = true;

            for (i, &idx) in indices.iter().enumerate() {
                if let Some(cands) = candidates.get(i) {
                    if let Some(&term) = cands.get(idx) {
                        if let Some((name, _)) = bound_vars.get(i) {
                            assignment.insert(*name, term);
                        }
                    } else {
                        valid = false;
                        break;
                    }
                }
            }

            if valid && assignment.len() == bound_vars.len() {
                assignments.push(assignment);
            }

            // Increment indices
            let mut carry = true;
            for (i, idx) in indices.iter_mut().enumerate() {
                if carry {
                    *idx += 1;
                    let limit = candidates.get(i).map_or(1, |c| c.len());
                    if *idx >= limit {
                        *idx = 0;
                    } else {
                        carry = false;
                    }
                }
            }

            if carry {
                break;
            }
        }

        assignments
    }

    /// Check if an instantiation is a duplicate
    fn is_duplicate(&self, inst: &Instantiation) -> bool {
        let key = InstantiationKey::from_instantiation(inst);
        self.dedup_cache.contains(&key)
    }

    /// Record an instantiation for deduplication
    fn record_instantiation(&mut self, inst: &Instantiation) {
        let key = InstantiationKey::from_instantiation(inst);
        self.dedup_cache.insert(key);
    }

    /// Clear deduplication cache and reset depth counters
    pub fn clear_cache(&mut self) {
        self.dedup_cache.clear();
        self.depth_tracking.clear();
        self.cex_generator.clear_cache();
    }

    /// Get statistics
    pub fn stats(&self) -> &InstantiatorStats {
        &self.stats
    }
}

impl Default for QuantifierInstantiator {
    fn default() -> Self {
        Self::new()
    }
}

/// Key for instantiation deduplication
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct InstantiationKey {
    quantifier: TermId,
    binding: Vec<(Spur, TermId)>,
}

impl InstantiationKey {
    fn from_instantiation(inst: &Instantiation) -> Self {
        let mut binding: Vec<_> = inst.substitution.iter().map(|(&k, &v)| (k, v)).collect();
        binding.sort_by_key(|(k, _)| *k);
        Self {
            quantifier: inst.quantifier,
            binding,
        }
    }
}

/// Instantiation engine that coordinates all instantiation strategies
#[derive(Debug)]
pub struct InstantiationEngine {
    /// Main quantifier instantiator
    instantiator: QuantifierInstantiator,
    /// Pattern matcher
    pattern_matcher: PatternMatcher,
    /// Enumerative instantiation
    enumerative: EnumerativeInstantiator,
    /// Statistics
    stats: EngineStats,
}

impl InstantiationEngine {
    /// Create a new instantiation engine
    pub fn new() -> Self {
        Self {
            instantiator: QuantifierInstantiator::new(),
            pattern_matcher: PatternMatcher::new(),
            enumerative: EnumerativeInstantiator::new(),
            stats: EngineStats::default(),
        }
    }

    /// Generate instantiations for a quantifier.
    ///
    /// **Universal quantifiers only.** For an existential, `body[t/x]` is not
    /// entailed by `(exists x. body)`: asserting an arbitrary instance as a
    /// lemma over-constrains the solver and can flip SAT to UNSAT. The
    /// integration layer already refuses to route existentials here
    /// (`mbqi::integration` gates every call on `is_universal`); this check
    /// closes the same hole on the public API, where nothing else guards the
    /// pattern-based and enumerative strategies below.
    pub fn instantiate(
        &mut self,
        quantifier: &QuantifiedFormula,
        model: &CompletedModel,
        manager: &mut TermManager,
    ) -> Vec<Instantiation> {
        if !quantifier.is_universal {
            return Vec::new();
        }

        let mut instantiations = Vec::new();

        // Strategy 1: Model-based instantiation
        let model_based = self
            .instantiator
            .instantiate_from_model(quantifier, model, manager);
        instantiations.extend(model_based);

        // Strategy 2: Pattern-based instantiation (if patterns exist)
        if !quantifier.patterns.is_empty() {
            let pattern_based = self
                .pattern_matcher
                .match_patterns(quantifier, model, manager);
            instantiations.extend(pattern_based);
        }

        // Strategy 3: Enumerative instantiation (as fallback)
        if instantiations.is_empty() {
            let enumerative = self.enumerative.enumerate(quantifier, model, manager, 10);
            instantiations.extend(enumerative);
        }

        self.stats.num_instantiations += instantiations.len();
        instantiations
    }

    /// Clear all caches
    pub fn clear_caches(&mut self) {
        self.instantiator.clear_cache();
        self.pattern_matcher.clear_cache();
    }

    /// Get statistics
    pub fn stats(&self) -> &EngineStats {
        &self.stats
    }
}

impl Default for InstantiationEngine {
    fn default() -> Self {
        Self::new()
    }
}

/// Pattern matcher for E-matching style instantiation
#[derive(Debug)]
struct PatternMatcher {
    /// Match cache
    cache: FxHashMap<TermId, Vec<FxHashMap<Spur, TermId>>>,
}

impl PatternMatcher {
    fn new() -> Self {
        Self {
            cache: FxHashMap::default(),
        }
    }

    fn match_patterns(
        &mut self,
        quantifier: &QuantifiedFormula,
        model: &CompletedModel,
        manager: &mut TermManager,
    ) -> Vec<Instantiation> {
        let mut instantiations = Vec::new();

        // Extract patterns
        let patterns = InstantiationPattern::extract_patterns(quantifier, manager);

        // Match each pattern
        for pattern in patterns {
            let matches = self.match_pattern(&pattern, model, manager);
            for assignment in matches {
                let ground_body = self.apply_substitution(quantifier.body, &assignment, manager);
                let inst = Instantiation::with_reason(
                    quantifier.term,
                    assignment,
                    ground_body,
                    model.generation,
                    InstantiationReason::EMatching,
                );
                instantiations.push(inst);
            }
        }

        instantiations
    }

    fn match_pattern(
        &self,
        _pattern: &InstantiationPattern,
        _model: &CompletedModel,
        _manager: &TermManager,
    ) -> Vec<FxHashMap<Spur, TermId>> {
        // Simplified pattern matching
        // A full implementation would use E-matching algorithms
        Vec::new()
    }

    /// See [`QuantifierInstantiator::apply_substitution`]; both are the same
    /// call into [`utils::substitute`](crate::mbqi::macros::utils::substitute).
    fn apply_substitution(
        &self,
        term: TermId,
        subst: &FxHashMap<Spur, TermId>,
        manager: &mut TermManager,
    ) -> TermId {
        crate::mbqi::macros::utils::substitute(term, subst, manager)
    }

    fn clear_cache(&mut self) {
        self.cache.clear();
    }
}

/// Enumerative instantiator (brute-force small domain)
#[derive(Debug)]
struct EnumerativeInstantiator;

impl EnumerativeInstantiator {
    fn new() -> Self {
        Self
    }

    fn enumerate(
        &self,
        quantifier: &QuantifiedFormula,
        model: &CompletedModel,
        manager: &mut TermManager,
        max_per_var: usize,
    ) -> Vec<Instantiation> {
        let mut instantiations = Vec::new();

        // Build small domains for each variable
        let domains = self.build_small_domains(
            quantifier.term,
            &quantifier.bound_vars,
            model,
            manager,
            max_per_var,
        );

        // Enumerate all combinations
        let combinations = self.enumerate_combinations(&domains);

        for combo in combinations {
            let mut assignment = FxHashMap::default();
            for (i, &value) in combo.iter().enumerate() {
                if let Some((name, _)) = quantifier.bound_vars.get(i) {
                    assignment.insert(*name, value);
                }
            }

            let ground_body =
                crate::mbqi::macros::utils::substitute(quantifier.body, &assignment, manager);

            let inst = Instantiation::with_reason(
                quantifier.term,
                assignment,
                ground_body,
                model.generation,
                InstantiationReason::Enumerative,
            );
            instantiations.push(inst);
        }

        instantiations
    }

    fn build_small_domains(
        &self,
        quantifier_term: TermId,
        bound_vars: &[(Spur, SortId)],
        model: &CompletedModel,
        manager: &mut TermManager,
        max_per_var: usize,
    ) -> Vec<Vec<TermId>> {
        let mut domains = Vec::new();

        for (i, &(_name, sort)) in bound_vars.iter().enumerate() {
            let mut domain = Vec::new();
            // Use the universe if available – as the model's *distinguished
            // values*, not its raw terms: two universe elements the model
            // assigns the same value (`union(a,b)` and `b`) are the same
            // domain point, and instantiating at both emits a lemma that is
            // syntactically fresh but semantically redundant – the ground
            // model does not move, yet the round counts as productive, the
            // rounds never saturate, and the compound closure
            // (`union(union(a,b),a)`, ...) grows the universe and the entry
            // tables without bound (the set-family divergence).  Z3's
            // instantiation set is exactly the distinct values
            // (`restrict_sks_to_inst_set` + `value2expr`); one
            // representative term per value.  Ground elements only: the
            // harvested universe contains bound-variable artifact terms,
            // and instantiating at one emits a lemma about a stray global
            // constant.
            //
            // A constructor argument axis of a defining axiom takes its
            // *semantic* domain instead (see `constructor_tables`): the
            // universe with compounds collapsed through the computed
            // tables, so the seeder stops instantiating `union`-shaped
            // axioms at compounds next to the points they already denote
            // (`(x, b, union(b,b))` is the `(x, b, b)` tuple) – that
            // enumeration is what minted the ever-deeper compounds of the
            // chase.  Non-defining axioms (the merge-forcing `seteq`
            // pairs) keep the raw universe: their instances at *distinct*
            // ground pairs are exactly what forces the merges that shrink
            // the universe back down.
            if let Some(semantic) = model.semantic_domains.get(&(quantifier_term, i)) {
                domain.extend(semantic.iter().copied());
            } else if !model.constructor_sources.is_empty()
                && let Some(domain_frozen) = model.table_domain(sort, manager)
            {
                // Table mode: the completed structure's domain governs the
                // whole problem (the aux restrictions, the tables, the
                // certification semantics) – every engine enumerates the
                // frozen domain, not only the table-owned axioms' axes.
                // Enumerating raw pairs on the *other* axioms of a table
                // problem bloats the observer tables past every chain cap
                // (the set family: one 98-instance enum burst at raw pairs
                // permanently fattened `member` and every later nested
                // check paid for it until the global budget died).
                domain.extend(domain_frozen);
            } else if let Some(universe) = model.table_domain(sort, manager) {
                let mut seen_values: FxHashSet<TermId> = FxHashSet::default();
                for element in universe {
                    let value = model.assignments.get(&element).copied().unwrap_or(element);
                    if seen_values.insert(value) {
                        domain.push(element);
                    }
                }
            }

            // Add default integer candidates from -2 to 5
            if sort == manager.sorts.int_sort {
                for i in -2i64..=5 {
                    let val = manager.mk_int(BigInt::from(i));
                    if !domain.contains(&val) {
                        domain.push(val);
                    }
                }
            } else if sort == manager.sorts.bool_sort {
                domain.push(manager.mk_true());
                domain.push(manager.mk_false());
            }

            domain.truncate(max_per_var);
            domains.push(domain);
        }

        domains
    }

    fn enumerate_combinations(&self, domains: &[Vec<TermId>]) -> Vec<Vec<TermId>> {
        if domains.is_empty() {
            return vec![vec![]];
        }

        let mut results = Vec::new();
        let mut indices = vec![0usize; domains.len()];
        let max_results = 100; // Limit total combinations

        loop {
            let combo: Vec<TermId> = indices
                .iter()
                .enumerate()
                .filter_map(|(i, &idx)| domains.get(i).and_then(|d| d.get(idx).copied()))
                .collect();

            if combo.len() == domains.len() {
                results.push(combo);
            }

            if results.len() >= max_results {
                break;
            }

            // Increment
            let mut carry = true;
            for (i, idx) in indices.iter_mut().enumerate() {
                if carry {
                    *idx += 1;
                    let limit = domains.get(i).map_or(1, |d| d.len());
                    if *idx >= limit {
                        *idx = 0;
                    } else {
                        carry = false;
                    }
                }
            }

            if carry {
                break;
            }
        }

        results
    }
}

/// Statistics for instantiator
#[derive(Debug, Clone, Default)]
pub struct InstantiatorStats {
    pub num_instantiation_attempts: usize,
    pub num_instantiations_generated: usize,
    pub num_duplicates_filtered: usize,
}

/// Statistics for engine
#[derive(Debug, Clone, Default)]
pub struct EngineStats {
    pub num_instantiations: usize,
}

#[cfg(test)]
mod tests;
