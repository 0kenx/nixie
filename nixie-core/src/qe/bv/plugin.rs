//! BitVector Quantifier Elimination Plugin.
//!
//! Eliminates existential quantifiers over bit-vector variables using three
//! *sound* strategies, tried in order of cost:
//!
//! 1. **Unused variable** – if the quantified variable does not occur free in
//!    the body, `∃ x. φ ≡ φ`.
//! 2. **Definitional equality** – if the body is (or conjoins) `x = t` with
//!    `x` not occurring in `t`, then `∃ x. (x = t ∧ ψ) ≡ ψ[x := t]`.
//! 3. **Small-width brute force** – for a width `w` up to a configured bound
//!    (default 4) and within a term-size budget,
//!    `∃ x:bv[w]. φ ≡ ⋁_{v=0}^{2^w-1} φ[x := v]`.
//!
//! Anything outside these cases returns `None` (an honest "could not
//! eliminate"), never a fabricated formula.
//!
//! Reference: Niemetz et al., "Solving Quantified Bit-Vectors Using
//! Invertibility Conditions"; Z3's `qe/qe_bv_plugin.cpp`.

use crate::ast::{TermId, TermKind, TermManager};
use crate::prelude::*;

/// Variable identifier.
pub type VarId = usize;

/// BitVector constraint.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BvConstraint {
    /// x = value
    Eq(VarId, u64),
    /// x != value
    Neq(VarId, u64),
    /// x < value (unsigned)
    ULt(VarId, u64),
    /// x > value (unsigned)
    UGt(VarId, u64),
    /// Conjunction of constraints.
    And(Vec<BvConstraint>),
    /// Disjunction of constraints.
    Or(Vec<BvConstraint>),
}

/// Configuration for BV quantifier elimination.
#[derive(Debug, Clone)]
pub struct BvQeConfig {
    /// Enable bit-blasting (reserved; the current front-end does not bit-blast).
    pub enable_bit_blasting: bool,
    /// Maximum bitvector width to attempt elimination on at all.
    pub max_bv_width: u32,
    /// Enable case splitting / brute-force enumeration.
    pub enable_case_split: bool,
    /// Maximum width for which brute-force value enumeration is used.
    pub max_brute_force_width: u32,
    /// Term-size budget: brute force is skipped if `term_size(φ) * 2^w`
    /// exceeds this bound.
    pub brute_force_size_budget: usize,
}

impl Default for BvQeConfig {
    fn default() -> Self {
        Self {
            enable_bit_blasting: true,
            max_bv_width: 64,
            enable_case_split: true,
            max_brute_force_width: 4,
            brute_force_size_budget: 4096,
        }
    }
}

/// Statistics for BV quantifier elimination.
#[derive(Debug, Clone, Default)]
pub struct BvQeStats {
    /// Number of quantifiers eliminated.
    pub quantifiers_eliminated: u64,
    /// Number of unused-variable eliminations.
    pub unused_var: u64,
    /// Number of definitional-equality eliminations.
    pub definitional: u64,
    /// Number of brute-force enumerations.
    pub brute_force: u64,
}

/// BitVector quantifier elimination plugin.
#[derive(Debug)]
pub struct BvQePlugin {
    /// Configuration.
    config: BvQeConfig,
    /// Statistics.
    stats: BvQeStats,
}

impl BvQePlugin {
    /// Create a new BV QE plugin.
    pub fn new(config: BvQeConfig) -> Self {
        Self {
            config,
            stats: BvQeStats::default(),
        }
    }

    /// Create with default configuration.
    pub fn default_config() -> Self {
        Self::new(BvQeConfig::default())
    }

    /// Eliminate an existential quantifier over the bit-vector variable `var`
    /// from `formula`.
    ///
    /// `var` must be a `Var` term of bit-vector sort. Returns a formula
    /// equivalent to `∃ var. formula`, or `None` when none of the sound
    /// strategies apply.
    pub fn eliminate(
        &mut self,
        var: TermId,
        formula: TermId,
        tm: &mut TermManager,
    ) -> Option<TermId> {
        let sort = tm.get(var)?.sort;
        let width = tm.sorts.get(sort).and_then(|s| s.bitvec_width())?;
        if width > self.config.max_bv_width {
            return None;
        }

        // 1. Unused variable. The pattern-aware query is used deliberately:
        // an occurrence surviving only in a quantifier trigger still means
        // the variable is *not* unused, and reporting the formula as already
        // var-free would claim an elimination that never happened.
        if !tm.free_vars_including_patterns(formula).contains(&var) {
            self.stats.quantifiers_eliminated += 1;
            self.stats.unused_var += 1;
            return Some(formula);
        }

        // 2. Definitional equality x = t.
        if let Some(result) = self.try_definitional_equality(var, formula, tm) {
            self.stats.quantifiers_eliminated += 1;
            self.stats.definitional += 1;
            return Some(result);
        }

        // 3. Small-width brute force.
        if self.config.enable_case_split
            && width <= self.config.max_brute_force_width
            && let Some(result) = self.eliminate_via_enumeration(var, width, formula, tm)
        {
            self.stats.quantifiers_eliminated += 1;
            self.stats.brute_force += 1;
            return Some(result);
        }

        None
    }

    /// Try `∃ x. (x = t ∧ ψ) ≡ ψ[x := t]` (with `t` free of `x`), covering the
    /// standalone `∃ x. (x = t) ≡ true` case as well.
    fn try_definitional_equality(
        &self,
        var: TermId,
        formula: TermId,
        tm: &mut TermManager,
    ) -> Option<TermId> {
        let kind = tm.get(formula)?.kind.clone();
        match kind {
            TermKind::Eq(a, b) => {
                let def = self.definition_side(var, a, b, tm)?;
                // ∃ x. (x = t) is satisfiable (choose x = t) -> true.
                let _ = def;
                Some(tm.mk_true())
            }
            TermKind::And(args) => {
                // Find a conjunct that is a definition `x = t`.
                let mut def_term: Option<TermId> = None;
                let mut def_index: Option<usize> = None;
                for (i, &conj) in args.iter().enumerate() {
                    if let Some(TermKind::Eq(a, b)) = tm.get(conj).map(|t| t.kind.clone())
                        && let Some(t) = self.definition_side(var, a, b, tm)
                    {
                        def_term = Some(t);
                        def_index = Some(i);
                        break;
                    }
                }
                let (def_term, def_index) = (def_term?, def_index?);

                // Build the remaining conjunction and substitute x := t.
                let rest: Vec<TermId> = args
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| *i != def_index)
                    .map(|(_, &c)| c)
                    .collect();
                let rest_formula = tm.mk_and(rest);
                let mut subst = FxHashMap::default();
                subst.insert(var, def_term);
                Some(tm.substitute(rest_formula, &subst))
            }
            _ => None,
        }
    }

    /// If `a = b` defines `var` (one side is exactly `var`, the other side does
    /// not contain `var`), return the defining term.
    fn definition_side(
        &self,
        var: TermId,
        a: TermId,
        b: TermId,
        tm: &TermManager,
    ) -> Option<TermId> {
        // Pattern-aware on purpose: an occurrence of `var` hiding in a
        // trigger on the other side would make the "definition" circular.
        if a == var && !tm.free_vars_including_patterns(b).contains(&var) {
            Some(b)
        } else if b == var && !tm.free_vars_including_patterns(a).contains(&var) {
            Some(a)
        } else {
            None
        }
    }

    /// `∃ x:bv[w]. φ ≡ ⋁_{v} φ[x := v]`, subject to the size budget.
    fn eliminate_via_enumeration(
        &self,
        var: TermId,
        width: u32,
        formula: TermId,
        tm: &mut TermManager,
    ) -> Option<TermId> {
        let count = 1u64 << width; // width <= 4 -> at most 16
        let size = tm.term_size(formula);
        if size.saturating_mul(count as usize) > self.config.brute_force_size_budget {
            return None;
        }

        let mut disjuncts = Vec::with_capacity(count as usize);
        for v in 0..count {
            let value = tm.mk_bitvec(v as i64, width);
            let mut subst = FxHashMap::default();
            subst.insert(var, value);
            disjuncts.push(tm.substitute(formula, &subst));
        }
        Some(tm.mk_or(disjuncts))
    }

    /// Extract bit-vector constraints on `var` from `formula`.
    ///
    /// Constraint extraction over the legacy [`VarId`]-based [`BvConstraint`]
    /// model is not implemented; this returns an empty vector (honestly, "no
    /// constraints extracted"), never fabricated ones. The elimination
    /// strategies above do not depend on it.
    pub fn extract_constraints(&self, _formula: TermId, _var: TermId) -> Vec<BvConstraint> {
        Vec::new()
    }

    /// Get statistics.
    pub fn stats(&self) -> &BvQeStats {
        &self.stats
    }

    /// Reset plugin state.
    pub fn reset(&mut self) {
        self.stats = BvQeStats::default();
    }
}

#[cfg(test)]
mod tests;
