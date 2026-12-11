//! Buchberger's two criteria and the set of pairs whose S-polynomial is
//! known to reduce to zero; `buchberger` drives it.

use crate::polynomial::{Monomial, Polynomial, Var};
use crate::prelude::*;

/// Buchberger's criteria, as `buchberger` applies them.
pub(crate) struct SyzygyComputer {
    /// Buchberger criteria cache (POSITIVE results only – criterion
    /// 2's truth grows monotonically with `zero_pairs`, so a cached
    /// `false` can only be stale)
    criteria_cache: FxHashMap<(usize, usize), BuchbergerCriteria>,
    /// Pairs whose S-polynomial PROVABLY reduces to zero: processed to
    /// zero, coprime leading monomials (criterion 1 is an unconditional
    /// theorem), or recursively chain-verified. The sound form of
    /// Buchberger's second criterion consults this set – a pair (i, j)
    /// is discardable only when some k has `lm_k | lcm(lm_i, lm_j)` AND
    /// both (i,k) and (j,k) are themselves in the set. The simplified
    /// form this replaces (a bare `lm_k | lcm`) is UNSOUND – the
    /// missed-refutation class root-caused in the 𝔽_p engine on
    /// 2026-09-18; tests/grobner_rational_soundness.rs is this
    /// module's gate.
    zero_pairs: HashSet<(usize, usize)>,
}

/// Buchberger's criteria for eliminating critical pairs.
#[derive(Debug, Clone)]
pub(crate) struct BuchbergerCriteria {
    /// Criterion 1: Relatively prime leading terms
    pub criterion1: bool,
    /// Criterion 2: LCM equals product (chain criterion)
    pub criterion2: bool,
}

impl SyzygyComputer {
    /// Create a new syzygy computer.
    pub fn new() -> Self {
        Self {
            criteria_cache: FxHashMap::default(),
            zero_pairs: HashSet::new(),
        }
    }

    /// Record a pair whose S-polynomial provably reduces to zero –
    /// after a processed-to-zero reduction, or a criteria-based
    /// discard. The caller MUST call this for every such event; the
    /// chain criterion's soundness rests on this set containing only
    /// PROVEN facts.
    pub(crate) fn record_zero_pair(&mut self, i: usize, j: usize) {
        self.zero_pairs.insert((i.min(j), i.max(j)));
    }

    /// Apply Buchberger's criteria to eliminate pairs.
    pub(crate) fn apply_buchberger_criteria(
        &mut self,
        i: usize,
        j: usize,
        fi: &Polynomial,
        fj: &Polynomial,
        basis: &[Polynomial],
    ) -> bool {
        // Cache lookup: POSITIVE results only (see the struct field's
        // note – a negative-result cache goes stale as zero_pairs
        // grows).
        if let Some(criteria) = self.criteria_cache.get(&(i, j))
            && (criteria.criterion1 || criteria.criterion2)
        {
            return true;
        }

        // Criterion 1: Relatively prime leading terms
        let criterion1 = self.check_criterion1(fi, fj);

        if criterion1 {
            self.criteria_cache.insert(
                (i, j),
                BuchbergerCriteria {
                    criterion1: true,
                    criterion2: false,
                },
            );
            // Criterion 1 is an unconditional theorem: the pair is
            // provably zero (a chain link may cite it).
            self.zero_pairs.insert((i.min(j), i.max(j)));
            return true;
        }

        // Criterion 2: Chain criterion
        let criterion2 = self.check_criterion2(i, j, fi, fj, basis);

        if criterion2 {
            self.criteria_cache.insert(
                (i, j),
                BuchbergerCriteria {
                    criterion1: false,
                    criterion2: true,
                },
            );
            // The verified chain proves this pair zero too.
            self.zero_pairs.insert((i.min(j), i.max(j)));
            return true;
        }

        // No negative-result cache entry (see the lookup note above).
        false
    }

    /// Check Criterion 1: gcd(LM(fi), LM(fj)) = 1.
    fn check_criterion1(&self, fi: &Polynomial, fj: &Polynomial) -> bool {
        if let (Some(lt_i), Some(lt_j)) = (fi.leading_monomial(), fj.leading_monomial()) {
            // Check if leading monomials are relatively prime
            Self::are_relatively_prime(lt_i, lt_j)
        } else {
            false
        }
    }

    /// Check Criterion 2 (chain criterion, SOUND form): (i, j) is
    /// discardable only when some k has `lm_k | lcm(lm_i, lm_j)` AND
    /// both (i,k) and (j,k) are in `zero_pairs` – provably-zero pairs
    /// (a DAG by construction). Two defects fixed relative to the old
    /// form: (a) the bare chain scan was the UNSOUND simplified
    /// criterion – its divisibility side-checks (`lcm_ik | lcm` etc.)
    /// were tautologies whenever the outer divisibility held, so it
    /// reduced to `∃k: lm_k | lcm`, which drops S-polynomials that do
    /// not reduce to zero (the missed-refutation class, 2026-09-18);
    /// (b) the `lcm == product` early return was criterion 1 restated
    /// – and until this change it ran on VACUOUS monomial helpers (see
    /// `monomial_lcm`'s note), making criterion 1 fire on EVERY pair
    /// and the whole engine a decorated no-op that computed zero
    /// S-polynomials.
    fn check_criterion2(
        &self,
        i: usize,
        j: usize,
        fi: &Polynomial,
        fj: &Polynomial,
        basis: &[Polynomial],
    ) -> bool {
        let (Some(lt_i), Some(lt_j)) = (fi.leading_monomial(), fj.leading_monomial()) else {
            return false;
        };
        let lcm = Self::monomial_lcm(lt_i, lt_j);
        for (k, fk) in basis.iter().enumerate() {
            if k == i || k == j {
                continue;
            }
            let Some(lt_k) = fk.leading_monomial() else {
                continue;
            };
            if !Self::monomial_divides(lt_k, &lcm) {
                continue;
            }
            let (a, b) = (k.min(i), k.max(i));
            let (c, d) = (k.min(j), k.max(j));
            if self.zero_pairs.contains(&(a, b)) && self.zero_pairs.contains(&(c, d)) {
                return true;
            }
        }
        false
    }

    /// Monomial LCM (per-variable max of exponents). Rewritten 2026-09-18
    /// against the REAL `Monomial::vars()` API – the previous version went
    /// through the `MonomialHelper` stub trait whose `powers()` returned a
    /// **static empty map** ("Simplified"), making this and every other
    /// helper vacuous: `are_relatively_prime` was always-true (so criterion
    /// 1 skipped EVERY pair and the engine computed zero S-polynomials),
    /// and lcm/mul/div returned near-unit monomials. The stub traits are
    /// deleted below; these are the real operations.
    fn monomial_lcm(m1: &Monomial, m2: &Monomial) -> Monomial {
        let mut pairs: Vec<(Var, u32)> = m1.vars().iter().map(|vp| (vp.var, vp.power)).collect();
        for vp2 in m2.vars() {
            match pairs.iter_mut().find(|(v, _)| *v == vp2.var) {
                Some((_, p)) => *p = (*p).max(vp2.power),
                None => pairs.push((vp2.var, vp2.power)),
            }
        }
        Monomial::from_powers(pairs)
    }

    /// Check if m1 divides m2.
    fn monomial_divides(m1: &Monomial, m2: &Monomial) -> bool {
        m1.vars().iter().all(|vp1| {
            m2.vars()
                .iter()
                .any(|vp2| vp2.var == vp1.var && vp2.power >= vp1.power)
        })
    }

    /// Check if two monomials are relatively prime (no shared
    /// variable – `Monomial` never stores zero exponents).
    fn are_relatively_prime(m1: &Monomial, m2: &Monomial) -> bool {
        m1.vars()
            .iter()
            .all(|vp1| !m2.vars().iter().any(|vp2| vp2.var == vp1.var))
    }
}

impl Default for SyzygyComputer {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
