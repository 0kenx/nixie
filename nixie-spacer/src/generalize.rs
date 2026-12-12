//! Generalization algorithms for lemma strengthening
//!
//! Implements various generalization techniques:
//! - MIC (Minimal Inductive Clause): Generalize cubes to minimal inductive clauses
//! - CTI (Counterexample To Induction): Use counterexamples to guide generalization
//! - MBP (Model-Based Projection): Project out irrelevant literals
//!
//! Reference: Z3's `muz/spacer/spacer_generalizers.cpp`

#[cfg(test)]
use crate::chc::ChcSystem;
use nixie_core::{TermId, TermKind, TermManager};
#[cfg(test)]
use smallvec::SmallVec;

/// Result of generalization
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct GeneralizationResult {
    /// The generalized lemma (cube)
    pub lemma: SmallVec<[TermId; 8]>,
    /// Whether the result is inductive
    pub is_inductive: bool,
}
#[cfg(test)]
impl GeneralizationResult {
    /// Create a new generalization result
    #[cfg(test)]
    pub fn new(lemma: impl IntoIterator<Item = TermId>) -> Self {
        Self {
            lemma: lemma.into_iter().collect(),
            is_inductive: false,
        }
    }

    /// Convert to a single formula (conjunction of literals)
    #[cfg(test)]
    pub fn to_formula(&self, terms: &mut TermManager) -> TermId {
        if self.lemma.is_empty() {
            terms.mk_true()
        } else if self.lemma.len() == 1 {
            self.lemma[0]
        } else {
            terms.mk_and(self.lemma.iter().copied())
        }
    }
}

/// Generalizer for creating inductive lemmas
#[cfg(test)]
pub(crate) struct Generalizer<'a> {
    /// Term manager
    terms: &'a mut TermManager,
}

#[cfg(test)]
impl<'a> Generalizer<'a> {
    /// Create a new generalizer
    #[cfg(test)]
    pub fn new(terms: &'a mut TermManager, _system: &'a ChcSystem) -> Self {
        Self { terms }
    }

    /// Estimate the size of a term (for prioritization).
    ///
    /// Iterative post-order walk with a memo table. The recursive version
    /// had neither a depth bound nor a memo: it overflowed the stack on
    /// deeply nested input and re-expanded a shared DAG once per path
    /// (`2^n` work for `n` doublings). Because the result is a plain
    /// `usize` with no error channel, a depth cap could only have produced
    /// a silently wrong size, which then mis-orders literal elimination.
    ///
    /// The weights are unchanged: every node counts `1`, and only the kinds
    /// the old `match` enumerated are descended into – anything else
    /// (variables, constants, and operators outside that set) counts as a
    /// single node exactly as before.
    #[cfg(test)]
    fn term_size(&self, term: TermId) -> usize {
        self.accumulate(term, |_| 1)
    }

    /// Estimate the computational cost of a term.
    /// Higher cost means more expensive to check.
    ///
    /// Same iterative post-order walk and the same per-kind weights as the
    /// recursive version it replaces (`Mul`/`Div`/`Mod` = 10, `Add`/`Sub` =
    /// 5, comparisons = 4, `And`/`Or` = 3, `Not` = 2, everything else = 1);
    /// see [`Self::term_size`] for why recursion had to go.
    #[cfg(test)]
    fn term_cost(&self, term: TermId) -> usize {
        use nixie_core::TermKind;

        self.accumulate(term, |kind| match kind {
            TermKind::Mul(_) | TermKind::Div(_, _) | TermKind::Mod(_, _) => 10,
            TermKind::Add(_) | TermKind::Sub(_, _) => 5,
            TermKind::Eq(_, _)
            | TermKind::Le(_, _)
            | TermKind::Lt(_, _)
            | TermKind::Ge(_, _)
            | TermKind::Gt(_, _) => 4,
            TermKind::And(_) | TermKind::Or(_) => 3,
            TermKind::Not(_) => 2,
            _ => 1,
        })
    }

    /// Sum `weight(kind)` over the term skeleton both [`Self::term_size`]
    /// and [`Self::term_cost`] walk, using an explicit stack and a memo.
    ///
    /// A term absent from the manager weighs `1`, matching the old
    /// `let Some(t) = … else { return 1 }` guard in both functions.
    #[cfg(test)]
    fn accumulate(&self, term: TermId, weight: impl Fn(&nixie_core::TermKind) -> usize) -> usize {
        let mut memo: rustc_hash::FxHashMap<TermId, usize> = rustc_hash::FxHashMap::default();
        let mut stack: Vec<(TermId, bool)> = vec![(term, false)];

        while let Some((current, expanded)) = stack.pop() {
            if memo.contains_key(&current) {
                continue;
            }
            let Some(kind) = self.terms.get(current).map(|t| &t.kind) else {
                memo.insert(current, 1);
                continue;
            };
            let children = Self::measured_children(kind);

            if expanded {
                let total = children
                    .iter()
                    .map(|child| memo.get(child).copied().unwrap_or(0))
                    .sum::<usize>()
                    .saturating_add(weight(kind));
                memo.insert(current, total);
            } else {
                stack.push((current, true));
                for child in children {
                    if !memo.contains_key(&child) {
                        stack.push((child, false));
                    }
                }
            }
        }

        memo.get(&term).copied().unwrap_or(1)
    }

    /// The subterms the size/cost estimates descend into.
    ///
    /// Deliberately *not* every child: this reproduces the exact kind set
    /// the recursive estimates enumerated, so the numbers they feed into
    /// the elimination-order heuristics are unchanged.
    #[cfg(test)]
    fn measured_children(kind: &nixie_core::TermKind) -> Vec<TermId> {
        use nixie_core::TermKind;

        match kind {
            TermKind::And(args)
            | TermKind::Or(args)
            | TermKind::Add(args)
            | TermKind::Mul(args) => args.to_vec(),
            TermKind::Not(arg) => vec![*arg],
            TermKind::Eq(a, b)
            | TermKind::Le(a, b)
            | TermKind::Lt(a, b)
            | TermKind::Ge(a, b)
            | TermKind::Gt(a, b)
            | TermKind::Sub(a, b)
            | TermKind::Div(a, b)
            | TermKind::Mod(a, b) => vec![*a, *b],
            _ => Vec::new(),
        }
    }

    /// Extract cube (conjunction of literals) from a formula
    ///
    /// Collect the distinct variables occurring in a term.
    ///
    /// Iterative walk with a visited set (see [`crate::walk`]). The old
    /// recursive helper passed a `HashSet` that looked like memoization but
    /// was the *output* set – it never pruned traversal – so a shared DAG
    /// was re-expanded exponentially, and nesting depth was unbounded.
    /// It also stopped at any operator outside a short enumeration
    /// (`_ => {}`), missing variables under `Ite`, `Implies`, `Apply`,
    /// `Select`/`Store` and every bitvector/string operation, which made the
    /// frequency heuristics score literals on incomplete variable sets.
    #[cfg(test)]
    fn collect_vars(terms: &TermManager, term: TermId) -> Vec<TermId> {
        crate::walk::collect_vars(terms, term)
    }
}

#[cfg(test)]
mod tests;

/// Decomposes a formula into a vector of literals (atoms and negated atoms).
/// Only handles conjunctions; returns error for other forms.
pub(crate) fn extract_cube(terms: &TermManager, formula: TermId) -> Vec<TermId> {
    let mut cube = Vec::new();

    if let Some(term) = terms.get(formula) {
        match &term.kind {
            TermKind::And(args) => {
                // Conjunction: collect all conjuncts
                for &arg in args.iter() {
                    collect_literals(terms, arg, &mut cube);
                }
            }
            _ => {
                // Single literal or complex formula
                collect_literals(terms, formula, &mut cube);
            }
        }
    }

    cube
}

/// Collect literals from a formula into a cube.
///
/// The `And` tree is flattened with an explicit heap stack
/// ([`crate::walk::flatten_conjuncts`]); the previous recursive form
/// descended one native frame per `And` level, with no bound and no
/// error channel (`-> ()`), so deeply nested cube input aborted the
/// process. The per-literal rules are unchanged: `true` conjuncts are
/// skipped, a `false` conjunct resets the cube to itself, and any other
/// literal is appended unless already present.
fn collect_literals(terms: &TermManager, formula: TermId, cube: &mut Vec<TermId>) {
    for literal in crate::walk::flatten_conjuncts(terms, formula) {
        let Some(term) = terms.get(literal) else {
            // Not a term of this manager: ignored, as before.
            continue;
        };
        match &term.kind {
            // Skip true literals.
            TermKind::True => {}
            // False makes the whole cube unsatisfiable.
            TermKind::False => {
                cube.clear();
                cube.push(literal);
            }
            // Atomic literal or negation.
            _ => {
                if !cube.contains(&literal) {
                    cube.push(literal);
                }
            }
        }
    }
}
