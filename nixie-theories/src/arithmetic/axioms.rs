//! Defining axioms for integer `div` / `mod` and for arithmetic `ite` terms.
//!
//! The linear arithmetic solver only understands sums of scaled *atoms*. Three
//! term shapes look like atoms but carry a meaning the simplex tableau cannot
//! see on its own:
//!
//! * `(div m n)` and `(mod m n)` – SMT-LIB *Euclidean* integer division;
//! * `(ite c a b)` at Int/Real sort – the desugaring of `abs`, `min`, `max`
//!   and of every hand-written conditional value.
//!
//! This module restores the missing meaning by asserting the *defining axioms*
//! of each such term through [`LemmaSink`] (ADR 0030).
//!
//! Reference: Z3's `smt/theory_lra.cpp::mk_idiv_mod_axioms`.

use crate::goal::{LemmaSink, LemmaTrailEntry};
use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};
use num_traits::ToPrimitive;

/// Safety valve on the number of distinct terms that may receive defining
/// axioms in a single solver run. Terms past the cap stay *undefined*, which
/// the honesty gate turns into `Unknown` rather than a guess.
const MAX_ARITH_DEFINED_TERMS: usize = 50_000;
const MAX_REMAINDER_CASES: i64 = 16;

/// Maximum nesting depth explored by [`int_constant`].
const MAX_CONST_EVAL_DEPTH: u32 = 32;

/// Scoped ledger of `div` / `mod` / numeric-`ite` terms whose defining axioms
/// have already been asserted in the current assertion scope.
#[derive(Debug, Default)]
pub struct ArithAxiomState {
    /// `div` / `mod` / numeric-`ite` terms whose defining axioms have already
    /// been asserted. The honesty gate consults this set to decide whether an
    /// atom's meaning is present.
    pub arith_defined_terms: FxHashSet<TermId>,
}

impl ArithAxiomState {
    /// An empty arithmetic-axiom ledger.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Clear the ledger on solver reset.
    pub fn reset(&mut self) {
        self.arith_defined_terms.clear();
    }

    /// Assert the defining axioms of every internalised `div` / `mod` /
    /// numeric `ite` term in `candidates` (in caller-supplied deterministic
    /// order) that does not have them yet.
    pub fn instantiate_arith_axioms(
        &mut self,
        candidates: &[TermId],
        integer_mode: bool,
        expose_wrap_count_signs: bool,
        sink: &mut dyn LemmaSink,
        manager: &mut TermManager,
    ) {
        if candidates.is_empty() {
            return;
        }

        // Give CDCL the sign of each wrap count as a branching choice
        // before encoding the Euclidean identities. On array sums, integer
        // refinement can otherwise spend its budget chasing fractional
        // quotients along an unbounded ray. These atoms are decisions only:
        // no sign is assumed and the identity below still defines div/mod.
        if integer_mode && expose_wrap_count_signs {
            for &term in candidates.iter().take(MAX_ARITH_DEFINED_TERMS) {
                if let Some(TermKind::Mod(m, n)) = manager.get(term).map(|t| &t.kind)
                    && !self.arith_defined_terms.contains(&term)
                    && let Some(divisor) = int_constant(*n, manager)
                    && divisor > MAX_REMAINDER_CASES
                    && divisor.unsigned_abs().is_power_of_two()
                {
                    let q = manager.mk_div(*m, *n);
                    let zero = manager.mk_int(0);
                    let signs = [
                        manager.mk_eq(q, zero),
                        manager.mk_lt(q, zero),
                        manager.mk_gt(q, zero),
                    ];
                    for atom in signs {
                        sink.ensure_atom(atom, manager);
                    }
                }
            }
        }

        let mut zero_divisor_seen: Vec<ZeroDivisorTerm> = Vec::new();

        for &term in candidates {
            let Some(def) = classify(term, manager) else {
                continue;
            };
            let already_defined = self.arith_defined_terms.contains(&term);

            match def {
                ArithDef::Euclidean {
                    dividend,
                    divisor_term,
                    divisor,
                } => {
                    if already_defined || !integer_mode {
                        continue;
                    }
                    if self.arith_defined_terms.len() >= MAX_ARITH_DEFINED_TERMS {
                        break;
                    }
                    self.assert_euclidean_axioms(dividend, divisor_term, divisor, sink, manager);
                }
                ArithDef::ZeroDivisor { dividend, is_mod } => {
                    if !integer_mode {
                        continue;
                    }
                    let fresh = !already_defined;
                    for other in &zero_divisor_seen {
                        if (fresh || other.fresh) && other.is_mod == is_mod {
                            let (t1, m1, t2, m2) = (other.term, other.dividend, term, dividend);
                            assert_zero_divisor_congruence(t1, m1, t2, m2, sink, manager);
                        }
                    }
                    zero_divisor_seen.push(ZeroDivisorTerm {
                        term,
                        dividend,
                        is_mod,
                        fresh,
                    });
                    if fresh {
                        if self.arith_defined_terms.len() >= MAX_ARITH_DEFINED_TERMS {
                            break;
                        }
                        self.mark_arith_defined(term, sink);
                    }
                }
                ArithDef::Ite {
                    cond,
                    then_br,
                    else_br,
                } => {
                    if already_defined {
                        continue;
                    }
                    if self.arith_defined_terms.len() >= MAX_ARITH_DEFINED_TERMS {
                        break;
                    }
                    self.assert_ite_axioms(term, cond, then_br, else_br, sink, manager);
                }
            }
        }
    }

    /// `m = n·(div m n) + (mod m n)` together with `0 <= (mod m n) < abs(n)`.
    fn assert_euclidean_axioms(
        &mut self,
        dividend: TermId,
        divisor_term: TermId,
        divisor: i64,
        sink: &mut dyn LemmaSink,
        manager: &mut TermManager,
    ) {
        let Some(upper) = divisor.checked_abs().and_then(|d| d.checked_sub(1)) else {
            return;
        };

        let quotient = manager.mk_div(dividend, divisor_term);
        let remainder = manager.mk_mod(dividend, divisor_term);
        let zero = manager.mk_int(0);
        let upper_bound = manager.mk_int(upper);

        let scaled_quotient = manager.mk_mul([divisor_term, quotient]);
        let reconstructed = manager.mk_add([scaled_quotient, remainder]);
        let identity = manager.mk_eq(dividend, reconstructed);
        let lower = manager.mk_ge(remainder, zero);
        let upper_axiom = manager.mk_le(remainder, upper_bound);

        for lemma in [identity, lower, upper_axiom] {
            sink.assert_ground_lemma(lemma, manager);
        }

        if 0 < upper && upper <= MAX_REMAINDER_CASES {
            let cases: Vec<TermId> = (0..=upper)
                .map(|k| {
                    let k_term = manager.mk_int(k);
                    manager.mk_eq(remainder, k_term)
                })
                .collect();
            let split = manager.mk_or(cases);
            sink.assert_ground_lemma(split, manager);
        }

        self.mark_arith_defined(quotient, sink);
        self.mark_arith_defined(remainder, sink);
    }

    /// `c => ite = a` and `¬c => ite = b` for an Int/Real-sorted `(ite c a b)`.
    fn assert_ite_axioms(
        &mut self,
        ite: TermId,
        cond: TermId,
        then_br: TermId,
        else_br: TermId,
        sink: &mut dyn LemmaSink,
        manager: &mut TermManager,
    ) {
        let then_eq = manager.mk_eq(ite, then_br);
        let else_eq = manager.mk_eq(ite, else_br);
        let negated_cond = manager.mk_not(cond);
        let then_axiom = manager.mk_implies(cond, then_eq);
        let else_axiom = manager.mk_implies(negated_cond, else_eq);

        for lemma in [then_axiom, else_axiom] {
            sink.assert_ground_lemma(lemma, manager);
        }
        self.mark_arith_defined(ite, sink);
    }

    /// Record that `term` now carries its defining axioms, journalling the
    /// mark so a `pop` drops it alongside the lemma clauses it stands for.
    fn mark_arith_defined(&mut self, term: TermId, sink: &mut dyn LemmaSink) {
        if self.arith_defined_terms.insert(term) {
            sink.record_trail(LemmaTrailEntry::ArithDefinedTerm(term));
        }
    }
}

/// How an arithmetic term that the linear solver treats as an opaque atom gets
/// its meaning back.
#[derive(Debug, Clone, Copy)]
enum ArithDef {
    Euclidean {
        dividend: TermId,
        divisor_term: TermId,
        divisor: i64,
    },
    ZeroDivisor {
        dividend: TermId,
        is_mod: bool,
    },
    Ite {
        cond: TermId,
        then_br: TermId,
        else_br: TermId,
    },
}

fn classify(term: TermId, manager: &TermManager) -> Option<ArithDef> {
    let node = manager.get(term)?;
    let is_int = node.sort == manager.sorts.int_sort;
    let is_numeric = is_int || node.sort == manager.sorts.real_sort;

    match &node.kind {
        TermKind::Div(m, n) | TermKind::Mod(m, n) if is_int => {
            let is_mod = matches!(node.kind, TermKind::Mod(_, _));
            let divisor = int_constant(*n, manager)?;
            if divisor == 0 {
                Some(ArithDef::ZeroDivisor {
                    dividend: *m,
                    is_mod,
                })
            } else {
                Some(ArithDef::Euclidean {
                    dividend: *m,
                    divisor_term: *n,
                    divisor,
                })
            }
        }
        TermKind::Ite(c, a, b) if is_numeric => Some(ArithDef::Ite {
            cond: *c,
            then_br: *a,
            else_br: *b,
        }),
        _ => None,
    }
}

/// The `i64` value of a *constant* integer expression, or `None` when the term
/// is not constant, does not fit in `i64`, or overflows while folding.
pub fn int_constant(term: TermId, manager: &TermManager) -> Option<i64> {
    int_constant_at(term, manager, 0)
}

fn int_constant_at(term: TermId, manager: &TermManager, depth: u32) -> Option<i64> {
    nixie_core::stack_guard!(None);
    if depth >= MAX_CONST_EVAL_DEPTH {
        return None;
    }
    match &manager.get(term)?.kind {
        TermKind::IntConst(n) => n.to_i64(),
        TermKind::Neg(a) => int_constant_at(*a, manager, depth + 1)?.checked_neg(),
        TermKind::Sub(a, b) => {
            let lhs = int_constant_at(*a, manager, depth + 1)?;
            let rhs = int_constant_at(*b, manager, depth + 1)?;
            lhs.checked_sub(rhs)
        }
        TermKind::Add(args) => {
            let mut sum: i64 = 0;
            for &a in args {
                sum = sum.checked_add(int_constant_at(a, manager, depth + 1)?)?;
            }
            Some(sum)
        }
        TermKind::Mul(args) => {
            let mut product: i64 = 1;
            for &a in args {
                product = product.checked_mul(int_constant_at(a, manager, depth + 1)?)?;
            }
            Some(product)
        }
        _ => None,
    }
}

/// `m1 = m2 => (op m1 0) = (op m2 0)`.
fn assert_zero_divisor_congruence(
    left: TermId,
    left_dividend: TermId,
    right: TermId,
    right_dividend: TermId,
    sink: &mut dyn LemmaSink,
    manager: &mut TermManager,
) {
    let antecedent = manager.mk_eq(left_dividend, right_dividend);
    let consequent = manager.mk_eq(left, right);
    let lemma = manager.mk_implies(antecedent, consequent);
    sink.assert_ground_lemma(lemma, manager);
}

struct ZeroDivisorTerm {
    term: TermId,
    dividend: TermId,
    is_mod: bool,
    fresh: bool,
}
