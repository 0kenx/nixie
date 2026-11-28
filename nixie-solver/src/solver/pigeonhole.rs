//! Pigeonhole principle encoding and integer domain clause generation.
//!
//! This module provides SAT-level encodings for:
//! - Pigeonhole exclusion clauses for integer-domain terms
//! - Select equality splits for array theory reasoning
//! - Integer domain enumeration clauses for bounded variables

use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};
use num_bigint::BigInt;
use num_traits::ToPrimitive;

use super::Solver;

impl Solver {
    /// Add pigeonhole exclusion clauses from pre-collected domains and disequalities.
    pub(super) fn add_pigeonhole_exclusions_from(
        &mut self,
        domains: &FxHashMap<TermId, (i64, i64)>,
        diseq_pairs: &[(TermId, TermId)],
        manager: &mut TermManager,
    ) {
        for &(x, y) in diseq_pairs {
            let x_domain = domains.get(&x).copied();
            let y_domain = domains.get(&y).copied();
            if let (Some((x_lo, x_hi)), Some((y_lo, y_hi))) = (x_domain, y_domain) {
                let lo = x_lo.max(y_lo);
                let hi = x_hi.min(y_hi);
                if hi >= lo && (hi - lo) <= 20 {
                    for v in lo..=hi {
                        let val = manager.mk_int(BigInt::from(v));
                        let eq_x = manager.mk_eq(x, val);
                        let eq_y = manager.mk_eq(y, val);
                        let lit_x = self.encode(eq_x, manager);
                        let lit_y = self.encode(eq_y, manager);
                        // At most one of x and y can equal k
                        let _ = self.sat.add_clause([lit_x.negate(), lit_y.negate()]);
                    }
                }
            }
        }
    }

    /// Scan `term` for bounded integer domains and disequality pairs that a
    /// pigeonhole encoding can exploit.
    ///
    /// Iterative (explicit task stack), so the `Implies` / `And` nesting of the
    /// assertion is bounded by memory rather than by the native call stack.
    /// The task ordering reproduces the recursive traversal exactly, including
    /// the fact that an `And`'s own `domains.insert` runs *after* the scans of
    /// its nested elements – so an inner domain for the same variable is
    /// overwritten by the enclosing `And`, as before.
    pub(super) fn scan_for_pigeonhole(
        &self,
        term: TermId,
        manager: &TermManager,
        domains: &mut FxHashMap<TermId, (i64, i64)>,
        diseq_pairs: &mut Vec<(TermId, TermId)>,
    ) {
        /// One pending unit of the scan.
        enum ScanTask {
            /// Scan this term.
            Scan(TermId),
            /// Record the domain an `And` established, after its nested
            /// elements have been scanned.
            RecordDomain { var: TermId, lo: i64, hi: i64 },
        }

        let mut stack: Vec<ScanTask> = vec![ScanTask::Scan(term)];
        while let Some(task) = stack.pop() {
            let term = match task {
                ScanTask::RecordDomain { var, lo, hi } => {
                    domains.insert(var, (lo, hi));
                    continue;
                }
                ScanTask::Scan(term) => term,
            };
            let Some(t) = manager.get(term) else { continue };
            match &t.kind {
                // Descend into Implies -- the consequent typically holds the
                // constraint after guard filtering.
                TermKind::Implies(_guard, consequent) => {
                    stack.push(ScanTask::Scan(*consequent));
                }
                // And(Ge(x, L), Le(x, U)) -> domain for x
                // Nested elements are scanned for the same patterns.
                TermKind::And(args) => {
                    let mut lower: Option<(TermId, i64)> = None;
                    let mut upper: Option<(TermId, i64)> = None;
                    // Nested elements, in source order; collected first and
                    // pushed in reverse so they pop left to right.
                    let mut nested: Vec<TermId> = Vec::new();
                    for &a in args.iter() {
                        if let Some(at) = manager.get(a) {
                            match &at.kind {
                                TermKind::Ge(lhs, rhs) => {
                                    if let Some(rt) = manager.get(*rhs) {
                                        if let TermKind::IntConst(n) = &rt.kind {
                                            if let Some(v) = n.to_i64() {
                                                lower = Some((*lhs, v));
                                            }
                                        }
                                    }
                                    // Also check Ge(IntConst, x) -> upper bound
                                    if let Some(lt) = manager.get(*lhs) {
                                        if let TermKind::IntConst(n) = &lt.kind {
                                            if let Some(v) = n.to_i64() {
                                                upper = Some((*rhs, v));
                                            }
                                        }
                                    }
                                }
                                TermKind::Le(lhs, rhs) => {
                                    if let Some(rt) = manager.get(*rhs) {
                                        if let TermKind::IntConst(n) = &rt.kind {
                                            if let Some(v) = n.to_i64() {
                                                upper = Some((*lhs, v));
                                            }
                                        }
                                    }
                                    // Also check Le(IntConst, x) -> lower bound
                                    if let Some(lt) = manager.get(*lhs) {
                                        if let TermKind::IntConst(n) = &lt.kind {
                                            if let Some(v) = n.to_i64() {
                                                lower = Some((*rhs, v));
                                            }
                                        }
                                    }
                                }
                                _ => nested.push(a),
                            }
                        }
                    }
                    // Pushed first, so it runs after every nested scan below.
                    if let (Some((lx, lo)), Some((ux, hi))) = (lower, upper)
                        && lx == ux
                    {
                        stack.push(ScanTask::RecordDomain { var: lx, lo, hi });
                    }
                    stack.extend(nested.into_iter().rev().map(ScanTask::Scan));
                }
                // Not(Eq(x, y)) -> disequality pair
                TermKind::Not(inner) => {
                    if let Some(it) = manager.get(*inner) {
                        if let TermKind::Eq(lhs, rhs) = &it.kind {
                            diseq_pairs.push((*lhs, *rhs));
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// For a conjunction `And(Ge(x, L), Le(x, U))` on integer terms,
    /// add the clause `Eq(x, L) OR Eq(x, L+1) OR ... OR Eq(x, U)`.
    ///
    /// This forces the SAT solver to pick a concrete integer value for x,
    /// which is required for pigeonhole reasoning (the simplex over rationals
    /// cannot detect integer pigeonhole violations).
    pub(super) fn add_int_domain_clauses(&mut self, term: TermId, manager: &mut TermManager) {
        let Some(t) = manager.get(term).cloned() else {
            return;
        };
        if let TermKind::And(args) = &t.kind {
            // Look for Ge(x, IntConst(L)) / Le(IntConst(L), x) and
            //          Le(x, IntConst(U)) / Ge(IntConst(U), x) pairs.
            // deep_simplify may convert Ge(a,b) -> Le(b,a), so both forms
            // must be recognized.
            let mut lower: Option<(TermId, i64)> = None;
            let mut upper: Option<(TermId, i64)> = None;
            for &a in args.iter() {
                if let Some(at) = manager.get(a).cloned() {
                    match &at.kind {
                        // Ge(x, IntConst(L)) -> lower bound L for x
                        TermKind::Ge(lhs, rhs) => {
                            if let Some(rt) = manager.get(*rhs) {
                                if let TermKind::IntConst(n) = &rt.kind {
                                    if let Some(v) = n.to_i64() {
                                        lower = Some((*lhs, v));
                                    }
                                }
                            }
                            // Ge(IntConst(U), x) -> upper bound U for x
                            if let Some(lt) = manager.get(*lhs) {
                                if let TermKind::IntConst(n) = &lt.kind {
                                    if let Some(v) = n.to_i64() {
                                        upper = Some((*rhs, v));
                                    }
                                }
                            }
                        }
                        TermKind::Le(lhs, rhs) => {
                            // Le(x, IntConst(U)) -> upper bound U for x
                            if let Some(rt) = manager.get(*rhs) {
                                if let TermKind::IntConst(n) = &rt.kind {
                                    if let Some(v) = n.to_i64() {
                                        upper = Some((*lhs, v));
                                    }
                                }
                            }
                            // Le(IntConst(L), x) -> lower bound L for x
                            if let Some(lt) = manager.get(*lhs) {
                                if let TermKind::IntConst(n) = &lt.kind {
                                    if let Some(v) = n.to_i64() {
                                        lower = Some((*rhs, v));
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            if let (Some((lx, lo)), Some((ux, hi))) = (lower, upper) {
                if lx == ux && hi >= lo && (hi - lo) <= 10 {
                    // Add: Eq(x, lo) OR Eq(x, lo+1) OR ... OR Eq(x, hi)
                    let mut domain_lits = Vec::new();
                    for v in lo..=hi {
                        let val = manager.mk_int(BigInt::from(v));
                        let eq = manager.mk_eq(lx, val);
                        let lit = self.encode(eq, manager);
                        domain_lits.push(lit);
                    }
                    if !domain_lits.is_empty() {
                        self.sat.add_clause(domain_lits);
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod s8_iterative_tests;
