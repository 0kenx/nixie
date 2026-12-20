//! Gate congruence with rewriting (the clausal congruence closure of
//! Biere, Fazekas, Fleury and Froleyks, SAT 2024).
//!
//! A *gate* is an output defined by its inputs: `o ↔ a ∧ b`, `o ↔ a ⊕ b`,
//! `o ↔ c ? t : e`.  Two gates with the same inputs have the same output.
//! This file finds the gates in the clause set ([`Solver::detect_gates`])
//! and runs the closure of `congruence/closure.rs` over them
//! ([`Solver::run_gate_congruence`]), which rewrites every gate as classes
//! merge and literals get fixed, and so derives both the equivalences the
//! former pass found (it unioned the outputs of gates that already agreed)
//! and the units it never found.
//!
//! What becomes of the closure's output depends on the tracer:
//!
//! * without one, the equivalences become edges of the binary implication
//!   graph, for the SCC fold that follows in the equivalence round, and the
//!   units become level-0 assignments;
//! * under a DRAT tracer, each fact is logged as a lemma and the fold does
//!   not run.  Every AND and ITE fact is RUP on the clauses before it; an
//!   XOR fact needs its gate's clauses lifted through the current
//!   equivalences first (and a congruence four link clauses), which is why
//!   the engine asks the host for them.  Under an LRAT tracer the closure
//!   does not run: its lemmas would need RUP chains.
//!
//! The module also holds the ternary-by-binary self-subsuming-resolution
//! pass that completes AND patterns before the scan.

use super::*;
use crate::literal::LBool;
use crate::prelude::*;
use smallvec::{SmallVec, smallvec};

mod closure;
#[cfg(test)]
mod tests;

use closure::{Closure, GateDef, Host, Tag, Why};

/// The widest AND the scan looks for: one long clause and one binary per
/// input, so the scan is quadratic in the width.
const MAX_AND_ARITY: usize = 64;
/// The widest parity class the scan reads as XOR gates.
const MAX_XOR_ARITY: usize = 5;

impl Solver {
    /// The gates the live clauses entail, each once.
    fn detect_gates(&self) -> Vec<GateDef> {
        let mut gates: Vec<GateDef> = Vec::new();
        let mut seen: FxHashSet<(u8, u32, Vec<u32>)> = FxHashSet::default();
        let mut seen_ite: FxHashSet<[u32; 4]> = FxHashSet::default();

        // ----- AND of any arity: a clause `(¬i1 ∨ … ∨ ¬ik ∨ o)` with the
        // binaries `o → i1 … o → ik`.  A ternary clause is the two-input case;
        // the binaries are read from the implication graph, which the SSR pass
        // has just completed.  The clause snapshot also feeds the XOR scan.
        let mut wide: Vec<SmallVec<[Lit; 8]>> = Vec::new();
        let mut parity_input: Vec<(Vec<Lit>, ClauseId)> = Vec::new();
        for (cid, c) in self.clauses.iter_views() {
            let lits = c.lits;
            if lits.len() < 3 || lits.len() > MAX_AND_ARITY {
                continue;
            }
            if !c.learned && lits.len() <= MAX_XOR_ARITY {
                parity_input.push((lits.to_vec(), cid));
            }
            for (i, &o) in lits.iter().enumerate() {
                // An output of a gate with `k - 1` inputs implies each of
                // them: fewer outgoing implications than that, and the
                // `k - 1` lookups below cannot all succeed.  One count
                // against a quadratic scan, on every wide clause.
                if self.binary_graph.get(o).len() < lits.len() - 1 {
                    continue;
                }
                if lits
                    .iter()
                    .enumerate()
                    .any(|(j, &l)| j != i && l.var() == o.var())
                {
                    continue;
                }
                let inputs: SmallVec<[Lit; 8]> = lits
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i)
                    .map(|(_, &l)| l.negate())
                    .collect();
                if !inputs.iter().all(|&a| self.has_binary_implication(o, a)) {
                    continue;
                }
                let mut codes: Vec<u32> = inputs.iter().map(|l| l.code()).collect();
                codes.sort_unstable();
                if seen.insert((Tag::And as u8, o.code(), codes)) {
                    let rhs: SmallVec<[Lit; 4]> = inputs.iter().copied().collect();
                    gates.push(GateDef {
                        tag: Tag::And,
                        lhs: o,
                        rhs,
                    });
                }
            }
            if lits.len() == 3 {
                wide.push(lits.iter().copied().collect());
            }
        }

        // ----- XOR: a parity class, `2^(k-1)` clauses over one variable set
        // with one negation parity, is `⊕ vars = rhs`.  Each variable of the
        // class is the output of one gate: `v ⊕ rest = rhs`.
        let detector = crate::xor::XorDetector::new(3, MAX_XOR_ARITY);
        for xc in detector.detect_xor(&parity_input) {
            for (i, &v) in xc.vars.iter().enumerate() {
                let rest: SmallVec<[Lit; 4]> = xc
                    .vars
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i)
                    .map(|(_, &w)| Lit::pos(w))
                    .collect();
                // `v = rhs ⊕ rest`: a true right-hand side negates the output.
                let lhs = if xc.rhs { Lit::neg(v) } else { Lit::pos(v) };
                let mut codes: Vec<u32> = rest.iter().map(|l| l.code()).collect();
                codes.sort_unstable();
                if seen.insert((Tag::Xor as u8, lhs.code(), codes)) {
                    gates.push(GateDef {
                        tag: Tag::Xor,
                        lhs,
                        rhs: rest,
                    });
                }
            }
        }

        // ----- ITE: `o ↔ (c ? t : e)` needs four ternary clauses.  With the
        // base clause `C = (o ∨ ¬c ∨ ¬t)`, the others are
        //   `A = (¬o ∨ ¬c ∨ t)`, `B = (¬o ∨ c ∨ e)`, `D = (o ∨ c ∨ ¬e)`.
        // Every clause containing both `o` and `c` is a candidate `D`; its
        // third literal is `¬e`, and `B` verifies `e`.  The output is taken
        // positive: every definition has a presentation with a positive
        // output, and the closure reads the complement through its key.
        if !wide.is_empty() {
            let mut ternary: Vec<SmallVec<[Lit; 3]>> = Vec::new();
            for l in &wide {
                if l.iter()
                    .all(|a| l.iter().filter(|b| a.var() == b.var()).count() == 1)
                {
                    ternary.push(SmallVec::from_slice(l));
                }
            }
            let mut ternary_set: FxHashSet<[u32; 3]> = FxHashSet::default();
            for lits in &ternary {
                let mut c = [lits[0].code(), lits[1].code(), lits[2].code()];
                c.sort_unstable();
                ternary_set.insert(c);
            }
            let has_ternary = |a: Lit, b: Lit, c: Lit| {
                let mut k = [a.code(), b.code(), c.code()];
                k.sort_unstable();
                ternary_set.contains(&k)
            };
            // Literal code -> the ternary clauses containing it.
            let num_lits = 2 * self.num_vars.max(1);
            let mut counts = vec![0u32; num_lits];
            for lits in &ternary {
                for &l in lits.iter() {
                    counts[l.code() as usize] += 1;
                }
            }
            let mut offsets = vec![0u32; num_lits + 1];
            for i in 0..num_lits {
                offsets[i + 1] = offsets[i] + counts[i];
            }
            let mut entries = vec![0u32; offsets[num_lits] as usize];
            let mut fill = offsets.clone();
            for (ti, lits) in ternary.iter().enumerate() {
                for &l in lits.iter() {
                    let c = l.code() as usize;
                    entries[fill[c] as usize] = ti as u32;
                    fill[c] += 1;
                }
            }
            let clauses_with = |l: Lit| -> &[u32] {
                let s = l.code() as usize;
                &entries[offsets[s] as usize..offsets[s + 1] as usize]
            };

            for lits in &ternary {
                for oi in 0..3 {
                    let o = lits[oi];
                    if !o.is_pos() {
                        continue;
                    }
                    for ci in 0..3 {
                        if ci == oi {
                            continue;
                        }
                        let not_cond = lits[ci];
                        let cond = not_cond.negate();
                        let then_lit = lits[3 - oi - ci].negate();
                        if cond.var() == o.var()
                            || then_lit.var() == o.var()
                            || cond.var() == then_lit.var()
                        {
                            continue;
                        }
                        // `A` must exist.
                        if !has_ternary(o.negate(), not_cond, then_lit) {
                            continue;
                        }
                        // Candidates for `D`: the clauses with both `o` and
                        // `cond`; walk the shorter side.
                        let (outer, probe) = {
                            let a = clauses_with(o);
                            let b = clauses_with(cond);
                            if a.len() <= b.len() {
                                (a, cond)
                            } else {
                                (b, o)
                            }
                        };
                        for &ti in outer {
                            let d = &ternary[ti as usize];
                            if !d.contains(&probe) {
                                continue;
                            }
                            let Some(&not_e) = d.iter().find(|&&l| l != o && l != cond) else {
                                continue;
                            };
                            let e = not_e.negate();
                            if e == then_lit.negate() {
                                continue; // the XOR shape
                            }
                            if e.var() == o.var() || e.var() == cond.var() {
                                continue;
                            }
                            if !has_ternary(o.negate(), cond, e) {
                                continue;
                            }
                            let mut key = [o.code(), cond.code(), then_lit.code(), e.code()];
                            key[1..].sort_unstable();
                            if seen_ite.insert(key) {
                                gates.push(GateDef {
                                    tag: Tag::Ite,
                                    lhs: o,
                                    rhs: smallvec![cond, then_lit, e],
                                });
                            }
                        }
                    }
                }
            }
        }
        gates
    }

    /// Gate count for the diagnostic accessor.
    pub(super) fn detect_gate_count(&self) -> usize {
        self.detect_gates().len()
    }
}

/// The solver side of the closure.
struct SolverHost<'a> {
    solver: &'a mut Solver,
    /// Trace the closure's merges and units (`RUST_LOG` at `trace`).
    trace: bool,
    /// Where the last `fresh_units` stopped on the trail.
    mark: usize,
    /// A DRAT tracer is attached (never an LRAT one: the caller checks).
    proof: bool,
    /// The equivalences, held back until the closure is over: they become
    /// sentinel edges of the binary implication graph, which no clause backs,
    /// and the solver propagates through that graph – so nothing may
    /// propagate between their addition and the fold's rebuild.
    pending: Vec<(Lit, Lit)>,
}

impl Solver {
    /// Find the gates and run the congruence closure with rewriting.
    ///
    /// Units are assigned at decision level 0 and propagated as they are
    /// found; a conflict sets `trivially_unsat` (and logs the empty clause
    /// under a tracer).  Equivalences go to the binary implication graph for
    /// the SCC fold, or, under a DRAT tracer, become two lemma clauses each.
    pub(super) fn run_gate_congruence(&mut self) {
        if self.num_vars == 0 || self.trivially_unsat {
            return;
        }
        let gates = self.detect_gates();
        let proof = self.proof.is_some() && !self.lrat;
        #[cfg(feature = "std")]
        if tracing::enabled!(target: "nixie_sat::solver::congruence", tracing::Level::DEBUG) {
            let (mut a, mut x, mut i) = (0, 0, 0);
            for g in &gates {
                match g.tag {
                    Tag::And => a += 1,
                    Tag::Xor => x += 1,
                    Tag::Ite => i += 1,
                }
            }
            tracing::debug!(
                target: "nixie_sat::solver::congruence",
                "gate_congruence: gates={and} (and={a} xor={x} ite={i})",
                and = gates.len()
            );
        }
        if gates.is_empty() {
            return;
        }
        #[cfg(feature = "std")]
        let trace =
            tracing::enabled!(target: "nixie_sat::solver::congruence", tracing::Level::TRACE);
        #[cfg(not(feature = "std"))]
        let trace = false;
        let mut host = SolverHost {
            solver: self,
            trace,
            mark: 0,
            proof,
            pending: Vec::new(),
        };
        let mut closure = Closure::new(host.solver.num_vars);
        for g in &gates {
            closure.add_gate(g);
        }
        // Step 0: the equivalences two binary clauses state outright.
        let mut pairs: Vec<(Lit, Lit)> = Vec::new();
        for cid in host.solver.clauses.iter_ids() {
            let Some(c) = host.solver.clauses.get(cid) else {
                continue;
            };
            if c.lits.len() != 2 {
                continue;
            }
            // The clause is `(¬x ∨ b)`, `x → b`, with `x = ¬lits[0]`; with
            // `(¬b ∨ x)`, `b → x`, present too: `x ≡ b`.
            let (x, b) = (c.lits[0].negate(), c.lits[1]);
            if x.var() != b.var() && host.solver.has_binary_implication(b, x) {
                pairs.push((x, b));
            }
        }
        for (a, b) in pairs {
            closure.merge(&mut host, a, b, Why::BinaryClause);
        }
        closure.run(&mut host);
        let stats = closure.stats;
        {
            let sentinel = ClauseId::new(u32::MAX);
            let pending = core::mem::take(&mut host.pending);
            for (a, b) in pending {
                host.solver.binary_graph.add(a, b, sentinel);
                host.solver.binary_graph.add(b, a, sentinel);
                host.solver
                    .binary_graph
                    .add(a.negate(), b.negate(), sentinel);
                host.solver
                    .binary_graph
                    .add(b.negate(), a.negate(), sentinel);
            }
        }
        #[cfg(feature = "std")]
        #[cfg(feature = "std")]
        if let Some(mark) = crate::diagnostics::diag().gate_closure_proof_mark
            && tracing::enabled!(target: "nixie_sat::solver::congruence", tracing::Level::DEBUG)
        {
            // Where the closure's part of the DRAT proof ends: a checker run
            // on the file up to this byte verifies exactly its lemmas.
            host.solver.flush_proof();
            let size = std::fs::metadata(mark).map(|m| m.len()).unwrap_or(0);
            tracing::debug!(
                target: "nixie_sat::solver::congruence",
                "gate_congruence: the DRAT proof written so far ends at byte {size}"
            );
        }
        host.solver.stats.congruence_merges += stats.merges as u64;
        host.solver.stats.congruence_units += stats.units as u64;
        host.solver.stats.congruence_clauses += stats.clauses as u64;
        #[cfg(feature = "std")]
        if tracing::enabled!(target: "nixie_sat::solver::congruence", tracing::Level::DEBUG) {
            tracing::debug!(
                target: "nixie_sat::solver::congruence",
                "gate_congruence: proof={} steps={} merges={} units={} clauses={} conversions={} by_merges={:?} by_units={:?}",
                proof, stats.steps, stats.merges, stats.units, stats.clauses, stats.conversions, stats.merges_by, stats.units_by
            );
        }
        #[cfg(feature = "std")]
        if let Some(path) = crate::diagnostics::diag().dump_gate_classes {
            use std::fmt::Write as _;
            let mut out = String::new();
            let _ = writeln!(
                out,
                "closure merges={} units={} clauses={} steps={} by_merges={:?} by_units={:?}",
                stats.merges,
                stats.units,
                stats.clauses,
                stats.steps,
                stats.merges_by,
                stats.units_by
            );
            let prev = std::fs::read_to_string(path).unwrap_or_default();
            let _ = std::fs::write(path, format!("{prev}{out}"));
        }
    }

    /// One lemma clause for the closure: logged, added as a learned clause
    /// and watched.  Literals false at level 0 are dropped, so a clause that
    /// became unit assigns its literal.
    fn congruence_clause(&mut self, lits: &[Lit], why: Why) -> bool {
        let lits: SmallVec<[Lit; 4]> = lits
            .iter()
            .copied()
            .filter(|&l| self.trail.lit_value(l) != LBool::False)
            .collect();
        let Some((&first, _)) = lits.split_first() else {
            self.trivially_unsat = true;
            self.drat_emit_empty(None);
            return false;
        };
        if self.trail.lit_value(first) == LBool::True {
            return true;
        }
        let mut lits = lits;
        // Every repeated literal, not only the adjacent ones.  An XOR whose
        // output is among its inputs lifts to clauses that name the output's
        // literal twice with another literal between them (`(¬o ∨ a ∨ ¬o)`
        // when the negated output is an input); the adjacent-only `dedup`
        // kept those, and a learned clause with a repeated literal broke the
        // clause-database invariant (#226).
        let mut distinct: SmallVec<[Lit; 4]> = SmallVec::new();
        for l in lits.drain(..) {
            if !distinct.contains(&l) {
                distinct.push(l);
            }
        }
        lits = distinct;
        if lits.iter().any(|&l| lits.contains(&l.negate())) {
            return true;
        }
        match lits.len() {
            1 => return self.congruence_assign(lits[0], why),
            2 => {
                if lits[0] == lits[1].negate() {
                    return true;
                }
                if self.has_binary_implication(lits[0].negate(), lits[1]) {
                    return true;
                }
            }
            _ => {}
        }
        #[cfg(feature = "std")]
        #[cfg(feature = "std")]
        if tracing::enabled!(target: "nixie_sat::solver::congruence", tracing::Level::TRACE) {
            tracing::trace!(
                target: "nixie_sat::solver::congruence",
                "gate_congruence: lemma {lits:?} {why:?}"
            );
        }
        let proof_id = self.inprocessing_lemma_line(&lits);
        if lits.len() == 2 {
            // The learned-binary shape of the SSR pass: protected from
            // transitive reduction, never reduced away.
            self.mark_subsume_lits(lits.iter());
            let id = self.clauses.add_learned(lits.iter().copied());
            self.proof_set_clause_id(id, proof_id);
            let lbd = self.compute_lbd(&lits);
            self.clauses.set_lbd(id, lbd);
            self.debug_check_learned_clause_lbd(id);
            self.attach_watchers(id, lits[0], lits[1]);
            self.inproc.clause_hyper.resize(id.index() + 1, false);
            self.inproc.clause_hyper[id.index()] = true;
            self.stats.binary_clauses += 1;
        } else {
            let id = self.clauses.add_learned(lits.iter().copied());
            self.proof_set_clause_id(id, proof_id);
            let lbd = self.compute_lbd(&lits);
            self.clauses.set_lbd(id, lbd);
            self.clauses.assign_tier_from_lbd(id);
            self.debug_check_learned_clause_lbd(id);
            self.attach_watchers(id, lits[0], lits[1]);
        }
        self.stats.learned_clauses += 1;
        if self.propagate().is_some() {
            self.trivially_unsat = true;
            self.drat_emit_empty(None);
            return false;
        }
        true
    }

    /// One DRAT line for a clause an inprocessing pass adds (the closure's
    /// lemmas, the SSR resolvents, the hyper binaries), and the id it was
    /// logged under: the caller binds that id to the clause it stores, so a
    /// clause in the database is never one the proof has not been told of
    /// (#226).  No line and `0` under an LRAT tracer, whose hints the callers
    /// of this do not build.
    pub(super) fn inprocessing_lemma_line(&mut self, lits: &[Lit]) -> i64 {
        if self.proof.is_some() && !self.lrat {
            let id = self.proof_next_id();
            let dimacs: SmallVec<[i32; 4]> = lits.iter().map(|l| l.to_dimacs()).collect();
            if let Some(proof) = &mut self.proof {
                proof.add_derived_clause(id, false, &dimacs, &[]);
            }
            id
        } else {
            0
        }
    }

    /// A unit of the closure: logged under a tracer, assigned at level 0
    /// and propagated.  `false` when the formula is refuted.
    fn congruence_assign(&mut self, lit: Lit, _why: Why) -> bool {
        match self.trail.lit_value(lit) {
            LBool::True => return true,
            LBool::False => {
                // The unit is entailed and its negation holds: the empty
                // clause is RUP once the unit is on record.
                if self.proof.is_some() && !self.lrat {
                    let id = self.proof_next_id();
                    self.proof_set_unit_id(lit.to_dimacs(), id);
                    if let Some(proof) = &mut self.proof {
                        proof.add_derived_unit_clause(id, lit.to_dimacs(), &[]);
                    }
                }
                self.trivially_unsat = true;
                self.drat_emit_empty(None);
                return false;
            }
            LBool::Undef => {}
        }
        if self.proof.is_some() && !self.lrat {
            let id = self.proof_next_id();
            self.proof_set_unit_id(lit.to_dimacs(), id);
            if let Some(proof) = &mut self.proof {
                proof.add_derived_unit_clause(id, lit.to_dimacs(), &[]);
            }
        }
        self.trail.assign_decision(lit);
        if self.propagate().is_some() {
            self.trivially_unsat = true;
            self.drat_emit_empty(None);
            return false;
        }
        true
    }
}

impl<'a> Host for SolverHost<'a> {
    fn value(&mut self, lit: Lit) -> LBool {
        self.solver.trail.lit_value(lit)
    }

    fn assign(&mut self, lit: Lit, why: Why) -> bool {
        #[cfg(feature = "std")]
        if self.trace {
            tracing::trace!(
                target: "nixie_sat::solver::congruence",
                "gate_congruence: assign {lit:?} {why:?}"
            );
        }
        self.solver.congruence_assign(lit, why)
    }

    fn fresh_units(&mut self, out: &mut Vec<Lit>) {
        let trail = self.solver.trail.assignments();
        let mark = self.mark.min(trail.len());
        out.extend_from_slice(&trail[mark..]);
        self.mark = trail.len();
    }

    fn add_clause(&mut self, lits: &[Lit], why: Why) {
        if self.solver.trivially_unsat {
            return;
        }
        self.solver.congruence_clause(lits, why);
    }

    fn merge(&mut self, a: Lit, b: Lit, why: Why) {
        #[cfg(feature = "std")]
        if self.trace {
            tracing::trace!(
                target: "nixie_sat::solver::congruence",
                "gate_congruence: merge {a:?} = {b:?} {why:?}"
            );
        }
        if self.proof {
            if self.solver.congruence_clause(&[a.negate(), b], why) {
                self.solver.congruence_clause(&[a, b.negate()], why);
            }
            return;
        }
        // An edge of the binary implication graph, for the SCC fold – once
        // the closure is over (see `pending`).
        self.pending.push((a, b));
    }

    fn wants_proof_clauses(&self) -> bool {
        self.proof
    }

    fn conflict(&mut self) {
        if !self.solver.trivially_unsat {
            self.solver.trivially_unsat = true;
            self.solver.drat_emit_empty(None);
        }
    }
}

/// Whether the ternary×binary self-subsuming-resolution cascade runs inside
/// ELS rounds (kissat `congruencebinaries`; study 2026-09-18-ssr-binaries):
/// [`crate::knobs::SatKnobs::ssr_binaries`], on by default since the
/// 2026-09-21 par-2 flip (par-2 0.642 on the standing corpus – WS 0.20x,
/// frb 0.55x wall vs Carry's +1.4 s absolute; see
/// `agent/memory/studies/2026-09-21-gate-subsumption-class-units.md`).
impl Solver {
    /// kissat `extract_binaries` (congruence.c): one bounded pass of
    /// self-subsuming resolution of irredundant ternary clauses against the
    /// binary set, adding each resolvent as a learned binary clause:
    /// `(a ∨ b ∨ c) ∧ (¬a ∨ b) ⊢ (b ∨ c)`.  The new binaries strengthen the
    /// implication view (and are what completes partial AND-gate patterns
    /// `o ↔ a ∧ b`, whose detection needs `o→a` and `o→b`) – on
    /// `bv_ILA_Piccolo` kissat extracts only ~312 of them in round 1, yet
    /// they unlock the whole congruence cascade (knockout: 790 k vs 9.5 k
    /// conflicts).  Resolvents carry the `clause_hyper` provenance flag so
    /// transitive reduction does not retire consequences that live clauses
    /// re-derive (the same protection hyper-binaries get).  Sound: every
    /// addition is a resolution consequence of two live clauses (RUP via
    /// its parents).  Returns the number of binaries added.
    pub(super) fn extract_binary_resolvents(&mut self) -> usize {
        // Snapshot irredundant ternaries first: the loop below mutates the
        // clause database (additions), and the binary lookups go through
        // the BIG, whose attach-time registration keeps it current.
        let mut work: Vec<[Lit; 3]> = Vec::new();
        for (_cid, c) in self.clauses.iter_views() {
            if c.learned || c.lits.len() != 3 {
                continue;
            }
            // Level-0-assigned vars: the clause is satisfied or simplifiable
            // by the ordinary passes; skip (kissat checks `values[lit]`).
            if c.lits.iter().any(|&l| self.trail.is_assigned(l.var())) {
                continue;
            }
            work.push([c.lits[0], c.lits[1], c.lits[2]]);
        }
        let mut added = 0usize;
        for [a, b, c] in work {
            // (¬a∨b) present ⇒ resolve a away, resolvent (b∨c); etc. The
            // binary clause (¬x ∨ y) is the BIG edge x→y.
            let (l, k) = if self.has_binary_implication(a, b) || self.has_binary_implication(a, c) {
                (b, c)
            } else if self.has_binary_implication(b, a) || self.has_binary_implication(b, c) {
                (a, c)
            } else if self.has_binary_implication(c, a) || self.has_binary_implication(c, b) {
                (a, b)
            } else {
                continue;
            };
            if l == k.negate() {
                continue; // tautological resolvent
            }
            // Already present?  (l ∨ k) is the BIG edge ¬l→k.
            if self.has_binary_implication(l.negate(), k) {
                continue;
            }
            // A resolution consequence of two live clauses: RUP on its
            // parents, so one line is a complete DRAT proof of it.
            let proof_id = self.inprocessing_lemma_line(&[l, k]);
            self.mark_subsume_lits([l, k].iter());
            let id = self.clauses.add_learned([l, k]);
            self.proof_set_clause_id(id, proof_id);
            let lbd = self.compute_lbd(&[l, k]);
            self.clauses.set_lbd(id, lbd);
            self.debug_check_learned_clause_lbd(id);
            // BIG registration happens inside `attach_watchers` for binaries;
            // the hyper flag exempts the resolvent from transitive reduction
            // (it is a consequence of the ternary + subsumer binary).
            self.attach_watchers(id, l, k);
            self.inproc.clause_hyper.resize(id.index() + 1, false);
            self.inproc.clause_hyper[id.index()] = true;
            added += 1;
        }
        added
    }
}
