//! Transitive reduction of the binary implication graph – a port of CaDiCaL
//! `transred.cpp`.
//!
//! A binary clause `(¬src ∨ dst)` is **transitively redundant** when the
//! implication `src → dst` also holds along a different path through the
//! binary implication graph; the clause can then be retired. This is the
//! documented amortizer for hyper-binary resolution, which otherwise
//! "has the risk to produce too many hyper binary resolvents" (cadical's
//! own words) – the most probable missing piece behind this repo's
//! full-inprocessing-stack-as-default rejections.
//!
//! # Soundness rules (each from cadical's source or the inprocessing-rules
//! paper it cites)
//!
//! * **Original candidates use original-only paths.** An irredundant
//!   (original) binary may only be proven transitive through *other
//!   irredundant* binaries: a path through a learned clause justifies
//!   deletion only while that learned clause lives, and learned clauses
//!   are removed by database reduction – deleting an original on such a
//!   transient justification under-constrains the formula (the same class
//!   as the subsume-promotion bugs fixed earlier: the subsumer of an
//!   original must carry the obligation permanently).
//! * **The candidate's own edge is excluded** from the alternative-path
//!   search (`if (d == c) continue`).
//! * **Hyper-derived binaries are not candidates**: they arrive in bulk,
//!   are mostly reduced away, and were non-transitive at creation.
//! * **Failed literals**: if the BFS from `src` reaches both `x` and `¬x`,
//!   `src` is failed – `¬src` is forced as a level-0 unit (and the scan
//!   re-propagates).
//! * Retirements go through [`Solver::retire_clause`] (BIG-edge purge +
//!   live-reason re-pointing), per the deleted-reason hygiene rules.
//!
//! Scheduling: cadical runs transred inside `inprobe` on an
//! effort-per-mille-of-search-ticks budget with a per-clause `transred`
//! checked-flag (reset wholesale once every candidate has been examined);
//! this port runs one budgeted round per `inprocess()` invocation.

use super::*;

/// cadical `transredeffort` (per-mille of search ticks as the budget).
const TRANSRED_EFFORT_PERMILLE: u64 = 100;
/// cadical `transredmineff` / `transredmaxeff`.
const TRANSRED_MIN_EFFORT: u64 = 1_000_000;
const TRANSRED_MAX_EFFORT: u64 = 1_000_000_000;

impl Solver {
    /// One transitive-reduction round. Returns `(removed, failed)`.
    pub(super) fn transred_round(&mut self) -> (usize, usize) {
        if self.trail.decision_level() != 0 || self.trivially_unsat || self.lrat {
            return (0, 0);
        }
        if self.propagate().is_some() {
            self.trivially_unsat = true;
            return (0, 0);
        }

        let ticks = self.restarts.ticks_focused + self.restarts.ticks_stable;
        // Effort-scheduled rounds (2026-09-07): cadical's window form –
        // `transredeffort` (100‰) of the search work since the last round,
        // in this round's step budget, instead of the cumulative-tick form.
        let budget = if self.inproc.inproc_budgets.window > 0 {
            self.inproc.inproc_budgets.transred_steps
        } else {
            (ticks.saturating_mul(TRANSRED_EFFORT_PERMILLE) / 1000)
                .clamp(TRANSRED_MIN_EFFORT, TRANSRED_MAX_EFFORT)
        };
        let mut steps: u64 = 0;

        // Candidate list: live, non-hyper, unchecked binaries whose literals
        // are still unassigned at level 0.
        let n = self.clauses.num_slots();
        self.inproc.clause_transred_checked.resize(n, false);
        self.inproc.clause_hyper.resize(n, false);
        let mut candidates: Vec<ClauseId> = Vec::new();
        let mut any_unchecked = false;
        for idx in 0..n {
            let id = ClauseId::new(idx as u32);
            let Some(c) = self.clauses.get(id) else {
                continue;
            };
            if c.deleted || c.lits.len() != 2 {
                continue;
            }
            any_unchecked |= !self.inproc.clause_transred_checked[idx];
            if self.inproc.clause_transred_checked[idx] || self.inproc.clause_hyper[idx] {
                continue;
            }
            candidates.push(id);
        }
        if !any_unchecked {
            // Every binary has been checked: reset wholesale (cadical's
            // rescheduling sweep) so future rounds re-examine.
            self.inproc.clause_transred_checked.fill(false);
            candidates.clear();
            for idx in 0..n {
                let id = ClauseId::new(idx as u32);
                let Some(c) = self.clauses.get(id) else {
                    continue;
                };
                if !c.deleted && c.lits.len() == 2 && !self.inproc.clause_hyper[idx] {
                    self.inproc.clause_transred_checked[idx] = false;
                    candidates.push(id);
                }
            }
        }

        let num_lits = 2 * self.num_vars.max(1);
        // Signed marks: +1 = reachable from src, -1 = its negation is.
        let mut mark: Vec<i8> = vec![0; num_lits];
        let mut work: Vec<u32> = Vec::new();
        let (mut removed, mut failed) = (0usize, 0usize);

        'cand: for id in candidates {
            if self.trivially_unsat || steps >= budget {
                break;
            }
            // Re-validate under the current state (units forced this round,
            // clauses retired this round).
            let Some(c) = self
                .clauses
                .get(id)
                .filter(|c| !c.deleted && c.lits.len() == 2)
            else {
                continue;
            };
            let idx = id.index();
            self.inproc.clause_transred_checked[idx] = true;
            let (a, b) = (c.lits[0], c.lits[1]);
            let learned = c.learned;
            // Candidate edge: src → dst (clause (¬src ∨ dst) ≡ (a ∨ b) with
            // src = ¬a, dst = b). Skip if either endpoint is assigned.
            if self.trail.is_assigned(a.var()) || self.trail.is_assigned(b.var()) {
                continue;
            }
            // Two searches prove transitivity of the edge src→dst:
            // forward from `src`, or mirrored from `¬dst` (paths in the
            // BIG respect negation symmetry). Start the BFS from whichever
            // frontier is smaller (cadical's direction heuristic).
            let (fwd, mir) = (
                Lit::from_code(a.negate().code()),
                Lit::from_code(b.negate().code()),
            );
            let (src, dst) = if self.binary_graph.get(mir).len() < self.binary_graph.get(fwd).len()
            {
                (mir, a)
            } else {
                (fwd, b)
            };

            mark[src.code() as usize] = 1;
            work.clear();
            work.push(src.code());
            let mut transitive = false;
            let mut failed_lit: Option<u32> = None;
            let mut j = 0usize;
            while !transitive && failed_lit.is_none() && j < work.len() && steps < budget {
                let lit_code = work[j];
                j += 1;
                let lit = Lit::from_code(lit_code);
                let edges: SmallVec<[(Lit, ClauseId); 8]> =
                    self.binary_graph.get(lit).iter().copied().collect();
                for (other, cid) in edges {
                    steps += 1;
                    if cid == id {
                        continue; // the candidate's own edge
                    }
                    let Some(d) = self.clauses.get(cid) else {
                        continue;
                    };
                    if d.deleted {
                        continue; // stale edge (defensive; purged on retire)
                    }
                    if !learned && d.learned {
                        continue; // original-only paths for original candidates
                    }
                    let oc = other.code() as usize;
                    if other == dst {
                        transitive = true;
                        break;
                    }
                    match mark[oc] {
                        1 => continue, // already reachable
                        -1 => {
                            // both `other` and `¬other` reachable from src:
                            // src is a failed literal.
                            failed_lit = Some(src.code());
                            break;
                        }
                        _ => {
                            mark[oc] = 1;
                            mark[other.negate().code() as usize] = -1;
                            work.push(oc as u32);
                        }
                    }
                }
            }
            // Unmark (both the reached literals and their negations).
            for &wc in &work {
                mark[wc as usize] = 0;
                mark[(wc ^ 1) as usize] = 0;
            }
            work.clear();

            if transitive {
                self.retire_clause(id);
                self.stats.deleted_clauses += 1;
                removed += 1;
                continue 'cand;
            }
            if let Some(fc) = failed_lit {
                let flit = Lit::from_code(fc);
                failed += 1;
                self.force_level0(flit.negate());
                if self.trivially_unsat {
                    return (removed, failed);
                }
                if self.propagate().is_some() {
                    self.trivially_unsat = true;
                    return (removed, failed);
                }
            }
        }

        (removed, failed)
    }
}

#[cfg(test)]
mod tests;
