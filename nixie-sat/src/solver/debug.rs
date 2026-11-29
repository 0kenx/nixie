//! `Solver`: the debug half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl Solver {
    /// Theory-aware decision hint: bump the activity of these variables so
    /// the branching heuristic prefers deciding them early.  Mirrors the
    /// per-conflict bump in conflict.rs so it works under every strategy.
    #[cfg(feature = "std")]
    pub(crate) fn debug_dump_watches_conflict(&self, path: String) {
        use std::fmt::Write as _;
        let mut out = String::new();
        for code in 0..self.num_vars * 2 {
            let lit = Lit::from_code(code as u32);
            let entries: Vec<String> = self
                .watches
                .get(lit)
                .iter()
                .map(|w| format!("{}:{}", w.r.byte_offset(), w.blocker.code()))
                .collect();
            if entries.is_empty() {
                continue;
            }
            let _ = writeln!(out, "{code}: {}", entries.join(" "));
        }
        let _ = std::fs::write(path, out);
    }

    /// Iterate live clause ids (env-gated CNF-dump tooling).
    pub fn debug_clause_ids(&self) -> impl Iterator<Item = crate::clause::ClauseId> + '_ {
        self.clauses.iter_ids()
    }

    /// The literals of a live clause (env-gated CNF-dump tooling).
    pub fn debug_clause_lits(
        &self,
        cid: crate::clause::ClauseId,
    ) -> Option<&[crate::literal::Lit]> {
        self.clauses.get(cid).map(|v| v.lits)
    }

    /// Write the current formula as DIMACS – the env-gated blast-vs-search
    /// split tool (`NIXIE_DUMP_CNF`; see
    /// `agent/memory/handoffs/2026-09-09-bv-false-sat.md`).
    #[cfg(feature = "std")]
    pub fn debug_dump_cnf(&self, path: &str) {
        use std::fmt::Write as _;
        let mut out = String::new();
        let mut n_clauses = 0usize;
        let mut body = String::new();
        // Level-0 trail assignments as units (the solver's committed view).
        let assignments: Vec<_> = self.trail.assignments().to_vec();
        for &lit in &assignments {
            let d = if lit.code() & 1 == 0 {
                (lit.var().index() as i32) + 1
            } else {
                -((lit.var().index() as i32) + 1)
            };
            let _ = writeln!(body, "{d} 0");
            n_clauses += 1;
        }
        for cid in self.clauses.iter_ids() {
            let Some(view) = self.clauses.get(cid) else {
                continue;
            };
            if view.deleted {
                continue;
            }
            for lit in view.lits.iter() {
                let d = if lit.code() & 1 == 0 {
                    (lit.var().index() as i32) + 1
                } else {
                    -((lit.var().index() as i32) + 1)
                };
                let _ = write!(body, "{d} ");
            }
            let _ = writeln!(body, "0");
            n_clauses += 1;
        }
        let _ = writeln!(out, "p cnf {} {}", self.num_vars.max(1), n_clauses);
        out.push_str(&body);
        let _ = std::fs::write(path, out);
        tracing::debug!(
            "c [dump-cnf] {} vars, {n_clauses} clauses -> {path}",
            self.num_vars
        );
    }

    /// Debug dump: every **live** clause (original or learned, arena-stored)
    /// that contains `var` in either polarity, plus the binary implication
    /// graph edges through `var`, each as a `Vec<Lit>`.
    ///
    /// This is a full-database scan (`clauses.iter_ids()`), not a watch-list
    /// walk: the two-watched-literal scheme only indexes each clause under
    /// two of its literals, so a watch walk under `var` would miss clauses
    /// that merely contain it.  Diagnostics-grade only – never call this on
    /// a hot path.
    ///
    /// Used by the BV model-validity net's mismatch dump
    /// (`NIXIE_NET_DUMP_CLAUSES` in `nixie-solver`'s unified verify) to
    /// answer "is this gate's defining clause present at all, and under
    /// which indices?" – the observation that separates era-crossing from
    /// clause-removal hypotheses, and the one that resolved the net's
    /// false-positive mode (BVE/ELS elimination; see
    /// `agent/memory/studies/2026-09-11-bv-constflow-results.md`, appendix).
    #[cfg(any(debug_assertions, test))]
    pub fn debug_clauses_containing(&self, var: Var) -> Vec<Vec<Lit>> {
        let mut out: Vec<Vec<Lit>> = Vec::new();
        for id in self.clauses.iter_ids() {
            let Some(view) = self.clauses.get(id) else {
                continue;
            };
            if view.deleted {
                continue;
            }
            if view.lits.iter().any(|l| l.var() == var) {
                out.push(view.lits.to_vec());
            }
        }
        // Binary edges (some binary clauses live only in the graph).
        for l in [Lit::pos(var), Lit::neg(var)] {
            for &(implicated, _) in self.binary_graph.get(l).iter() {
                out.push(vec![l, implicated]);
            }
        }
        out
    }

    /// Study tooling: the raw extension stack (witness, lits..., SENTINEL
    /// per entry), for external reconstruction audits.
    #[doc(hidden)]
    pub fn debug_ext_stack(&self) -> &[u32] {
        &self.recon.ext_stack
    }

    /// Study tooling: `bve_def[v]` (the reconstruction snapshots).
    #[doc(hidden)]
    pub fn debug_bve_def(&self, v: Var) -> Option<&[SmallVec<[Lit; 4]>]> {
        self.recon.bve_def.get(v.index()).map(|v| v.as_slice())
    }

    /// Debug method: print all learned clauses
    pub fn debug_print_learned_clauses(&self) {
        tracing::info!(
            "=== Learned Clauses ({}) ===",
            self.reduction.learned_clause_ids.len()
        );
        for (i, &cid) in self.reduction.learned_clause_ids.iter().enumerate() {
            if let Some(clause) = self.clauses.get(cid)
                && !clause.deleted
            {
                let lits: Vec<String> = clause
                    .lits
                    .iter()
                    .map(|lit| {
                        let var = lit.var().index();
                        if lit.is_pos() {
                            format!("v{}", var)
                        } else {
                            format!("~v{}", var)
                        }
                    })
                    .collect();
                tracing::info!(
                    "  Learned {}: ({}), LBD={}",
                    i,
                    lits.join(" | "),
                    clause.lbd
                );
            }
        }
    }

    /// Debug method: print binary implication graph entries
    pub fn debug_print_binary_graph(&self) {
        tracing::info!("=== Binary Implication Graph ===");
        for lit_code in 0..(self.num_vars * 2) {
            let lit = Lit::from_code(lit_code as u32);
            let implications = self.binary_graph.get(lit);
            if !implications.is_empty() {
                let lit_str = if lit.is_pos() {
                    format!("v{}", lit.var().index())
                } else {
                    format!("~v{}", lit.var().index())
                };
                for &(implied, _cid) in implications.iter() {
                    let impl_str = if implied.is_pos() {
                        format!("v{}", implied.var().index())
                    } else {
                        format!("~v{}", implied.var().index())
                    };
                    tracing::info!("  {} -> {}", lit_str, impl_str);
                }
            }
        }
    }
}
