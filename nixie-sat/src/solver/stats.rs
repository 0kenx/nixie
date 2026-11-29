//! `Solver`: the stats half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl Solver {
    /// Get solver statistics.
    pub fn stats(&self) -> &SolverStats {
        &self.stats
    }

    /// Add another solver's final counters into this one's statistics.
    ///
    /// For out-of-band solves: the CLI's DIMACS fast path runs a dedicated
    /// `Solver` and folds its counters into the owning context's solver,
    /// so `--stats` reports the work that actually happened (the perf
    /// landing gate reads these; they were all zero before this).
    pub fn absorb_stats(&mut self, s: &SolverStats) {
        self.stats.decisions += s.decisions;
        self.stats.propagations += s.propagations;
        self.stats.propagations_inprocessing += s.propagations_inprocessing;
        self.stats.inprocessing_ns += s.inprocessing_ns;
        self.stats.conflicts += s.conflicts;
        self.stats.restarts += s.restarts;
        self.stats.learned_clauses += s.learned_clauses;
    }

    /// Number of AND/XOR gates the congruence detector finds in the current
    /// clause set (`solver/congruence.rs`).  Diagnostic accessor for the
    /// structural-gate studies: the count is a formula property (seed- and
    /// trajectory-invariant), measured after parse with
    /// `NIXIE_INPROC_TRACE`-style tooling.
    #[doc(hidden)]
    pub fn detected_gate_count(&self) -> usize {
        self.detect_gate_count()
    }

    /// Live BIG edge count (diagnostic twin of
    /// [`Solver::binary_scc_mass`]).
    #[doc(hidden)]
    pub fn big_edge_count(&self) -> usize {
        self.binary_graph.edge_accounting().0
    }

    /// Equivalence mass of the **parse-time** binary-implication graph:
    /// `(vars in non-trivial SCCs, vars in SCCs of size >= 3, largest SCC
    /// literal count)`.  Read-only iterative Tarjan over `binary_graph`
    /// (no refresh, no gate augmentation, no mutation) – the pre-existing
    /// mutual-implication structure, which is exactly the input the ELS
    /// SCC fold consumes modulo congruence augmentation.  Diagnostic
    /// accessor for the ELS-gating studies (`SCC_MASS=1`); deterministic
    /// and trajectory-invariant by construction.
    #[doc(hidden)]
    pub fn binary_scc_mass(&self) -> (usize, usize, usize) {
        let num_lits = self.num_vars * 2;
        let mut index: Vec<i64> = vec![-1; num_lits];
        let mut lowlink = vec![0usize; num_lits];
        let mut on_stack = vec![false; num_lits];
        let mut stack: Vec<usize> = Vec::new();
        let mut work: Vec<(usize, usize)> = Vec::new();
        let mut counter: usize = 0;
        let (mut mass, mut mass3, mut largest) = (0usize, 0usize, 0usize);
        for root in 0..num_lits {
            if index[root] != -1 {
                continue;
            }
            index[root] = counter as i64;
            lowlink[root] = counter;
            counter += 1;
            stack.push(root);
            on_stack[root] = true;
            work.push((root, 0));
            while let Some(&mut (node, ref mut cursor)) = work.last_mut() {
                // Successor walk: BIG edges FROM this literal code.
                let (span_start, plen) = self.binary_graph.span_of(node);
                let xlen = self.binary_graph.extra_len(node);
                let mut advanced = false;
                while *cursor < plen + xlen {
                    let succ = if *cursor < plen {
                        self.binary_graph.edge_at(span_start + *cursor).0.code() as usize
                    } else {
                        self.binary_graph.extra_at(node, *cursor - plen).0.code() as usize
                    };
                    *cursor += 1;
                    if index[succ] == -1 {
                        index[succ] = counter as i64;
                        lowlink[succ] = counter;
                        counter += 1;
                        stack.push(succ);
                        on_stack[succ] = true;
                        work.push((succ, 0));
                        advanced = true;
                        break;
                    } else if on_stack[succ] {
                        lowlink[node] = lowlink[node].min(index[succ] as usize);
                    }
                }
                if advanced {
                    continue;
                }
                // Node finished: pop the SCC if it is a root.
                work.pop();
                if let Some(&(parent, _)) = work.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[node]);
                }
                if lowlink[node] == index[node] as usize {
                    let mut size = 0usize;
                    while let Some(top) = stack.pop() {
                        on_stack[top] = false;
                        size += 1;
                        if top == node {
                            break;
                        }
                    }
                    if size >= 2 {
                        // A non-trivial SCC of L literals = size/2 equivalent
                        // variables (both polarities are in the SCC).
                        let vars = size / 2;
                        mass += vars;
                        if size >= 6 {
                            mass3 += vars;
                        }
                        largest = largest.max(size);
                    }
                }
            }
        }
        (mass, mass3, largest)
    }

    /// Number of completed stable/focused mode switches (cadical
    /// `stats.stabphases`). Diagnostic accessor for the search-shape studies.
    #[must_use]
    pub fn stabilization_phases(&self) -> u64 {
        self.restarts.stabphases
    }

    /// Total search ticks per mode (`ticks_focused`, `ticks_stable`).
    /// Diagnostic accessor for cross-solver schedule calibration.
    #[must_use]
    pub fn search_ticks(&self) -> (u64, u64) {
        (self.restarts.ticks_focused, self.restarts.ticks_stable)
    }

    /// Shrink-study accumulator (see `conflict.rs`; `NIXIE_SHRINK_TRACE=1`).
    #[must_use]
    pub fn shrink_trace_stats(&self) -> (u64, u64, u64, u64, u64, u64, u64, u64) {
        self.analysis.shrink_trace
    }

    /// Shrink-study failure-reason counters (doc-hidden measurement API;
    /// see `NIXIE_SHRINK_TRACE` in `conflict.rs`).
    #[doc(hidden)]
    pub fn shrink_fail_stats(&self) -> (u64, u64, u64, u64, u64, u64, u64) {
        (
            self.analysis.shrink_fail_low,
            self.analysis.shrink_fail_above,
            self.analysis.mini_reject_no_reason,
            self.analysis.mini_reject_poison,
            self.analysis.mini_reject_conflict_level,
            self.analysis.mini_reject_knuth,
            self.analysis.mini_reject_early_abort,
        )
    }

    /// Get memory optimizer statistics
    #[must_use]
    pub fn memory_opt_stats(&self) -> &crate::memory_opt::MemoryOptStats {
        self.reduction.memory_optimizer.stats()
    }

    /// Get number of variables
    #[must_use]
    pub fn num_vars(&self) -> usize {
        self.num_vars
    }

    /// Switch the branching heuristic to pure VSIDS (disable VMTF and the
    /// cadical-style focused/stable dual mode).  Used for logic-gated
    /// configurations where VSIDS is the lever (e.g. QF_IDL/QF_UFIDL with
    /// bound propagation: VSIDS + arith-bound-prop closes the vhard family
    /// that the default VMTF-focused mode leaves open).  Must be called before
    /// search begins (from `set_logic`); a mid-search switch would leave the
    /// VMTF/LRB/CHB heaps stale, but `pick_branch_var` re-checks the flags on
    /// every decision so the VSIDS heap (kept warm by conflict bumping
    /// regardless of mode) is always current.
    /// Whether focused-mode VMTF scores are active (see `focused_vmtf`).
    #[must_use]
    pub fn is_focused_vmtf_enabled(&self) -> bool {
        self.config.focused_vmtf
    }

    /// Total number of clauses currently in the database (original + learned).
    #[must_use]
    /// Total number of live clauses (original plus learned) in the database.
    pub fn num_clauses(&self) -> usize {
        self.clauses.len()
    }

    /// Number of *original* (asserted, non-learned) clauses in the database.
    ///
    /// This is the ground truth for "how much did the caller's encoding grow",
    /// and it is **not** the same as `num_clauses() - learned_clause_count()`:
    /// [`Self::learned_clause_count`] reports the size of the
    /// `learned_clause_ids` registry, which is a *subset* of the clauses the
    /// database itself flags as learned (the registry exists so an incremental
    /// caller can forget a probe's learned clauses again).  Subtracting it from
    /// the total therefore silently counts every unregistered learned clause as
    /// "original".  Callers that want to pin encoder growth must use this.
    #[must_use]
    pub fn num_original_clauses(&self) -> usize {
        self.clauses.num_original()
    }

    /// Number of clauses the database flags as learned.
    ///
    /// See [`Self::num_original_clauses`] for why this can exceed
    /// [`Self::learned_clause_count`].
    #[must_use]
    pub fn num_learned_clauses(&self) -> usize {
        self.clauses.num_learned()
    }
}
