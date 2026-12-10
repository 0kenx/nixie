//! `Solver`: the add half of the implementation, split out of the parent module
//! so that file holds the struct, the configuration and construction only (issue
//! #64).

use super::*;

impl Solver {
    /// Attach the two watchers of a clause whose stored literals are
    /// `l0`/`l1` (positions [0]/[1]): key `~l0` with blocker `l1`, and
    /// `~l1` with blocker `l0`.
    ///
    /// The watcher records the clause's **arena slot** alongside its id, so
    /// propagation can dereference the clause directly instead of walking the
    /// `refs[id]` table on every visit. Slots are append-only and never reused
    /// (`memory.rs`), so the slot stays bound to this exact clause for the
    /// watcher's lifetime; deletion keeps it readable under the deleted flag.
    ///
    /// `cid` must come straight from an `add_*` call – every other caller has
    /// only ever held ids of live clauses, so the `ref_of` lookup cannot miss;
    /// the debug assert documents that invariant, and release mode skips
    /// attachment for a missing ref (a watcher-less clause degrades search
    /// completeness for that clause but is not a soundness hazard: dropping a
    /// watch never fabricates implications).
    ///
    /// **Binary clauses (len == 2) are registered in the binary implication
    /// graph, not in the watch lists** (BIG-authoritative BCP, 2026-09):
    /// `propagate()` scans the BIG first, so a binary watch entry could never
    /// reach its arena load (measured; see
    /// `studies/2026-09-big-authoritative-bcp.md`) – the entry was pure scan
    /// volume. The phantom counter is bumped one per direction so the
    /// tick-driven schedules keep seeing the old watch-list sizes. Callers
    /// must NOT also add the BIG edges themselves (this is the single
    /// registration point; double edges are sound but double-scan and break
    /// tick parity).
    pub(crate) fn attach_watchers(&mut self, cid: ClauseId, l0: Lit, l1: Lit) {
        if let Some(clause) = self.clauses.get(cid) {
            let occurs = &mut self.phases.relevancy_occurs;
            for &lit in clause.lits {
                let idx = lit.var().index();
                if occurs.len() <= idx {
                    occurs.resize(idx + 1, false);
                }
                occurs[idx] = true;
            }
        }
        let is_binary = self.clauses.get(cid).is_some_and(|c| c.lits.len() == 2);
        if is_binary {
            // Under the bulk-load deferral latch the edges are suppressed;
            // `finish_deferred_big` materializes them (plus these phantom
            // counts, re-derived by its `phantom_reset`) in one exact-size
            // CSR build from the arena – same edges, same order, no
            // per-literal doubling churn.
            if !self.incr.deferred_big_attach {
                self.binary_graph.add(l0.negate(), l1, cid);
                self.binary_graph.add(l1.negate(), l0, cid);
            }
            self.watches.phantom_bump(l0.negate());
            self.watches.phantom_bump(l1.negate());
            return;
        }
        if self.incr.deferred_watch_attach {
            // Slice-6 deferral: the counting-sort build at
            // `finish_deferred_watches` re-derives both watchers from the
            // stored `lits[0..2]` – the same pair, with zero per-literal
            // overflow churn during the load.
            return;
        }
        let Some(r) = self.clauses.ref_of(cid) else {
            debug_assert!(
                false,
                "freshly added/known-live clause id without arena slot"
            );
            return;
        };
        self.watches.add(l0.negate(), Watcher::new(cid, r, l1));
        self.watches.add(l1.negate(), Watcher::new(cid, r, l0));
    }

    /// Purge every binary-implication-graph edge belonging to `clause_id`.
    ///
    /// The binary graph is a direct-index fast path over binary clauses; unlike
    /// the watch lists (which lazily skip deleted clauses) it is consulted
    /// without a liveness check at its call sites' hot loop, so a retracted
    /// binary clause must have its edges physically removed. Reads the clause's
    /// literals, so it must run *before* the clause is removed from the database.
    pub(crate) fn purge_binary_edges(&mut self, clause_id: ClauseId) {
        let binary_lits = self.clauses.get(clause_id).and_then(|c| {
            if c.lits.len() == 2 && !c.deleted {
                Some((c.lits[0], c.lits[1]))
            } else {
                None
            }
        });
        if let Some((a, b)) = binary_lits {
            self.binary_graph.remove_clause_edges(a.negate(), clause_id);
            self.binary_graph.remove_clause_edges(b.negate(), clause_id);
        }
    }

    /// Pre-reserve clause-id slots from a bulk-load header count (DIMACS
    /// `p cnf <vars> <clauses>`): allocation-shape only, bounded so an
    /// inflated header cannot request absurd address space (untouched
    /// pages cost no RSS).
    pub fn reserve_clause_slots(&mut self, n: usize) {
        self.clauses.reserve_slots(n.min(1 << 27));
    }

    /// Pre-reserve arena backing bytes for a bulk load (header-driven
    /// literal count; allocation shape only, bounded against inflated
    /// headers - untouched pages cost no RSS).
    pub fn reserve_clause_bytes(&mut self, bytes: usize) {
        // 16 GiB, or the whole address space where that does not fit: on
        // wasm32 the cap has to be formed in 64 bits or the shift overflows.
        let cap = (1_u64 << 34).min(usize::MAX as u64) as usize;
        self.clauses.reserve_arena_bytes(bytes.min(cap));
    }

    /// Begin a bulk clause load with deferred BIG materialization.
    ///
    /// While this latch is set, binary clauses attach WITHOUT their BIG
    /// edges; the caller must later call [`Solver::finish_deferred_big`]
    /// before any propagation can run. The point is allocation shape: a
    /// 10M-binary parse inserts ~20M edges through ~190k per-literal
    /// `Vec`s whose doubling growth peaks at ~1.5x live bytes, and the
    /// freed slack then sits dead in allocator bins for the rest of the
    /// run (measured ~85 MB on worker-class instances). The flush builds
    /// the CSR directly from the arena in two exact-size passes instead.
    /// Semantics are identical: the rebuilt graph holds exactly the edges
    /// the incremental attaches would have, in the same id-ascending
    /// per-literal order.
    /// Begin a deferred long-watch bulk load (commit-B's slice 6).
    ///
    /// A no-op unless commit-B mode (`NIXIE_CSR_B=1`) is active: the `Vec`
    /// world's incremental attach is already allocation-shaped by the
    /// per-list capacity reuse, and re-materializing through the rebuild
    /// measured net-negative there (the 2026-09-18 bulk-load study's
    /// deferred-BIG fast-path verdict).  In commit-B mode the incremental
    /// attach is a per-literal overflow-`Vec` storm (one small allocation
    /// per watched literal, ~18.7M on the 9.4M-variable class) that the
    /// single counting-sort build eliminates outright.
    pub fn begin_deferred_watches(&mut self) {
        // CSR-B world only.  The Vec-world exact-capacity arm has now
        // priced negative TWICE, under both lenses: instructions (+5.4%
        // user on the load cells, 2026-09-21) AND page faults (660-725k
        // vs 613k baseline on the anatomy – mimalloc RECYCLES the freed
        // doubling blocks, so the push-growth path's churn reuses pages
        // while 15.8M fresh exact allocations touch new slabs).  Do not
        // retry a third time without a different allocator.
        if self.watches.csr_mode.b {
            self.incr.deferred_watch_attach = true;
        }
    }

    /// End a deferred long-watch bulk load: materialize every watcher in
    /// one exact-size counting-sort CSR build over the arena.  Idempotent;
    /// also invoked defensively at `solve*` entry.
    ///
    /// Deliberately NOT the full `rebuild_watches_and_binary_graph`:
    /// the BIG was built incrementally during the load (identical edges,
    /// id order – the deferred-BIG pair's validated equivalence) and the
    /// phantom counters were bumped at exactly the same attach sites, so
    /// re-running those passes would only pay their cost a second time.
    /// The counting sort over the stored `lits[0..2]` pairs is the whole
    /// materialization.
    pub fn finish_deferred_watches(&mut self) {
        if !self.incr.deferred_watch_attach {
            return;
        }
        self.incr.deferred_watch_attach = false;
        // Safety guard: the counting-sort materialization replaces the CSR
        // wholesale.  It is exact when nothing was attached before the
        // latch (the bulk-load shape: the CSR is an empty layout whose
        // overflow never grew).  If any overflow content predates the
        // latch, fall back to the full rebuild, which re-derives every
        // representation from the arena.
        if self.watches.csr_active() && self.watches.csr_has_overflow_content() {
            self.rebuild_watches_and_binary_graph();
            return;
        }
        use crate::watched::CsrWatchBuild;
        let num_lits = self.num_vars * 2;
        let mut csr = CsrWatchBuild::default();
        {
            let Solver { clauses, .. } = self;
            for cid in clauses.iter_ids() {
                let Some(c) = clauses.get(cid).filter(|c| !c.deleted) else {
                    continue;
                };
                if c.lits.len() < 3 {
                    continue;
                }
                csr.count(c.lits[0].negate());
                csr.count(c.lits[1].negate());
            }
        }
        csr.layout(num_lits);
        {
            let Solver { clauses, .. } = self;
            for cid in clauses.iter_ids() {
                let Some(c) = clauses.get(cid).filter(|c| !c.deleted) else {
                    continue;
                };
                if c.lits.len() < 3 {
                    continue;
                }
                let Some(r) = clauses.ref_of(cid) else {
                    continue;
                };
                csr.fill(
                    c.lits[0].negate(),
                    crate::watched::Watcher::new(cid, r, c.lits[1]),
                );
                csr.fill(
                    c.lits[1].negate(),
                    crate::watched::Watcher::new(cid, r, c.lits[0]),
                );
            }
        }
        let mut adopted = crate::watched::CsrWatchLists::default();
        adopted.adopt_layout(csr);
        self.watches.csr_set(adopted);
    }

    /// Begin a deferred bulk load for the binary implication graph:
    /// `attach_watchers` suppresses BIG edges (but still bumps the phantom
    /// tick counts) while the latch is set; the caller must later call
    /// [`Solver::finish_deferred_big`] – which materializes the graph in
    /// one exact-size CSR build – before the next propagation.
    pub fn begin_deferred_big(&mut self) {
        self.incr.deferred_big_attach = true;
    }

    /// End a deferred bulk load: materialize the BIG (and watches) from the
    /// arena in one exact-size CSR build. Idempotent; also invoked
    /// defensively at `solve*` entry in case a bulk loader aborted between
    /// the pair.
    pub fn finish_deferred_big(&mut self) {
        if !self.incr.deferred_big_attach {
            return;
        }
        self.incr.deferred_big_attach = false;
        self.rebuild_watches_and_binary_graph();
    }

    /// Scan `clause_lits` against the *current* trail: is any literal true,
    /// what is the highest level among the false literals (0 if there are
    /// none), and which literals are still undefined.
    ///
    /// Read-only. Used by [`Solver::pre_check_effective_unit`] both before
    /// and (when it backtracks) after a `backtrack_to_root()` call, so it
    /// must not itself assume anything about levels.
    pub(crate) fn scan_clause_for_attach(
        &self,
        clause_lits: &[Lit],
    ) -> (bool, u32, SmallVec<[Lit; 4]>) {
        // A literal assigned at decision level >= 1 is *non-permanent*: the
        // search can backtrack past it, turning a `true` into `undef` (or a
        // `false` into `undef`).  For deciding whether a clause being attached
        // is *permanently* satisfied / unit / conflicting – the question
        // [`pre_check_effective_unit`] answers – only level-0 facts count.
        // A clause "satisfied" solely by a level->=1 literal is not really
        // satisfied: once that literal is backtracked the clause may become a
        // unit or conflict, and the watch / binary-implication machinery
        // cannot re-discover it, because a level-0 *false* sibling's
        // negation was already dequeued when it was assigned and is never
        // re-fired.  Treating a level->=1 `true` literal as undefined here
        // makes the effective-unit analysis see that latent unit and force it
        // at level 0 now, instead of leaving a hanging unit for the search
        // to trip over after a backtrack.  (Level->=1 *false* literals keep
        // their level: `pre_check_effective_unit` backtracks to root and
        // re-scans when it sees `max_false_level > 0`, which turns them into
        // undefined too.)
        let mut has_true = false;
        let mut max_false_level = 0u32;
        let mut undefined: SmallVec<[Lit; 4]> = SmallVec::new();
        for &lit in clause_lits {
            let value = self.trail.lit_value(lit);
            if value.is_true() {
                if self.trail.level(lit.var()) == 0 {
                    has_true = true;
                    break;
                } else {
                    // Non-permanent satisfaction: backtrackable, so it does
                    // not make the clause permanently satisfied.
                    undefined.push(lit);
                }
            } else if value.is_false() {
                max_false_level = max_false_level.max(self.trail.level(lit.var()));
            } else {
                undefined.push(lit);
            }
        }
        (has_true, max_false_level, undefined)
    }

    /// Resolve `clause_lits`'s conflict / effective-unit status against the
    /// current trail, performing any necessary backtrack, *before* the
    /// caller chooses which literals to watch.
    ///
    /// # Why this must run before watch selection
    ///
    /// The two-watched-literal ranking (`watch_rank` and its call sites in
    /// `add_clause`) is computed against whatever the trail looks like when
    /// it runs. A `backtrack_to_root()` performed *after* that ranking would
    /// silently invalidate it: literals the ranking saw as false may now be
    /// undefined, so the "watch the two latest-falsified literals" choice it
    /// made is no longer meaningful. Running this check first, and letting
    /// its backtrack (if any) land before ranking ever executes, keeps the
    /// two steps consistent with each other.
    ///
    /// # Why "effectively unit" needs the same treatment as "all false"
    ///
    /// A clause is only safe to attach as-is when every literal that is
    /// currently false is false *permanently* (at level 0). A literal false
    /// above level 0 can be unassigned by a future backtrack while some
    /// *other* disjunct of the clause survives (in particular, an implied
    /// literal this same function forces at the wrong level would -- see the
    /// history of this function for the bug that motivated this rewrite):
    /// the clause is then silently reopened, with no live watcher able to
    /// notice, because watch/graph registration only fires on a literal's
    /// *next* transition, not because of anything a backtrack does. This is
    /// true whether the clause is fully false (a conflict) or has exactly
    /// one literal left undefined (an effective unit) -- both are handled by
    /// the same rule here.
    ///
    /// `backtrack_to_root()` resolves the ambiguity outright: every literal
    /// false above level 0 becomes undefined, so a mandatory re-scan
    /// afterward finds either 2+ undefined literals (ordinary watching is
    /// then correct and sufficient -- the clause is genuinely open again) or
    /// still at most one undefined literal, with every remaining false
    /// literal now unconditionally at level 0 (forced at level 0, which
    /// survives every future backtrack by construction).
    pub(crate) fn pre_check_effective_unit(&mut self, clause_lits: &[Lit]) -> PreAttachOutcome {
        let (has_true, max_false_level, undefined) = self.scan_clause_for_attach(clause_lits);
        if has_true || undefined.len() >= 2 {
            return PreAttachOutcome::Ordinary;
        }

        if max_false_level > 0 {
            self.backtrack_to_root();
            // Mandatory re-scan: the sets computed above are now stale.
            let (has_true, _post_backtrack_max_level, undefined) =
                self.scan_clause_for_attach(clause_lits);
            debug_assert!(
                !has_true,
                "backtrack_to_root() cannot turn a false/undefined literal true"
            );
            return if undefined.is_empty() {
                PreAttachOutcome::UnconditionalConflict
            } else if undefined.len() == 1 {
                PreAttachOutcome::ForceUnitAtLevelZero(undefined[0])
            } else {
                PreAttachOutcome::Ordinary
            };
        }

        if undefined.is_empty() {
            PreAttachOutcome::UnconditionalConflict
        } else {
            // Force the unit *physically* at level 0: main's simple-pop trail
            // removes by position, so appending this permanent fact at a higher
            // level would let the next backtrack pop it. max_false_level == 0
            // here, so no clause literal sits above level 0 and `undefined` is
            // unchanged by the backtrack.
            if self.trail.decision_level() > 0 {
                self.backtrack_to_root();
            }
            PreAttachOutcome::ForceUnitAtLevelZero(undefined[0])
        }
    }

    /// Mark a literal dirty for the `NIXIE_SUBSUME2` subsume scheduling
    /// (cadical `mark_subsume`): literals of clauses added/strengthened
    /// since the last subsume round.  Called from the addition/strengthen
    /// funnels; conservative in the superset direction (extra dirty
    /// literals only add candidates, never unsound).  Under-marking loses
    /// subsumption opportunities only.
    pub(crate) fn mark_subsume_lit(&mut self, l: Lit) {
        let code = l.code() as usize;
        if self.simp.subsume_dirty.len() <= code {
            self.simp.subsume_dirty.resize(code + 1, false);
        }
        if !self.simp.subsume_dirty[code] {
            self.simp.subsume_dirty[code] = true;
            self.simp.subsume_dirty_list.push(code as u32);
        }
        // kissat `kissat_mark_added_literal` sets the subsume and factor
        // dirty bits together – mirror it (the chain factor's candidate
        // gating; see `solver/factor.rs`).
        if self.simp.factor_dirty.len() <= code {
            self.simp.factor_dirty.resize(code + 1, false);
        }
        if !self.simp.factor_dirty[code] {
            self.simp.factor_dirty[code] = true;
            self.simp.factor_marked_total += 1;
        }
    }

    /// Mark every literal of an added/strengthened clause.
    pub(crate) fn mark_subsume_lits<'a>(&mut self, lits: impl IntoIterator<Item = &'a Lit>) {
        for l in lits {
            self.mark_subsume_lit(*l);
        }
    }

    /// Reintroduction gatekeeper for elimination-time promises, called from
    /// [`Self::add_clause`] and the assumptions intake.
    ///
    /// Destructive eliminations delete clauses on a *promise about the future
    /// clause set*: pure-literal elimination pins the eliminated variable to
    /// its one-sided polarity on the promise that no live clause ever carries
    /// the opposite polarity; BVE retires a variable's clauses on the promise
    /// that the extension-stack walk can always toggle the witness to repair
    /// them. Both promises hold in a one-shot solve. Both are broken the
    /// moment the caller asserts a new clause mentioning the eliminated
    /// variable in a constraining polarity – and CDCL(T) refinement loops do
    /// exactly that between `solve_with_theory` rounds (MBQI instantiation
    /// lemmas and lazy Tseitin encodings re-mentioning atoms and helper
    /// variables; observed as an invalid `Sat` witness on Rodin/
    /// smt3878551918658299427: a pinned pure literal whose opposite polarity
    /// a later instantiation lemma reintroduced).
    ///
    /// The sound response restores the information the elimination removed:
    /// re-assert every clause retired for that variable as a live original
    /// through permanent clause installation (fresh ids, watches,
    /// proof lines, unit/conflict handling), drop the pure pin, and void the
    /// variable's extension-stack obligations so [`Self::save_model`]'s walk
    /// stops toggling its witnesses. The search then enforces the
    /// reintroduced clause and the restored ones together; overlap with any
    /// elimination-time resolvents is harmless (they stay entailed), and a
    /// variable is resurrected at most once – its eliminated marker stays
    /// set, so no later round re-eliminates it.
    pub(crate) fn void_elimination_promises(&mut self, lits: &[Lit]) {
        let mut pending = self.take_elimination_obligations(lits);
        let mut restored = Vec::new();
        while let Some(mut clause) = pending.pop() {
            for lit in &mut clause {
                *lit = self.resolve_reintroduced_literal(*lit);
            }
            pending.extend(self.take_elimination_obligations(&clause));
            restored.push(clause);
        }
        // Destructive elimination runs only at base scope. Restored originals
        // must therefore survive even when the new mention occurs inside push.
        // Finish restoring the entire closure even if scoped facts conflict.
        for clause in restored {
            self.install_root_clause(clause);
        }
    }

    pub(crate) fn take_elimination_obligations(&mut self, lits: &[Lit]) -> Vec<SmallVec<[Lit; 8]>> {
        let mut obligations = Vec::new();
        // No pins recorded and no BVE obligation table built: nothing to
        // guard (the common case – both tables start empty and stay empty
        // until an elimination pass actually runs; `elim_var_flag` alone is
        // checked per-literal below, keeping this O(1) – a whole-array scan
        // here made define-heavy ingestions quadratic).
        if self.recon.pure_literal_reconstruction.is_empty() && self.recon.bve_def.is_empty() {
            return obligations;
        }
        // (a) Pure-literal pins: only the *opposite* polarity voids the pin;
        // a mention of the pin's own polarity is satisfied by the pin forever.
        let voided_pins: Vec<Lit> = lits
            .iter()
            .filter_map(|l| {
                let opp = l.negate();
                self.recon
                    .pure_literal_reconstruction
                    .iter()
                    .find(|p| **p == opp)
                    .copied()
            })
            .collect();
        for pin in voided_pins {
            self.recon.pure_literal_reconstruction.retain(|p| *p != pin);
            if let Some(pos) = self
                .recon
                .pure_deleted_clauses
                .iter()
                .position(|(p, _)| *p == pin)
            {
                let (_, retired) = self.recon.pure_deleted_clauses.swap_remove(pos);
                obligations.extend(retired);
            }
        }

        // (b) Extension-stack witnesses: any mention of a BVE-eliminated
        // variable constrains it, so its retired obligations must come back
        // as live clauses and the walk must stop toggling it. ELS-eliminated
        // variables never reach this point (the callers rewrite their
        // mentions to the class representative first), which keeps the
        // witness scan from touching equivalence implications.
        let reintroduced: Vec<Var> = lits
            .iter()
            .map(|l| l.var())
            .filter(|&v| {
                !self.recon.ext_rementioned.contains(&v)
                    && ((self.recon.bve_def.len() > v.index()
                        && !self.recon.bve_def[v.index()].is_empty())
                        || (self.recon.elim_var_flag.len() > v.index()
                            && self.recon.elim_var_flag[v.index()]))
            })
            .collect();
        for var in reintroduced {
            self.recon.ext_rementioned.insert(var);
            // Resurrect every extension-stack entry whose witness is `var` –
            // exactly the clauses retired *by this variable's* elimination
            // (both sides push the pivot as the witness).
            let mut resurrect: Vec<SmallVec<[Lit; 8]>> = Vec::new();
            let mut i = 0usize;
            while i < self.recon.ext_stack.len() {
                // entry layout: witness, lit, ..., lit, SENTINEL
                let end = self.recon.ext_stack[i..]
                    .iter()
                    .position(|&c| c == u32::MAX)
                    .map_or(self.recon.ext_stack.len(), |p| i + p);
                let witness = Lit::from_code(self.recon.ext_stack[i]);
                if witness.var() == var {
                    let lits: SmallVec<[Lit; 8]> = self.recon.ext_stack[i + 1..end]
                        .iter()
                        .map(|&c| Lit::from_code(c))
                        .collect();
                    resurrect.push(lits);
                }
                i = end + 1;
            }
            obligations.extend(resurrect);
        }
        obligations
    }

    /// Add a clause to the solver (original, non-learned). Returns `false`
    /// when the clause itself completes a level-0 refutation.
    pub fn add_clause(&mut self, lits: impl IntoIterator<Item = Lit>) -> bool {
        let mut clause_lits: SmallVec<[Lit; 8]> = lits.into_iter().collect();
        // Parse/external additions are dirty for the first subsume round
        // (makes it complete over the initial formula).
        self.mark_subsume_lits(clause_lits.iter());

        // Gatekeeper (SK-1): if equivalent-literal substitution folded a
        // variable away, rewrite any reintroduced mention of it through the
        // substitution map to its class representative. Without this a later
        // clause naming an ELS-eliminated variable would branch on it as a
        // free variable (the equivalence is no longer in the live clause set),
        // yielding a false `Sat`. No-op when ELS has not run (empty map).
        for lit in clause_lits.iter_mut() {
            *lit = self.resolve_reintroduced_literal(*lit);
        }

        // Ensure we have all variables
        for lit in &clause_lits {
            let var_idx = lit.var().index();
            if var_idx >= self.num_vars {
                self.ensure_vars(var_idx + 1);
            }
        }

        // Assign this original clause a monotonic LRAT id *before* any
        // early-return (tautology / unit / empty), so every input clause draws
        // exactly one id in file order – matching `lrat-check`'s CNF numbering
        // (`1..K`). `0` when no proof is active. The id is bound to a stored
        // clause / unit entry below; tautologies consume it but bind nothing.
        let proof_oid = if self.proof.is_some() {
            let id = self.proof_next_id();
            let dimacs: SmallVec<[i32; 8]> = clause_lits.iter().map(|l| l.to_dimacs()).collect();
            if let Some(proof) = &mut self.proof {
                proof.add_original_clause(id, false, &dimacs);
            }
            id
        } else {
            0
        };

        // Remove duplicates and check for tautology
        clause_lits.sort_by_key(|l| l.code());
        clause_lits.dedup();

        // Check for tautology (x and ~x in same clause).  Complementary
        // literals have adjacent codes (`2*var` / `2*var + 1`), so after the
        // sort a tautological pair is always adjacent: one linear pass.  The
        // previous all-pairs scan was quadratic in the clause length and
        // dominated `add_clause` on bit-blasted CNFs with long clauses.
        for w in clause_lits.windows(2) {
            if w[0] == w[1].negate() {
                return true; // Tautology - always satisfied
            }
        }

        // Gatekeeper, pure-literal / BVE member (the sibling of the ELS
        // rewrite above): a clause that reintroduces the opposite polarity
        // of a pure-literal pin, or any polarity of a variable whose clauses
        // BVE retired, voids the promise those eliminations' model
        // reconstruction relied on. Restore the retired clauses before this
        // one is inserted so the search re-enforces the full input.
        self.void_elimination_promises(&clause_lits);

        // Handle special cases
        match clause_lits.len() {
            0 => {
                self.trivially_unsat = true;
                return false; // Empty clause - unsat
            }
            1 => {
                // Unit clause - enqueue at decision level 0
                // Unit clauses must be assigned at level 0 to survive backtracking.
                // After solve(), current_level may be > 0, so we must backtrack first.
                let lit = clause_lits[0];

                // Record the unit clause's LRAT id against its true literal so it
                // can be referenced as an antecedent in RUP chains (`assign_original_unit`).
                self.proof_set_unit_id(lit.to_dimacs(), proof_oid);

                if self.trail.lit_value(lit).is_false() {
                    // The literal conflicts with the current trail.
                    // Check if the conflict is at decision level 0 (permanent constraint)
                    // or from a previous solve (can be retried after backtrack).
                    let var = lit.var();
                    let level = self.trail.level(var);
                    if level == 0 {
                        // Conflict with a level-0 assignment - truly UNSAT.
                        // The new unit clause and the existing level-0 fact it
                        // contradicts together already contain the empty
                        // clause: emit it now, seeded by this clause's own
                        // literal (fully falsified) and id, rather than
                        // deferring to `solve()`'s `drat_emit_empty(None)`
                        // (which would emit an empty, unverifiable chain).
                        // Faithful port of v0.3.2's `add_clause` unit-conflict
                        // branch.
                        self.trivially_unsat = true;
                        self.drat_emit_empty_from_seed(&[lit], proof_oid);
                        return false;
                    } else {
                        // Conflict with higher-level assignment from previous solve.
                        // Backtrack to root and assign the new unit literal at level 0.
                        self.backtrack_to_root();
                        self.trail.assign_decision(lit);
                        return true;
                    }
                }

                if self.trail.lit_value(lit).is_true() {
                    // Already satisfied - check if at level 0
                    let var = lit.var();
                    let level = self.trail.level(var);
                    if level == 0 {
                        // Already assigned at level 0, nothing to do
                        return true;
                    }
                    // Assigned at higher level - backtrack and reassign at level 0
                    self.backtrack_to_root();
                    self.trail.assign_decision(lit);
                    return true;
                }

                // Variable is unassigned - backtrack to level 0 first to ensure
                // the assignment is at level 0 (survives future backtracks)
                if self.trail.decision_level() > 0 {
                    self.backtrack_to_root();
                }
                self.trail.assign_decision(lit);
                return true;
            }
            2 => {
                // Binary clause - check if it conflicts with current assignment
                let lit0 = clause_lits[0];
                let lit1 = clause_lits[1];
                let val0 = self.trail.lit_value(lit0);
                let val1 = self.trail.lit_value(lit1);

                // If the clause is *permanently* satisfied (by a level-0
                // literal), just add it.  Satisfaction by a level->=1 literal
                // is NOT permanent: that literal can be backtracked, and a
                // level-0 *false* sibling would then make this clause a unit
                // whose binary-implication edge (`!false_lit -> other`) never
                // re-fires (the false literal's negation was already dequeued
                // when it was assigned at level 0).  Fall through to
                // `pre_check_effective_unit`, whose level-aware scan treats
                // level->=1 satisfaction as undefined and forces such a latent
                // unit at level 0.
                let perm_satisfied = (val0.is_true() && self.trail.level(lit0.var()) == 0)
                    || (val1.is_true() && self.trail.level(lit1.var()) == 0);
                if perm_satisfied {
                    // Clause already satisfied by a permanent assignment
                    let clause_id = self.clauses.add_original(clause_lits.iter().copied());
                    self.proof_set_clause_id(clause_id, proof_oid);
                    if let Some(current_level_clauses) = self
                        .assertion_levels
                        .last_mut()
                        .map(|scope| &mut scope.clause_ids)
                    {
                        current_level_clauses.push(clause_id);
                    }
                    // BIG registration (and the phantom tick count) happens
                    // inside `attach_watchers` for binaries – BIG-authoritative
                    // BCP, 2026-09.
                    self.attach_watchers(clause_id, lit0, lit1);
                    return true;
                }

                // Resolve conflict / effective-unit status *before*
                // attaching the clause -- see `pre_check_effective_unit`'s
                // doc comment for the full reasoning (in particular why an
                // "effectively unit" binary clause, not just an "all false"
                // one, needs its level bookkeeping resolved this way: the
                // watches registered below cannot be trusted to discover it
                // on their own, since they only fire on a literal's *next*
                // transition -- a level-0 fact from earlier in this
                // incremental session was already dequeued long ago and will
                // never be dequeued again).
                let outcome = self.pre_check_effective_unit(&clause_lits);
                if matches!(outcome, PreAttachOutcome::UnconditionalConflict) {
                    // This just-registered binary clause is itself fully
                    // falsified at level 0 – seed the empty-clause derivation
                    // from its own literals + id (faithful port of v0.3.2's
                    // binary branch).
                    self.trivially_unsat = true;
                    self.drat_emit_empty_from_seed(&clause_lits, proof_oid);
                    return false;
                }

                let clause_id = self.clauses.add_original(clause_lits.iter().copied());
                self.proof_set_clause_id(clause_id, proof_oid);
                if let Some(current_level_clauses) = self
                    .assertion_levels
                    .last_mut()
                    .map(|scope| &mut scope.clause_ids)
                {
                    current_level_clauses.push(clause_id);
                }
                // BIG registration (and the phantom tick count) happens
                // inside `attach_watchers` for binaries.
                self.attach_watchers(clause_id, lit0, lit1);

                if let PreAttachOutcome::ForceUnitAtLevelZero(forced) = outcome {
                    self.trail.assign_propagation_at(forced, clause_id, 0);
                    // LRAT: defer the unit flush to solve entry – emitting a
                    // derived unit here would allocate a *derived* id inside
                    // the original-clause prefix (which must stay contiguous
                    // 1..K in file order for the checker's CNF numbering);
                    // the collision shifted every later original's id and
                    // broke every chain referencing them (6s167, 2026-09-02).
                    self.lrat_ids
                        .pending_parse_unit_flushes
                        .push((forced, clause_id));
                }
                return true;
            }
            _ => {}
        }

        // Add clause (3+ literals)
        // Resolve conflict / effective-unit status *before* choosing watches
        // -- see `pre_check_effective_unit`'s doc comment. Must run before
        // the `watch_rank` selection below: a `backtrack_to_root()` decided
        // on afterward would silently invalidate whatever ranking that
        // selection just computed.
        let outcome = self.pre_check_effective_unit(&clause_lits);
        if matches!(outcome, PreAttachOutcome::UnconditionalConflict) {
            // This just-registered 3+-literal clause is itself fully
            // falsified at level 0 – seed the empty-clause derivation from
            // its own literals + id (faithful port of v0.3.2's 3+ branch).
            self.trivially_unsat = true;
            self.drat_emit_empty_from_seed(&clause_lits, proof_oid);
            return false;
        }

        // Choose the two watch literals *before* storing the clause, following
        // MiniSat's attachClause invariant: watch the two literals that are the
        // last to become false under the current assignment. Ranking prefers a
        // true literal, then an unassigned one, and only then a false literal at
        // the highest decision level (see `watch_rank`).
        //
        // The previous code unconditionally watched `clause_lits[0..2]`. After a
        // prior `solve()` left a full trail (with `prop_head == len`), a clause
        // whose two lowest-code literals are false-but-already-propagated would
        // have both watches on false literals; those watch events never fire
        // again, so the clause could be silently falsified. A later `solve()`
        // could then return Sat on a model violating the clause, or miss a
        // conflict on an actually-UNSAT formula. Watching the two
        // latest-falsified literals restores the invariant that a watched
        // literal becoming false always re-examines the clause.
        //
        // Safe to run *after* `pre_check_effective_unit` above: any
        // `backtrack_to_root()` it performed has already happened, so this
        // ranking sees the final, post-backtrack trail state rather than one
        // that gets invalidated out from under it.
        let n = clause_lits.len();
        // Load-time fast path: with an empty trail every literal ranks
        // `(1, u32::MAX)` (`watch_rank`'s undefined case), the strict `>`
        // tie-break then keeps `best = 0` and `second = 1`, and both swaps
        // are self-swaps – the two argmax scans are provably identity maps
        // and are skipped wholesale.  This is the bulk-load shape (every
        // `add_clause` of a fresh parse; the two scans were ~5.2% of run on
        // load-dominated classes).  `pre_check_effective_unit` above may
        // only *shrink* the trail (`backtrack_to_root`); its unit-forcing
        // assignment happens after this selection, so the emptiness test
        // here sees the exact trail the scans would have.
        if self.trail.num_assigned() != 0 {
            let mut best = 0;
            for i in 1..n {
                if self.watch_rank(clause_lits[i]) > self.watch_rank(clause_lits[best]) {
                    best = i;
                }
            }
            clause_lits.swap(0, best);
            let mut second = 1;
            for i in 2..n {
                if self.watch_rank(clause_lits[i]) > self.watch_rank(clause_lits[second]) {
                    second = i;
                }
            }
            clause_lits.swap(1, second);
        }

        let clause_id = self.clauses.add_original(clause_lits.iter().copied());
        self.proof_set_clause_id(clause_id, proof_oid);

        // Track clause for incremental solving
        if let Some(current_level_clauses) = self
            .assertion_levels
            .last_mut()
            .map(|scope| &mut scope.clause_ids)
        {
            current_level_clauses.push(clause_id);
        }

        let lit0 = clause_lits[0];
        let lit1 = clause_lits[1];

        self.attach_watchers(clause_id, lit0, lit1);

        // `pre_check_effective_unit` already determined -- against the exact
        // pre-watch-selection trail state, before anything here could shift
        // it -- whether this clause needs its sole undefined literal forced,
        // and confirmed every false literal is a permanent level-0 fact when
        // it did. Apply that decision now that `clause_id` exists.
        if let PreAttachOutcome::ForceUnitAtLevelZero(forced) = outcome {
            self.trail.assign_propagation_at(forced, clause_id, 0);
            // LRAT: deferred like the binary branch above – see the comment
            // there for the original-prefix id-contiguity argument.
            self.lrat_ids
                .pending_parse_unit_flushes
                .push((forced, clause_id));
        }

        true
    }

    /// Rank a literal for two-watched-literal selection; a higher rank is a
    /// better watch. A true literal is best (the clause is satisfied through it),
    /// then an unassigned literal, and finally a false literal – and among false
    /// literals the one assigned at the highest decision level (falsified latest)
    /// is preferred. Watching the two highest-ranked literals mirrors MiniSat's
    /// attachClause invariant so a watch always fires when a watched literal is
    /// (re)falsified.
    pub(crate) fn watch_rank(&self, l: Lit) -> (u8, u32) {
        let v = self.trail.lit_value(l);
        if v.is_true() {
            (2, u32::MAX)
        } else if v.is_false() {
            (0, self.trail.level(l.var()))
        } else {
            (1, u32::MAX)
        }
    }

    /// Add a clause from DIMACS literals
    pub fn add_clause_dimacs(&mut self, lits: &[i32]) -> bool {
        self.add_clause(lits.iter().map(|&l| Lit::from_dimacs(l)))
    }

    /// Retire a clause from the live database, first re-pointing any live
    /// trail-reason reference to `Decision`.
    ///
    /// **Every** in-solver deletion path must go through here (subsume,
    /// BVE/ELS preprocessing, the eliminator, probe case-(B)): a retired
    /// clause can be the recorded propagation reason of an assigned trail
    /// literal, and binary reasons escape the `lits[0]` invariant (the
    /// binary-graph propagation path records either position). A `Decision`
    /// reason is semantically exact for these cases – level-0 facts never
    /// enter conflict analysis (cadical: `v.reason = level ? … : 0`) – and
    /// the deleted-reason invariant stays intact. Found by the debug
    /// invariant via `Break_unsat_06_07` under `INPROCESS+PROBE+HBP+BVE`.
    /// `retire_clause` + counter/stat bookkeeping + binary-graph purge +
    /// DRAT deletion (the `ClauseDatabase::remove` shape) – use where the
    /// old code called `clauses.remove` directly on clauses that may be
    /// live reasons (the on-the-fly subsumption path).
    pub(crate) fn remove_clause(&mut self, cid: ClauseId) {
        if let Some(v) = self.clauses.get(cid).filter(|c| !c.deleted) {
            let lits: SmallVec<[Lit; 8]> = v.lits.iter().copied().collect();
            for l in lits {
                let var = l.var();
                if self.trail.is_assigned(var)
                    && matches!(self.trail.reason(var), Reason::Propagation(r) if r == cid)
                {
                    self.trail.set_reason(var, Reason::Decision);
                }
            }
        }
        self.purge_binary_edges(cid);
        self.drat_delete(cid);
        self.clauses.remove(cid);
    }

    pub(crate) fn retire_clause(&mut self, cid: ClauseId) {
        // Purge binary-graph edges FIRST (the purge reads the clause's
        // literals and requires the deleted flag to be clear): a stale edge
        // of a deleted binary keeps PROPAGATING (the binary loop does not
        // consult the deleted flag) and re-records reasons pointing at the
        // deleted clause – the exact re-establishment the debug invariant
        // caught on Break_unsat_06_07.
        self.purge_binary_edges(cid);
        if let Some(v) = self.clauses.get(cid).filter(|c| !c.deleted) {
            let lits: SmallVec<[Lit; 8]> = v.lits.iter().copied().collect();
            for l in lits {
                let var = l.var();
                if self.trail.is_assigned(var)
                    && matches!(self.trail.reason(var), Reason::Propagation(r) if r == cid)
                {
                    self.trail.set_reason(var, Reason::Decision);
                }
            }
        }
        self.clauses.mark_deleted_raw(cid);
    }

    /// Freeze the variables the caller's theory observes (see
    /// `Solver::frozen_vars`).  Must be called before the first `solve*`
    /// pre-search pass; later calls extend the set (idempotent).  After
    /// this, `Solver::elimination_allowed`-class gates treat destructive
    /// preprocessing as safe: the passes still refuse every frozen
    /// variable, so only Boolean-structure variables are touched.
    pub fn freeze_theory_vars<I: IntoIterator<Item = Var>>(&mut self, vars: I) {
        for v in vars {
            self.recon.frozen_vars.insert(v);
            // Assertions and previous preprocessing can have marked this
            // variable before the caller supplied the theory's freeze set.
            if let Some(marked) = self.recon.elim_mark.get_mut(v.index())
                && *marked
            {
                *marked = false;
                self.recon.elim_mark_count -= 1;
            }
        }
        self.recon.theory_vars_frozen = true;
    }

    /// Number of model-reconstruction obligations on the extension stack
    /// (clauses retired at eliminations plus ELS equivalence implications).
    /// Diagnostic accessor for the reconstruction regression: a run that
    /// eliminates variables but records zero obligations would silently
    /// skip the mechanism under test.
    #[must_use]
    pub fn extension_obligations(&self) -> usize {
        self.recon.ext_stack.len()
    }
}
