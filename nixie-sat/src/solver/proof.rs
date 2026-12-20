//! `Solver`: the proof half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl Solver {
    /// Enable DRAT proof logging to `path`.
    ///
    /// While enabled, the CDCL search emits a DRAT proof: one addition line per
    /// learned clause, one deletion line per clause removed by database
    /// reduction / subsumption / vivification / incremental forgetting, and the
    /// empty clause when unconditional UNSAT is derived. The resulting file can
    /// be checked by any DRAT proof checker.
    ///
    /// The traced search is not the untraced one, and keeps everything it
    /// keeps: a technique that cannot justify a step refuses the step, and
    /// what the search adds, rewrites or establishes is on record with the
    /// proof (`spec/system/sat-core.md` §3).  Nothing is dropped from the
    /// formula for the tracer's sake – an elimination that left out the
    /// resolvents it could not hint answered `sat` on unsatisfiable formulas
    /// (#226).
    #[cfg(feature = "std")]
    pub fn enable_drat_proof(&mut self, path: impl AsRef<std::path::Path>) -> std::io::Result<()> {
        self.connect_drat(path, false)
    }

    /// Disable all proof logging, flushing and closing every attached tracer.
    pub fn disable_proof(&mut self) {
        if let Some(mut proof) = self.proof.take() {
            proof.flush(false);
            proof.close(false);
        }
        self.lrat = false;
        self.lrat_ids.lrat_finalized = true;
    }

    /// Back-compat alias for [`Solver::disable_proof`].
    pub fn disable_drat_proof(&mut self) {
        self.disable_proof();
    }

    /// Returns `true` when any proof logging is currently enabled.
    #[must_use]
    pub fn proof_enabled(&self) -> bool {
        self.proof.is_some()
    }

    /// Returns `true` when DRAT/LRAT proof logging is currently enabled
    /// (back-compat name).
    #[must_use]
    pub fn drat_proof_enabled(&self) -> bool {
        self.proof.is_some()
    }

    pub(crate) fn proof_ensure(&mut self) -> &mut crate::proof::Proof {
        self.proof.get_or_insert_with(crate::proof::Proof::new)
    }

    #[cfg(feature = "std")]
    pub(crate) fn connect_drat(
        &mut self,
        path: impl AsRef<std::path::Path>,
        binary: bool,
    ) -> std::io::Result<()> {
        let s = path_to_str(path.as_ref())?;
        let tracer = if binary {
            crate::proof::DratTracer::open_binary(s)?
        } else {
            crate::proof::DratTracer::open(s)?
        };
        let clause_id = self.lrat_ids.clause_id;
        let proof = self.proof_ensure();
        proof.begin_proof(clause_id);
        proof.connect(Box::new(tracer));
        // The clauses already stored are the checker's input, and a tracer
        // attached after they were added has not been told of them.  No line
        // is written for an original; the record is what the debug net reads.
        #[cfg(debug_assertions)]
        {
            let stored: Vec<ClauseId> = self.clauses.iter_ids().collect();
            for id in stored {
                let Some((learned, dimacs)) =
                    self.clauses.get(id).filter(|c| !c.deleted).map(|c| {
                        (
                            c.learned,
                            c.lits
                                .iter()
                                .map(|l| l.to_dimacs())
                                .collect::<SmallVec<[i32; 8]>>(),
                        )
                    })
                else {
                    continue;
                };
                let proof_id = self.proof_next_id();
                self.proof_set_clause_id(id, proof_id);
                if let Some(proof) = &mut self.proof {
                    proof.add_original_clause(proof_id, learned, &dimacs);
                }
            }
        }
        Ok(())
    }

    #[cfg(feature = "std")]
    pub(crate) fn connect_lrat(
        &mut self,
        path: impl AsRef<std::path::Path>,
        binary: bool,
    ) -> std::io::Result<()> {
        let s = path_to_str(path.as_ref())?;
        let tracer = if binary {
            crate::proof::LratTracer::open_binary(s)?
        } else {
            crate::proof::LratTracer::open(s)?
        };
        // LRAT needs clause ids + RUP chains: switch on the bookkeeping.
        self.lrat = true;
        self.lrat_ids.unit_clauses_idx.resize(2 * self.num_vars, 0);
        self.lrat_ids.lrat_flags.resize(2 * self.num_vars, 0);
        let clause_id = self.lrat_ids.clause_id;
        let proof = self.proof_ensure();
        proof.begin_proof(clause_id);
        proof.connect(Box::new(tracer));
        Ok(())
    }

    /// Enable **text** LRAT proof logging to `path`.
    #[cfg(feature = "std")]
    pub fn enable_lrat_proof(&mut self, path: impl AsRef<std::path::Path>) -> std::io::Result<()> {
        self.connect_lrat(path, false)
    }

    /// Enable an in-memory text LRAT transcript and return its read handle.
    ///
    /// This is intended for an in-process certification gate.  It must be
    /// enabled before adding clauses so that the transcript contains the exact
    /// original clause prefix against which LRAT hints are numbered.
    #[must_use]
    pub fn enable_lrat_transcript(&mut self) -> crate::proof::LratTranscriptHandle {
        let (tracer, handle) = crate::proof::MemoryLratTracer::new();
        self.lrat = true;
        self.lrat_ids.unit_clauses_idx.resize(2 * self.num_vars, 0);
        self.lrat_ids.lrat_flags.resize(2 * self.num_vars, 0);
        let clause_id = self.lrat_ids.clause_id;
        let proof = self.proof_ensure();
        proof.begin_proof(clause_id);
        proof.connect(Box::new(tracer));
        handle
    }

    /// Disable LRAT proof logging, dropping the proof tracer.
    pub fn disable_lrat_proof(&mut self) {
        self.proof = None;
    }

    /// Enable **binary** LRAT proof logging to `path`.
    #[cfg(feature = "std")]
    pub fn enable_lrat_proof_binary(
        &mut self,
        path: impl AsRef<std::path::Path>,
    ) -> std::io::Result<()> {
        self.connect_lrat(path, true)
    }

    /// Flush all attached file tracers to disk.
    pub fn flush_proof(&mut self) {
        if let Some(proof) = &mut self.proof {
            proof.flush(false);
        }
    }

    /// Debug builds under a DRAT tracer: the clause `cid` is one the proof
    /// has on record.  The format knows a clause only by the line that added
    /// it, so a clause the search propagates with and no line announced is a
    /// propagation a checker cannot replay, and the lemmas learned from it
    /// are not RUP (#226).  Checked where a clause becomes a reason.
    #[cfg(debug_assertions)]
    pub(crate) fn debug_check_proof_holds(&self, cid: ClauseId) {
        if self.proof.is_none() || self.lrat {
            return;
        }
        let Some(c) = self.clauses.get(cid).filter(|c| !c.deleted) else {
            return;
        };
        let dimacs: SmallVec<[i32; 8]> = c.lits.iter().map(|l| l.to_dimacs()).collect();
        let held = self.proof.as_ref().is_some_and(|p| p.debug_holds(&dimacs));
        // The id is bound when the clause's line is written; a clause
        // without one is one no line announced, even when another clause
        // with the same literals was.
        let announced = self.proof_clause_id(cid) != 0;
        if !held || !announced {
            panic!(
                "under a DRAT tracer the search uses a clause the proof does not hold: \
                 {cid:?} {} lits={dimacs:?} on record={held} announced={announced}",
                if c.learned { "learned" } else { "original" }
            );
        }
    }

    /// Release build: compiles away entirely.
    #[cfg(not(debug_assertions))]
    #[inline]
    pub(crate) fn debug_check_proof_holds(&self, _cid: ClauseId) {}

    /// Allocate the next monotonic clause id (`++clause_id`). Returns 0 when no
    /// proof is active (ids are meaningless without a tracer).
    pub(crate) fn proof_next_id(&mut self) -> i64 {
        if self.proof.is_some() {
            self.lrat_ids.clause_id += 1;
            self.lrat_ids.clause_id
        } else {
            0
        }
    }

    // ======== clause-id bookkeeping ========

    /// Record that stored clause `cid` carries LRAT id `id` (`c->id = id`).
    ///
    /// The table is kept under a DRAT tracer too.  The format has no use for
    /// an id, but the solver has: a clause with no id is one the proof was
    /// never told of, and under DRAT the gates that made this a no-op left
    /// every derived clause without one (#226).
    pub(crate) fn proof_set_clause_id(&mut self, cid: ClauseId, id: i64) {
        let idx = cid.index();
        if idx >= self.lrat_ids.clause_lrat_id.len() {
            self.lrat_ids.clause_lrat_id.resize(idx + 1, 0);
        }
        self.lrat_ids.clause_lrat_id[idx] = id;
    }

    /// Look up the LRAT id of stored clause `cid` (0 if unassigned/unknown).
    pub(crate) fn proof_clause_id(&self, cid: ClauseId) -> i64 {
        let idx = cid.index();
        if idx < self.lrat_ids.clause_lrat_id.len() {
            self.lrat_ids.clause_lrat_id[idx]
        } else {
            0
        }
    }

    /// Record the unit clause fixing `lit_dimacs` (a *true* DIMACS literal) as
    /// LRAT id `id` (`unit_clauses_idx[vlit(lit)] = id`).
    pub(crate) fn proof_set_unit_id(&mut self, lit_dimacs: i32, id: i64) {
        let lit = Lit::from_dimacs(lit_dimacs);
        let li = lit.index();
        if li >= self.lrat_ids.unit_clauses_idx.len() {
            let need = 2 * self.num_vars.max(lit.var().index() + 1);
            self.lrat_ids.unit_clauses_idx.resize(need, 0);
        }
        self.lrat_ids.unit_clauses_idx[li] = id;
    }

    /// Look up the LRAT id of the unit clause fixing *true* literal `lit_dimacs`
    /// (`unit_id(lit)` in upstream).
    pub(crate) fn proof_unit_id(&self, lit_dimacs: i32) -> i64 {
        self.proof_unit_id_get_or_zero(lit_dimacs)
    }

    pub(crate) fn proof_unit_id_get_or_zero(&self, lit_dimacs: i32) -> i64 {
        let lit = Lit::from_dimacs(lit_dimacs);
        let li = lit.index();
        if li < self.lrat_ids.unit_clauses_idx.len() {
            self.lrat_ids.unit_clauses_idx[li]
        } else {
            0
        }
    }

    /// Flush delayed parsing implications in their assignment order. A pop may
    /// have removed an implication (and its reason) before the next solve.
    pub(crate) fn flush_pending_parse_units(&mut self) {
        let pending = core::mem::take(&mut self.lrat_ids.pending_parse_unit_flushes);
        for (lit, cid) in pending {
            if self.trail.lit_value(lit).is_true()
                && self.trail.level(lit.var()) == 0
                && self.trail.reason(lit.var()) == Reason::Propagation(cid)
                && self.clauses.get(cid).is_some_and(|c| !c.deleted)
            {
                self.flush_level0_unit(lit, cid);
            }
        }
    }

    /// Flush a level-0 propagation to an explicit derived unit (the principled
    /// fix that makes every level-0 literal a unit with an LRAT id, matching
    /// cadical's invariant). Called right after a literal is propagated at
    /// decision level 0: emits a derived unit `[lit]` whose RUP chain is the
    /// antecedent unit ids (already flushed – propagation is in trail order)
    /// followed by the propagating clause's id, and records the new unit id.
    ///
    /// This lets conflict analysis, the empty-clause walk, and minimization
    /// reference any level-0 literal by a single unit id instead of re-walking
    /// its reason sub-graph.
    ///
    /// Under a DRAT tracer the line matters as much: the checker replays a
    /// lemma from the clauses it holds, and a resolvent or a hyper binary
    /// that rests on a level-0 fact the solver derived from a clause deleted
    /// since is not RUP without the unit on record (#226).  The id is kept
    /// for the flush's own "already recorded" test.
    pub(crate) fn flush_level0_unit(&mut self, lit: Lit, cid: ClauseId) {
        if self.proof.is_none() {
            return;
        }
        let lit_dimacs = lit.to_dimacs();
        if self.proof_unit_id_get_or_zero(lit_dimacs) != 0 {
            return; // already a recorded unit (original/learned unit or already flushed)
        }
        // Chain: [unit id of each antecedent's true form] ++ [propagating clause id].
        // Under ¬lit the antecedent units make the reason clause's antecedent
        // literals false, so the reason clause is fully falsified → conflict.
        let reason_lits: SmallVec<[Lit; 8]> = self
            .clauses
            .get(cid)
            .map(|c| c.lits.iter().copied().collect())
            .unwrap_or_default();
        let mut chain: SmallVec<[i64; 8]> = SmallVec::new();
        for &l in &reason_lits {
            if l.var() == lit.var() {
                continue; // the propagated literal
            }
            let v = l.var();
            let true_dimacs = if self.trail.lit_value(Lit::pos(v)).is_true() {
                Lit::pos(v).to_dimacs()
            } else {
                Lit::neg(v).to_dimacs()
            };
            chain.push(self.proof_unit_id(true_dimacs));
        }
        chain.push(self.proof_clause_id(cid));
        let id = self.proof_next_id();
        self.proof_set_unit_id(lit_dimacs, id);
        if let Some(proof) = &mut self.proof {
            proof.add_derived_unit_clause(id, lit_dimacs, &chain);
        }
    }

    // ======== higher-level proof events used by learn.rs / inprocessing ========

    /// Emit a derived clause for a *theory* lemma / explanation clause
    /// (`add_derived_clause` with an empty RUP chain). Pure-SAT runs never hit
    /// this; CDCL(T) LRAT would need the theory layer to supply a real chain.
    pub(crate) fn proof_theory_clause(&mut self, dimacs: &[i32]) -> i64 {
        if self.proof.is_none() {
            return 0;
        }
        let id = self.proof_next_id();
        if let Some(proof) = &mut self.proof {
            proof.add_derived_clause(id, false, dimacs, &[]);
        }
        id
    }

    /// Emit a derived *unit* theory lemma and record its unit id.
    pub(crate) fn proof_theory_unit(&mut self, unit_dimacs: i32) -> i64 {
        if self.proof.is_none() {
            return 0;
        }
        let id = self.proof_next_id();
        self.proof_set_unit_id(unit_dimacs, id);
        if let Some(proof) = &mut self.proof {
            proof.add_derived_unit_clause(id, unit_dimacs, &[]);
        }
        id
    }

    /// Emit a *learned* clause's derived-clause proof event: unit clauses go
    /// through the unit variant and get a unit-id table entry; multi-literal
    /// clauses go through the plain variant. The RUP chain is taken from
    /// [`Solver::lrat_chain`] (assembled by `analyze`/`minimize`). Returns the
    /// allocated id (0 if inactive) so the caller can bind it to the stored
    /// clause via [`Solver::proof_set_clause_id`].
    pub(crate) fn proof_learn_clause(&mut self, lits: &[Lit]) -> i64 {
        if self.proof.is_none() {
            return 0;
        }
        let id = self.proof_next_id();
        let chain = if self.lrat {
            let c = core::mem::take(&mut self.lrat_ids.lrat_chain);
            // A 0 hint id means a clause/unit id was never bound – the proof
            // would be un-checkable. Catch it early in debug builds.
            debug_assert!(
                !c.contains(&0),
                "zero-id hint in derived clause {} (lits={:?})",
                id,
                lits.iter().map(|l| l.to_dimacs()).collect::<Vec<_>>()
            );
            c
        } else {
            Vec::new()
        };
        if lits.len() == 1 {
            let unit = lits[0].to_dimacs();
            self.proof_set_unit_id(unit, id);
            if let Some(proof) = &mut self.proof {
                proof.add_derived_unit_clause(id, unit, &chain);
            }
        } else {
            let dimacs: SmallVec<[i32; 16]> = lits.iter().map(|l| l.to_dimacs()).collect();
            if let Some(proof) = &mut self.proof {
                proof.add_derived_clause(id, false, &dimacs, &chain);
            }
        }
        id
    }

    /// Emit a clause *strengthen* (in-place shortening) as a proof event: add a
    /// fresh derived clause with the kept literals, then delete the old clause,
    /// finally rebind the stored clause's LRAT id to the new one
    /// (`c->id = new_id` in upstream's `strengthen_clause`). The RUP chain is
    /// empty – used by vivification, which proves the shorter clause is
    /// RUP-derivable but does not currently expose its antecedents.
    pub(crate) fn proof_strengthen_clause(&mut self, cid: ClauseId, kept: &[Lit]) {
        if self.proof.is_none() {
            return;
        }
        let old_id = self.proof_clause_id(cid);
        let kept_dimacs: SmallVec<[i32; 8]> = kept.iter().map(|l| l.to_dimacs()).collect();
        let old_dimacs: SmallVec<[i32; 8]> = self
            .clauses
            .get(cid)
            .map(|c| c.lits.iter().map(|l| l.to_dimacs()).collect())
            .unwrap_or_default();
        let new_id = self.proof_next_id();
        // RUP chain for the strengthened clause: under-proof call sites
        // guarantee every dropped literal is falsified by a level-0 unit,
        // so under the negation of `kept` those units falsify the dropped
        // literals and the OLD clause becomes unit (or conflicting) on the
        // kept ones – an empty chain is unverifiable by a checker that
        // only replays hints (found on 6s167 --bve, 2026-09-02). Dropped
        // literals without a recorded unit (vivify's non-level-0 drops –
        // that path never runs under proofs) keep the historical
        // empty-chain emission.
        let mut chain: SmallVec<[i64; 8]> = SmallVec::new();
        for &lit in old_dimacs.iter() {
            if !kept_dimacs.contains(&lit) {
                let uid = self.proof_unit_id_get_or_zero(-lit);
                if uid == 0 {
                    chain.clear();
                    break;
                }
                chain.push(uid);
            }
        }
        if !chain.is_empty() || old_dimacs.iter().all(|l| kept_dimacs.contains(l)) {
            chain.push(old_id);
        }
        if let Some(proof) = &mut self.proof {
            proof.strengthen_clause(new_id, false, &kept_dimacs, &chain);
            proof.delete_clause(old_id, false, &old_dimacs);
        }
        self.proof_set_clause_id(cid, new_id);
    }

    /// Emit a **self-subsuming-resolution** strengthen (`subsume_round`'s
    /// arm): the strengthened clause `kept = c \ {lits[idx]}` is the
    /// resolvent of `c` with `subsumer` on the dropped literal's variable.
    /// RUP chain: `[c id, subsumer id]` – under `¬kept` every `subsumer`
    /// literal except the flipped one is false (the subsumer's other
    /// literals all occur in `kept`), so the subsumer is unit on it,
    /// propagation falsifies the dropped literal, and `c` conflicts.
    /// Returns `false` (emitting nothing) when a parent's LRAT id is
    /// unbound – the caller then skips the strengthen entirely (weaker
    /// elimination, never an unverifiable chain).
    pub(crate) fn proof_strengthen_clause_res(
        &mut self,
        cid: ClauseId,
        subsumer: ClauseId,
        lits: &[Lit],
        idx: usize,
    ) -> bool {
        if self.proof.is_none() {
            return true;
        }
        let old_id = self.proof_clause_id(cid);
        let sub_id = self.proof_clause_id(subsumer);
        if old_id == 0 || sub_id == 0 {
            return false;
        }
        let kept_dimacs: SmallVec<[i32; 8]> = lits
            .iter()
            .enumerate()
            .filter(|&(i, _)| i != idx)
            .map(|(_, &l)| l.to_dimacs())
            .collect();
        let old_dimacs: SmallVec<[i32; 8]> = lits.iter().map(|l| l.to_dimacs()).collect();
        let new_id = self.proof_next_id();
        let chain: SmallVec<[i64; 4]> = SmallVec::from_slice(&[old_id, sub_id]);
        if let Some(proof) = &mut self.proof {
            proof.strengthen_clause(new_id, false, &kept_dimacs, &chain);
            proof.delete_clause(old_id, false, &old_dimacs);
        }
        self.proof_set_clause_id(cid, new_id);
        true
    }

    /// Emit a clause deletion by stored-clause id, reading its literals before
    /// the clause is detached (no-op when proof logging is off or the clause is
    /// already gone). For LRAT the deletion is keyed by the clause's LRAT id;
    /// for DRAT it is keyed by the literal set.
    pub(crate) fn drat_delete(&mut self, clause_id: ClauseId) {
        if self.proof.is_none() {
            return;
        }
        self.debug_check_proof_holds(clause_id);
        let lits: Option<SmallVec<[Lit; 8]>> = self
            .clauses
            .get(clause_id)
            .filter(|c| !c.deleted)
            .map(|c| c.lits.iter().copied().collect());
        let Some(lits) = lits else { return };
        let dimacs: SmallVec<[i32; 8]> = lits.iter().map(|l| l.to_dimacs()).collect();
        let id = self.proof_clause_id(clause_id);
        if let Some(proof) = &mut self.proof {
            proof.delete_clause(id, false, &dimacs);
        }
    }

    /// Emit a clause deletion by an explicit literal set (used when a clause is
    /// strengthened in place and its pre-strengthening form must be retired).
    pub(crate) fn drat_delete_lits(&mut self, lits: &[Lit]) {
        if self.proof.is_none() {
            return;
        }
        let dimacs: SmallVec<[i32; 8]> = lits.iter().map(|l| l.to_dimacs()).collect();
        // Best-effort id: a unit's id is recoverable from the unit table.
        let id = if lits.len() == 1 {
            self.proof_unit_id_get_or_zero(lits[0].to_dimacs())
        } else {
            0
        };
        if let Some(proof) = &mut self.proof {
            proof.delete_clause(id, false, &dimacs);
        }
    }

    /// Emit the empty clause (unconditional UNSAT). For LRAT this first builds
    /// the empty clause's RUP chain from the current conflict.
    pub(crate) fn drat_emit_empty(&mut self, conflict: Option<ClauseId>) {
        if self.proof.is_none() || self.lrat_ids.lrat_finalized {
            return;
        }
        if self.lrat {
            self.build_chain_for_empty(conflict);
        }
        self.finalize_empty_clause();
    }

    /// Emit the empty clause whose derivation is seeded by an explicit,
    /// already-fully-falsified clause given as literals + its LRAT `final_id`.
    ///
    /// This is the `add_clause`-level counterpart of [`Self::drat_emit_empty`]:
    /// the contradiction is detected *before* the offending clause is attached
    /// to the clause database (so no `ClauseId` exists yet for
    /// [`Self::build_chain_for_empty`] to read), but the clause is fully
    /// falsified at decision level 0 – every literal's negation is a level-0
    /// unit with a known LRAT id – so the RUP chain is simply
    /// `[unit id of each literal's negation] ++ [final_id]`, which is exactly
    /// what `build_chain_for_empty(Some(cid))` computes for a stored clause.
    /// Faithful port of v0.3.2's `lrat_emit_empty_from(seed_lits, final_id)`;
    /// v0.3.2's general `lrat_build_hint_chain` reduces to this same chain for
    /// a level-0-falsified clause (no deeper antecedents to recurse into).
    pub(crate) fn drat_emit_empty_from_seed(&mut self, seed_lits: &[Lit], final_id: i64) {
        if self.proof.is_none() || self.lrat_ids.lrat_finalized {
            return;
        }
        if self.lrat {
            // Parsing can find a conflict before solve() flushes its implied
            // units. Their ids must exist before the empty clause cites them.
            // This clause ends the proof, so allocating derived ids now cannot
            // interrupt the still-open original prefix of a live proof.
            self.flush_pending_parse_units();
            // Same per-literal walk as `build_chain_for_empty`, but driven by
            // the explicit seed literals + id rather than a stored ClauseId.
            debug_assert!(
                self.lrat_ids.lrat_chain.is_empty(),
                "lrat_chain must be clean before seeding the empty-clause chain"
            );
            for lit in seed_lits {
                // `lit` is falsified; its negation is the level-0 unit fixing it.
                self.lrat_ids
                    .lrat_chain
                    .push(self.proof_unit_id(lit.negate().to_dimacs()));
            }
            self.lrat_ids.lrat_chain.push(final_id);
        }
        self.finalize_empty_clause();
    }

    /// Shared tail of the two empty-clause emitters above: allocate the id,
    /// drain `lrat_chain` as the RUP hints (empty for DRAT-only), append the
    /// derived empty clause, and mark the proof finalized so every subsequent
    /// proof hook is a no-op.
    pub(crate) fn finalize_empty_clause(&mut self) {
        let id = self.proof_next_id();
        let chain = if self.lrat {
            core::mem::take(&mut self.lrat_ids.lrat_chain)
        } else {
            Vec::new()
        };
        if let Some(proof) = &mut self.proof {
            proof.add_derived_empty_clause(id, &chain);
        }
        self.lrat_ids.lrat_chain.clear();
        // The empty clause finalizes the proof: no further additions can
        // affect verification (a checker stops reading at the empty clause),
        // and a caller reusing the solver must not keep appending to a
        // concluded proof. Mirrors v0.3.2's finalization. Flush immediately
        // so a caller that reads the proof file before dropping the solver
        // (and so before BufWriter's drop-flush) sees the concluded proof –
        // matches v0.3.2's `writer.flush()` in `lrat_emit_empty_from`.
        self.flush_proof();
        self.lrat = false;
        self.lrat_ids.lrat_finalized = true;
    }
}
