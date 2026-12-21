//! `TheoryManager`: the combine half of the implementation, split out of the
//! parent module so that file holds the struct, the configuration and
//! construction only (issue #64).

use super::*;

impl<'a> TheoryManager<'a> {
    /// Array read-over-write theory propagation (Stage 5 of
    /// `agent/memory/handoffs/2026-09-array-theory-plan.md`): for every indexed
    /// `select(store(b, i, v), j)`:
    ///   * read-over-write-SAME: if `i = j` in EUF, the axiom forces
    ///     `select = v`;
    ///   * read-over-write-DIFFERENT: if `i ≠ j` is a *proven* disequality, the
    ///     axiom forces `select = select(b, j)` (the `select(b, j)` term is
    ///     pre-created at encode time – see `ArrayTheory::add_row_target` –
    ///     because this pass holds `&TermManager` and cannot `mk_select`).
    ///
    /// Merge the consequence in EUF; if that exposes a contradiction with an
    /// asserted disequality, return the conflict.  SOUND: it only ever merges
    /// a term with the value the array axiom *proves* it equals, so it can
    /// only strengthen, never fabricate.  Two-phase (collect with shared EUF
    /// reads, then merge) so the `&mut check_conflicts` does not alias the
    /// index iteration.
    pub(crate) fn propagate_array_read_over_write(&mut self) -> Option<TheoryCheckResult> {
        let mut to_merge: Vec<(TermId, TermId)> = Vec::new();
        for (_array, select_term) in self.array_theory.select_entries() {
            let Some((store_idx, read_idx, store_val, base_read)) =
                self.array_theory.row_target(select_term)
            else {
                continue;
            };
            let (Some(ni), Some(nj)) = (
                self.theories.euf().term_to_node(store_idx),
                self.theories.euf().term_to_node(read_idx),
            ) else {
                continue;
            };
            if self.theories.euf().are_equal_immutable(ni, nj) {
                to_merge.push((select_term, store_val));
            } else if self.theories.euf().are_proven_disequal(ni, nj) {
                to_merge.push((select_term, base_read));
            }
        }
        for (lhs, rhs) in to_merge {
            let (Some(nl), Some(nr)) = (
                self.theories.euf().term_to_node(lhs),
                self.theories.euf().term_to_node(rhs),
            ) else {
                continue;
            };
            if self.theories.euf().are_equal_immutable(nl, nr) {
                continue;
            }
            let _ = self.theories.euf().merge(nl, nr, lhs);
            if let Some(conflict_terms) = self.theories.euf().check_conflicts() {
                return Some(self.conflict_from_terms(&conflict_terms));
            }
        }
        None
    }

    /// Array extensionality theory propagation (Stage 5): for each array
    /// equality atom `(= a b)` whose operands are PROVEN disequal (`a ≠ b`)
    /// while the witness reads `select(a, k)` and `select(b, k)` are EUF-equal,
    /// extensionality forces `a = b` – a contradiction.  Return the conflict.
    /// SOUND: fires only on a real `a = b` derivation (reads equal at the
    /// witness) contradicting an asserted `a ≠ b`.
    pub(crate) fn check_array_extensionality(&mut self) -> Option<TheoryCheckResult> {
        for &(a, b, _k, sa, sb) in self.array_theory.ext_witnesses() {
            let (Some(na), Some(nb)) = (
                self.theories.euf().term_to_node(a),
                self.theories.euf().term_to_node(b),
            ) else {
                continue;
            };
            if !self.theories.euf().are_proven_disequal(na, nb) {
                continue;
            }
            let (Some(nsa), Some(nsb)) = (
                self.theories.euf().term_to_node(sa),
                self.theories.euf().term_to_node(sb),
            ) else {
                continue;
            };
            if !self.theories.euf().are_equal_immutable(nsa, nsb) {
                continue;
            }
            // `a ≠ b` (asserted) but `select(a, k) = select(b, k)` (EUF), so by
            // extensionality `a = b`: contradiction.  The conflict clause is
            // the explanation of `select(a, k) = select(b, k)`.
            let terms = self.theories.euf().explain_eq(nsa, nsb);
            return Some(self.conflict_from_terms(&terms));
        }
        None
    }

    /// Propagate EUF-derived equalities to the arithmetic solver.
    ///
    /// When EUF fires congruence closure and derives `f(x) = f(y)` because
    /// `x = y` was asserted, the arithmetic solver is unaware of this equality.
    /// This method gathers all arithmetic terms from `var_to_parsed_arith`,
    /// looks each one up in EUF (via `term_to_node`), and for any pair whose
    /// EUF nodes are in the same equivalence class asserts `t1 - t2 = 0` into
    /// the arithmetic solver.
    ///
    /// Note: `euf.intern(t)` uses the `term_to_node` map first, so it correctly
    /// returns the shared node index even when two distinct term IDs (e.g.
    /// `f_x_term` and `f_y_term`) were mapped to the same node via congruence
    /// during `intern_app`.
    ///
    /// The equality crosses a theory boundary, so it must arrive at the tableau
    /// with an **explanation**: `ArithSolver` stores one `TermId` per assertion
    /// and the only term ids available here – `t1`, `t2` – name no literal, so a
    /// conflict resting on the equality would be blamed on the arithmetic atoms
    /// alone.  We therefore ask congruence closure why `t1 = t2` holds
    /// ([`EufSolver::explain_eq`]) and record that answer under the tag `t1` in
    /// `derived_reason_justifications`, where `terms_to_conflict_clause` expands
    /// it back into literals.  An equality congruence closure cannot explain is
    /// not propagated at all: losing a propagation costs completeness, asserting
    /// an unexplainable fact costs soundness.
    pub(crate) fn propagate_euf_equalities_to_arith(
        &mut self,
        dedup: &mut FxHashSet<(TermId, TermId)>,
    ) -> TheoryCheckResult {
        // Collect every unique term ID that appears in any parsed arithmetic
        // constraint.  These are the terms the arithmetic solver knows about.
        // Membership goes through a set: the Vec scan was O(terms^2) per
        // call, and this runs on every theory check (16% of a 4 000-term
        // QF_LIA run). The set preserves the Vec's insertion order, so the
        // class representatives below are unchanged.
        let mut arith_terms: Vec<TermId> = Vec::new();
        let mut arith_seen: FxHashSet<TermId> = FxHashSet::default();
        for parsed in self.tables.var_to_parsed_arith.values() {
            for &(term, _coef) in &parsed.terms {
                if arith_seen.insert(term) {
                    arith_terms.push(term);
                }
            }
        }

        // Incremental: group arith terms by EUF equivalence-class root and only
        // consider pairs *within* a class.  The old O(n^2) all-pairs scan (most
        // pairs are in different EUF classes and can never be equal) dominated
        // runtime on QF_UFLIA, where this runs once per full SAT assignment.
        // The class index skips the cross-class pairs for free; `dedup` avoids
        // re-asserting a pair already sent to Arith this call.
        let mut classes: FxHashMap<u32, Vec<TermId>> = FxHashMap::default();
        for term in &arith_terms {
            let Some(node) = self.theories.euf().term_to_node(*term) else {
                continue;
            };
            let root = self.theories.euf().find(node);
            classes.entry(root).or_default().push(*term);
        }

        for members in classes.values() {
            if members.len() < 2 {
                continue;
            }
            // Representative chain, not all pairs: every member is asserted
            // equal to the FIRST member, which transitively equates the whole
            // class in the tableau (t_i − t_0 = 0 pins every t_i to t_0).
            // Asserting all C(k,2) pairs instead built C(k,2) permanent rows
            // per class – on class-heavy inputs (bofill/cmodels scheduling,
            // where one EUF class can hold hundreds of arith terms) that
            // ballooned the tableau past 100k rows for a ~250-constraint
            // problem and every pivot/check walked it all.
            let rep = members[0];
            for &member in &members[1..] {
                let (mut t1, mut t2) = (rep, member);
                if t1 > t2 {
                    core::mem::swap(&mut t1, &mut t2);
                }
                if !dedup.insert((t1, t2)) {
                    continue;
                }
                // EUF has derived t1 = t2 (same class). Assert the equality
                // into the arithmetic solver.  (Batched: no per-equality
                // solve; the caller runs one check after this pass, and
                // the row's reason ids carry precise attribution.)
                self.assert_explained_equality(t1, t2);
            }
        }

        TheoryCheckResult::Sat
    }

    /// Assert an EUF-derived equality `t1 = t2` into the arithmetic solver,
    /// carrying the explanation that justifies it.
    ///
    /// This is the single crossing point between congruence closure and the
    /// tableau, and the only place allowed to tag an arithmetic assertion with a
    /// term that names no literal.  It upholds two invariants:
    ///
    /// * an equality congruence closure cannot explain is **not propagated** –
    ///   skipping it only costs completeness, whereas asserting an unexplainable
    ///   fact makes every conflict that uses it unsound;
    /// * an equality that *is* propagated has its explanation recorded under the
    ///   tag `t1`, so [`Self::terms_to_conflict_clause`] can expand the tag back
    ///   into the literals it stands for.
    ///
    /// Idempotent per theory scope: a pair already asserted at this scope is
    /// skipped (see `asserted_arith_eqs`), so the repeated Nelson-Oppen rounds
    /// and `final_check` calls that rediscover the same EUF merge never
    /// duplicate its tableau rows.
    ///
    /// Does **not** run `arith.check()` itself: every caller batch-asserts a
    /// set of equalities and then runs one check for the whole batch
    /// (the row's own reason ids carry the precise conflict attribution, so
    /// batching loses no core minimality).
    pub(crate) fn assert_explained_equality(&mut self, t1: TermId, t2: TermId) {
        let key = if t1 < t2 { (t1, t2) } else { (t2, t1) };
        if self.memo.asserted_arith_eqs.contains(&key) {
            return;
        }

        let (Some(n1), Some(n2)) = (
            self.theories.euf().term_to_node(t1),
            self.theories.euf().term_to_node(t2),
        ) else {
            return;
        };

        // `n1 == n2` means the two term ids were hash-consed onto one node, so
        // the equality is structural and rests on no assertion.  An empty
        // explanation for *distinct* nodes means no proof path was found, and
        // propagating then would re-create exactly the unjustified equality this
        // whole path exists to prevent.
        let justification = self.theories.euf().explain_eq(n1, n2);
        if n1 != n2 && justification.is_empty() {
            return;
        }
        self.accounting.derived_reasons.record(t1, justification);

        self.theories.arith().assert_eq(
            &[
                (t1, Rational64::from_integer(1)),
                (t2, Rational64::from_integer(-1)),
            ],
            Rational64::from_integer(0),
            t1,
        );
        self.memo.asserted_arith_eqs.insert(key);
        self.memo.asserted_arith_eq_trail.push(key);
    }

    /// Model-based theory combination.
    ///
    /// Finds shared terms that congruence closure has put in one equivalence
    /// class while the tableau's current model gives them different values.
    /// Two terms can only disagree inside a class, so instead of the naive O(n²)
    /// all-pairs scan we bucket each shared term by its EUF representative node
    /// in a single O(n) pass and compare each later class member against the
    /// first witness.
    ///
    /// A disagreement is a *model* disagreement, not a refutation: the tableau
    /// is free to pick another model that honours the equality.  The previous
    /// implementation reported it as a conflict and built the clause from the
    /// two disagreeing terms, which asserts that those two atoms are jointly
    /// contradictory – nothing entails that.  We instead resolve the
    /// disagreement the Nelson-Oppen way: hand the (explained) equality to the
    /// tableau via [`Self::assert_explained_equality`] and let it decide, so a
    /// conflict is reported only when arithmetic really is refuted and comes
    /// with arithmetic's own core.
    pub(crate) fn model_based_combination(&mut self) -> TheoryCheckResult {
        // Sound bound propagation: resolve forced comparison atoms before the
        // model-based disagreement check.
        if let Some(props) = self.derive_arith_propagations() {
            self.accounting.statistics.theory_propagations += props.len() as u64;
            return TheoryCheckResult::Propagated(props);
        }
        // Map EUF representative node -> (witness term, its arith value) for the
        // first class member that carries a concrete arithmetic value.  Terms
        // without an arith value cannot participate in an arith disagreement and
        // are simply skipped (mirroring the old `if let (Some, Some)` guard).
        let mut witness: FxHashMap<u32, (TermId, Rational64)> = FxHashMap::default();
        let mut asserted_any = false;

        // `term_to_var` is a hash map, so iterate in term-id order: which member
        // of a class becomes the witness – and hence which equality is asserted
        // – must not depend on hash iteration order.
        let mut shared_terms: Vec<TermId> = self.tables.term_to_var.keys().copied().collect();
        shared_terms.sort_unstable_by_key(|t| t.raw());
        for term in shared_terms {
            let Some(value) = self.theories.arith().value(term) else {
                continue;
            };
            // `intern` returns the existing node (or creates one, matching the
            // previous behaviour), and `find` yields its equivalence-class root.
            let node = self.theories.euf().intern(term);
            let rep = self.theories.euf().find(node);

            match witness.get(&rep) {
                Some(&(prev_term, prev_value)) => {
                    if prev_value != value {
                        self.assert_explained_equality(prev_term, term);
                        asserted_any = true;
                    }
                }
                None => {
                    witness.insert(rep, (term, value));
                }
            }
        }

        // One batched feasibility check for every equality asserted above.
        if asserted_any {
            use nixie_theories::Theory;
            if let Ok(nixie_theories::TheoryCheckResult::Unsat(conflict_terms)) =
                self.theories.arith().check()
            {
                return self.conflict_from_terms(&conflict_terms);
            }
        }

        // ======== arith → EUF: tentative arrangement (non-convex combination) ========
        //
        // The entailed-equality pass in `nelson_oppen_combine` merges only
        // pairs arithmetic *proves* equal.  When a refutation instead needs
        // the model-suggested arrangement – two interface terms the tableau
        // merely co-locates (equal UF arguments whose congruent results a
        // negated `=` atom keeps apart) – that merge never happens,
        // congruence never fires, and a full assignment whose arrangement was
        // never jointly checked gets accepted: the pete false-SATs (see
        // `agent/memory/studies/2026-08-arithmetic-negated-atoms-false-sat.md`).
        //
        // For each model-equal, EUF-distinct interface pair, merge
        // tentatively inside a scope.  A conflict proves `C ⊢ x ≠ y` for the
        // currently-true facts C (the conflict core minus the tentative
        // edge's own tag); that **derived disequality** is asserted at the
        // current scope with C recorded as its justification, so congruence
        // stops re-proposing the refuted arrangement and any later conflict
        // citing the edge expands back to C.  Sound because C is exactly the
        // proof's other premises (see the tag-collision note in the helper);
        // incomplete because refutations needing several merges at once are
        // not explored.
        self.arrange_model_equal_pairs();

        TheoryCheckResult::Sat
    }

    /// The tentative-arrangement round described on
    /// [`Self::model_based_combination`].  Best-effort and scoped: every
    /// tentative merge lives in its own EUF scope and is popped before the
    /// next pair, so the round never leaves partial merges behind.
    pub(crate) fn arrange_model_equal_pairs(&mut self) {
        use nixie_theories::Theory;

        if self.round.has_array_ops && !self.is_dl_family {
            self.check_array_numeric_partition();
            return;
        }

        // Scoped to the validated family (QF_UFIDL/UFIDL), mirroring the
        // `is_dl_family` gate on bound propagation: on wider inputs the
        // refinement loop can move a search that main answers correctly onto
        // a trajectory that reaches a *different* unchecked arrangement
        // (QF_UFLIA wisas: main `unsat`, with the round `sat` – the round
        // found no refutation for wisas's shape, so it only perturbed the
        // search).  Widen only after that shape is covered.
        if !self.is_dl_family {
            return;
        }

        // Candidate set: interface terms that are UF arguments, grouped by
        // their current arithmetic model value (the same grouping
        // `nelson_oppen_combine`'s model-equal probe uses).
        let uf_args = self.theories.euf().app_argument_terms();
        let mut by_val: FxHashMap<(Rational64, nixie_core::SortId), Vec<TermId>> =
            FxHashMap::default();
        // Group over the UF ARGUMENT terms themselves, not their
        // intersection with `arith.interface_terms()`: an argument that is
        // only ever used under the application (e.g. `ifield impl.fdi0`,
        // never an arithmetic operand) is exactly the term whose model
        // collapse must reach the arrangement – the UCLID-pred class hung
        // on this filter (`fdi0 = emi0 = 0` in the tableau, both absent
        // from the interface list, the split never proposed).
        for &t in &uf_args {
            // Same value chain as `build_model`'s pinning: an argument the
            // tableau left free can still carry the difference-logic
            // solver's basis value – grouping only on `arith.value` left
            // those invisible to the arrangement (the UCLID-pred class:
            // all three arguments read 0 from the DL basis, no group, no
            // split, and the final model printed them collapsed).
            let v = self.theories.arith().value(t).or_else(|| {
                self.theories
                    .diff()
                    .dense_value(t)
                    .map(Rational64::from_integer)
                    .or_else(|| self.theories.diff().sparse_value_of(t))
            });
            if let Some(v) = v
                && let Some(sort) = self.manager.get(t).map(|tm| tm.sort)
            {
                let e = by_val.entry((v, sort)).or_default();
                if !e.contains(&t) {
                    e.push(t);
                }
            }
        }

        const MAX_PAIRS: usize = 64;
        let mut probed = 0usize;
        'groups: for terms in by_val.values() {
            if terms.len() < 2 {
                continue;
            }
            for i in 0..terms.len() {
                for j in (i + 1)..terms.len() {
                    if probed >= MAX_PAIRS {
                        break 'groups;
                    }
                    probed += 1;
                    let (x, y) = (terms[i], terms[j]);

                    // Existing nodes only: interning here would perturb node
                    // creation order (explanation iteration order → conflict
                    // clause tie-breaking → search trajectory) even when the
                    // round derives nothing, flipping unrelated verdicts
                    // (wisas).  A pair without EUF presence is skipped.
                    let (Some(nx), Some(ny)) = (
                        self.theories.euf().term_to_node(x),
                        self.theories.euf().term_to_node(y),
                    ) else {
                        continue;
                    };
                    if self.theories.euf().are_equal_immutable(nx, ny)
                        || self.theories.euf().are_proven_disequal(nx, ny)
                    {
                        continue;
                    }

                    // Tag for the tentative edge (and, on refutation, for the
                    // derived disequality).  It must name no *existing*
                    // derived-equality justification: filtering the tag back
                    // out of the conflict core assumes every occurrence is
                    // this edge's, so a tag that also justifies another edge
                    // would silently drop that premise from C and let the
                    // asserted diseq claim more than was derived.
                    let tag = [x, y, self.tables.zero_term]
                        .into_iter()
                        .find(|t| self.accounting.derived_reasons.literals(*t).is_none());
                    let Some(tag) = tag else { continue };

                    self.theories.euf().push();
                    let _ = self.theories.euf().merge(nx, ny, tag);
                    let conflict = self.theories.euf().check_conflicts();
                    self.theories.euf().pop();

                    let Some(core) = conflict else {
                        // POSITIVE half (2026-08-29): the merge is
                        // arrangement-consistent – the model collapsed `x`
                        // and `y`, but the core never DECIDED them, so the
                        // candidate can still print divergent values for
                        // applications whose arguments collided (the
                        // UCLID-pred wrong-model class).  Push the pair as
                        // a care-split – the same channel the disequality
                        // branch uses – so CDCL commits the equality either
                        // way: `true` merges the applications in congruence
                        // closure (conflicting incompatible downstream
                        // commitments), `false` separates the arguments in
                        // the tableau.  The merge itself stays a DECISION;
                        // only the split is asserted.
                        self.arrangement_splits.push((x, y));
                        continue;
                    };
                    // C = the proof's premises minus the tentative edge
                    // itself: `C ⊢ x ≠ y` with every C premise currently
                    // true, so the derived diseq holds for exactly as long
                    // as the scope it is asserted at.
                    let justification: Vec<TermId> =
                        core.into_iter().filter(|t| *t != tag).collect();
                    self.accounting.derived_reasons.record(tag, justification);
                    self.theories.euf().assert_diseq(nx, ny, tag);
                    self.arrangement_splits.push((x, y));
                    self.accounting.statistics.theory_propagations += 1;
                }
            }
        }
        // ======== Phase 2: the full model arrangement. ========
        //
        // Phase 1 refutes pairs one merge at a time and misses refutations
        // that need several merges simultaneously (congruence fires only
        // once a whole group of model-equal arguments is merged).  So also
        // accumulate ALL candidate merges in one scope and check once.  A
        // conflict there proves the *conjunction* of the merged equalities
        // is incompatible with the current facts – no per-pair diseq is
        // derivable (soundness), but requesting `(= x y)` atoms for the
        // merged pairs lets the next search DECIDE the arrangement, where a
        // true polarity merges through `process_constraint` and the conflict
        // becomes an ordinary learned clause over existing atoms.
        //
        // The requested set is a superset of the proof's actual needs (we
        // cannot attribute the conflict to individual merges without
        // per-edge tags); over-approximating is sound – an internalized
        // equality atom is a pure branching dimension, never a constraint –
        // and bounded by the cap.
        {
            // COMPLETE arrangement: per value-group, merge a spanning
            // CHAIN (consecutive terms) instead of enumerating pairs.
            // A chain realizes the same partition as all-pairs merging at
            // O(group) cost, so there is no cap and no truncation.  The
            // previous 64-pair / 32-merge caps left the arrangement
            // dependent on FxHashMap group order: the fatal pair of a
            // false candidate was probed only against other partners and
            // never against each other, its split atom was never
            // internalized, and the candidate escaped as `sat` – reachable
            // by any clause-DB perturbation that shifted term ids (measured
            // on pete/cxs-bp under trie-vivify; root cause of the
            // trajectory-dependent false-SAT class).
            let mut merged: Vec<(TermId, TermId)> = Vec::new();
            self.theories.euf().push();
            for terms in by_val.values() {
                let mut prev: Option<TermId> = None;
                for &t in terms.iter() {
                    let Some(pt) = prev else {
                        prev = Some(t);
                        continue;
                    };
                    let (Some(np), Some(nt)) = (
                        self.theories.euf().term_to_node(pt),
                        self.theories.euf().term_to_node(t),
                    ) else {
                        prev = Some(t);
                        continue;
                    };
                    if self.theories.euf().are_equal_immutable(np, nt)
                        || self.theories.euf().are_proven_disequal(np, nt)
                    {
                        prev = Some(t);
                        continue;
                    }
                    let _ = self.theories.euf().merge(np, nt, pt);
                    merged.push((pt, t));
                    prev = Some(t);
                }
            }
            let mut conflicted = self.theories.euf().check_conflicts().is_some();
            if !conflicted && !merged.is_empty() {
                // Cross-theory joint check: congruence may have collapsed
                // applications whose PINNED values (equalities with
                // constants) disagree only in arithmetic – invisible to
                // `check_conflicts`, which sees no EUF disequality between
                // the constants.  Group the arith-valued shared terms by
                // their (now merged) EUF class and let a scoped tableau
                // check refute the arrangement (wisas shape).
                conflicted = self.arrangement_cross_check_arith();
            }
            self.theories.euf().pop();
            if conflicted {
                self.arrangement_splits.extend(merged);
            }
        }
    }

    /// Cross-theory joint check for the tentative arrangement: group every
    /// arith-valued shared term by its current EUF class and assert one
    /// equality per class-disagreement into a scoped tableau; `Unsat` proves
    /// the arrangement is jointly inconsistent (congruence + arithmetic).
    /// Runs INSIDE the arrangement scope: the caller pops the EUF side, this
    /// helper pops its own arith scope.
    pub(crate) fn arrangement_cross_check_arith(&mut self) -> bool {
        use nixie_theories::Theory;
        let mut witness: FxHashMap<u32, (TermId, Rational64)> = FxHashMap::default();
        let mut pending: Vec<(TermId, TermId)> = Vec::new();
        // Deterministic order (see `model_based_combination`'s note).
        let mut shared_terms: Vec<TermId> = self.tables.term_to_var.keys().copied().collect();
        shared_terms.sort_unstable_by_key(|t| t.raw());
        for term in shared_terms {
            let Some(value) = self.theories.arith().value(term) else {
                continue;
            };
            let Some(node) = self.theories.euf().term_to_node(term) else {
                continue;
            };
            let rep = self.theories.euf().find(node);
            match witness.get(&rep) {
                Some(&(prev, prev_value)) => {
                    if prev_value != value {
                        pending.push((prev, term));
                    }
                }
                None => {
                    witness.insert(rep, (term, value));
                }
            }
        }
        if pending.is_empty() {
            return false;
        }
        self.theories.arith().push();
        for (a, b) in pending {
            self.theories.arith().assert_eq(
                &[
                    (a, Rational64::from_integer(1)),
                    (b, Rational64::from_integer(-1)),
                ],
                Rational64::from_integer(0),
                a,
            );
        }
        let unsat = matches!(
            self.theories.arith().check(),
            Ok(nixie_theories::TheoryCheckResult::Unsat(_))
        );
        self.theories.arith().pop();
        unsat
    }

    /// Drain the arrangement-split requests collected by the last
    /// [`Self::model_based_combination`] round (see `arrangement_splits`).
    #[must_use]
    /// Drain the co-located split proposals (see `colocated_split_pairs`).
    pub(crate) fn take_colocated_split_pairs(&mut self) -> Vec<(TermId, TermId)> {
        core::mem::take(&mut self.colocated_split_pairs)
    }

    pub(crate) fn take_arrangement_splits(&mut self) -> Vec<(TermId, TermId)> {
        core::mem::take(&mut self.arrangement_splits)
    }

    /// Bidirectional Nelson–Oppen combination to a fixpoint.
    ///
    /// tip's [`Self::model_based_combination`] is one direction of the equality
    /// exchange – it propagates EUF-derived equalities *into* arithmetic (two
    /// shared terms in one EUF class with different arithmetic values must be
    /// equal, so assert the equality and let the tableau refute it).  The other
    /// direction – arithmetic-**entailed** equalities propagated *into* EUF –
    /// was missing, and its absence is the source of the non-convex
    /// QF_UFLIA/QF_UFIDL false-SAT: arithmetic can force `x = y` (e.g. two
    /// `ite`-result terms both pinned to `2·t`) while EUF holds them distinct
    /// under a `distinct`/disequality, and without propagating that entailed
    /// equality the `distinct` conflict is never seen.
    ///
    /// This closes the loop: alternate the two directions until neither produces
    /// new information (bounded, since each round strictly grows the EUF merge
    /// set or the asserted-equality set), then fall back to the model-based
    /// disagreement check.  Arithmetic-entailed equalities come with their
    /// Farkas reason ([`ArithSolver::entailed_equal_reason`]) and are
    /// recorded under their tag in [`derived_reasons`], so a conflict that cites
    /// the resulting EUF merge expands back to the arithmetic atoms that forced
    /// it – the merge is a *deduction*, never a guess, so it cannot cause a
    /// false `unsat`.
    /// Model value of `t` for interface grouping: pinned constants report
    /// their pin value (true by construction; the tableau assignment may be
    /// stale between the re-pin and the next solve), everything else the
    /// arithmetic solver's current value.
    pub(crate) fn arith_value_with_pins(&self, t: TermId) -> Option<num_rational::Rational64> {
        self.tables
            .interface_const_pins
            .get(&t)
            .copied()
            .or_else(|| self.theories.arith_ref().value(t))
    }

    pub(crate) fn nelson_oppen_combine(&mut self) -> TheoryCheckResult {
        use nixie_theories::Theory;
        use nixie_theories::TheoryCheckResult as TheoryCheckResultEnum;

        // Re-pin every recorded numeric constant into arithmetic as an
        // interface term (un-purified functions' arguments and `select` /
        // `store` indices alike).  UNCONDITIONALLY: `term_to_var` survives
        // `pop` while the bounds do not, so `is_interned` cannot distinguish a
        // live pin from a popped one – and the rows are cached per linear
        // form, so re-asserting is a bound re-set on an existing row.  Each
        // pin is a tautology (`c = c`) whose reason tag names no literal; the
        // empty `DerivedReasons` explanation keeps a certificate citing it
        // contributing nothing instead of losing justification.  Without the
        // pin, no interface-equality mechanism can pair `3` with an
        // equal-valued shared `y`, congruence `f(y) = f(3)` never fires, and
        // a refutable input answers `sat` (pr30#3 class).
        for (&t, &v) in self.tables.interface_const_pins.iter() {
            self.theories.arith().assert_eq(
                &[(t, num_rational::Rational64::from_integer(1))],
                v,
                t,
            );
            self.accounting.derived_reasons.record(t, Vec::new());
        }

        const NO_MAX_ROUNDS: usize = 8;
        for _ in 0..NO_MAX_ROUNDS {
            // ======== arithmetic → EUF: propagate entailed equalities. ========
            //
            // Care graph (cvc5-style watched differences): difference-constraint
            // pairs (x − y ≤ c) + live EUF disequality operands.  No model-equal
            // filter – the probe is sound regardless and catches chain-derived
            // equalities the model-equal filter misses.
            let mut candidates: FxHashSet<(TermId, TermId)> = FxHashSet::default();
            for parsed in self.tables.var_to_parsed_arith.values() {
                if parsed.terms.len() == 2 {
                    let (t0, c0) = (parsed.terms[0].0, parsed.terms[0].1);
                    let (t1, c1) = (parsed.terms[1].0, parsed.terms[1].1);
                    let is_diff = (c0 == Rational64::from_integer(1)
                        && c1 == Rational64::from_integer(-1))
                        || (c0 == Rational64::from_integer(-1)
                            && c1 == Rational64::from_integer(1));
                    if is_diff {
                        candidates.insert(if t0 < t1 { (t0, t1) } else { (t1, t0) });
                    }
                }
            }
            for (a, b) in self.theories.euf().live_diseq_pairs() {
                candidates.insert(if a < b { (a, b) } else { (b, a) });
            }
            // Model-equal shared-term pairs: arithmetic terms the simplex
            // currently assigns the *same* value are candidates for an entailed
            // equality (e.g. two purified UF-argument proxies `v1`, `v2` both
            // pinned to `3`).  Difference-constraint pairs alone miss these, so
            // without this the congruence `f(v1) = f(v2)` never fires.  Group
            // the shared interface by arith value and add same-valued pairs
            // (capped) for the probe.  Sound: `entailed_equal_reason`
            // re-verifies entailment per pair.
            const MAX_MODEL_EQ_PAIRS: usize = 256;
            let mut by_val: FxHashMap<Rational64, Vec<TermId>> = FxHashMap::default();
            // Only UF-ARGUMENT terms can enable a congruence `f(x)=f(y)` when
            // merged, so restrict the model-equal probe set to them (the
            // purification proxies are UF arguments; UF *results*, plain
            // variables, and other arith terms are not, and probing their
            // model-equal pairs is pure overhead that times out satisfiable
            // instances).  This is the `shared` set used by the care graph.
            let uf_args = self.theories.euf().app_argument_terms();
            let interface_terms: Vec<TermId> = self.theories.arith().interface_terms().to_vec();
            for &t in &interface_terms {
                if uf_args.contains(&t) {
                    if let Some(v) = self.arith_value_with_pins(t) {
                        by_val.entry(v).or_default().push(t);
                    }
                }
            }
            let mut added_pairs = 0usize;
            for terms in by_val.values() {
                if added_pairs >= MAX_MODEL_EQ_PAIRS {
                    break;
                }
                if terms.len() < 2 {
                    continue;
                }
                'pair: for i in 0..terms.len() {
                    for j in (i + 1)..terms.len() {
                        if added_pairs >= MAX_MODEL_EQ_PAIRS {
                            break 'pair;
                        }
                        let (a, b) = (terms[i], terms[j]);
                        candidates.insert(if a < b { (a, b) } else { (b, a) });
                        added_pairs += 1;
                    }
                }
            }

            // ======== co-located care splits for the injective-map encoding ========
            //
            // The candidate loop below merges a model-equal pair only when
            // arithmetic *entails* the equality (two simplex probes).  A pair
            // the tableau merely co-locates – both constrained into the same
            // value without the equality being forced – is left unmerged, and
            // for a large `distinct`'s arguments that is a soundness exposure:
            // the encoding's `f(t_i) = m_i` atoms plus the pairwise-distinct
            // `m_i` mean EUF holds the arguments apart, so a *final* model
            // printing them equal violates the asserted `distinct` while
            // nothing refutes it during the search (the certificate gate
            // deliberately evaluates `Distinct` as undetermined).
            //
            // Z3 closes this in `theory_arith`'s final check by forcing the
            // simplex model apart; the channel nixie already has for exactly
            // this shape is the care split: internalize `(= x y)` so CDCL
            // commits the arrangement – true merges (and congruence either
            // fires usefully or the diseq side refutes it), false runs the
            // trichotomy split that separates the tableau.
            //
            // All pairs of a co-located group are proposed (capped): unlike
            // an *entailed-merge* group, separating each member from one
            // witness does NOT distinctify the rest – the tableau is free to
            // re-co-locate `x2` with `x3` while both sit apart from `x1`,
            // and the printed model stays dishonest.  The atoms are created
            // lazily, only for pairs the tableau actually co-locates, so a
            // search that keeps its arguments apart pays nothing.
            //
            // Gated on `has_injective_distinct` so no other input family's
            // search changes: without an injective encoding, co-located
            // unmerged arguments are none of this round's business (the
            // tentative-arrangement round is DL-gated for exactly that
            // reason – see the wisas note in `arrange_model_equal_pairs`).
            if self.tables.has_injective_distinct {
                // Polarity gate: propose only when some live encoding's
                // result literal is TRUE in the current (full) assignment –
                // see `injective_specs`.
                let any_result_true = self.tables.injective_specs.iter().any(|(t, _)| {
                    self.tables
                        .term_to_var
                        .get(t)
                        .is_some_and(|&v| self.assigned_pol_of(v) == Some(true))
                });
                if !any_result_true {
                    continue;
                }
                // CHAIN-shaped proposals, not a clique.  A strict
                // trichotomy row composes by transitivity (t_1 < t_2 ∧
                // t_2 < t_3 gives t_1 < t_3 in the tableau), so separating
                // each co-located group's *consecutive* members in one
                // canonical order distinctifies the whole group with k−1
                // clauses instead of C(k,2) – the difference between O(n)
                // and O(n²) total separation work, and the reason n ≥ 100
                // free-variable instances converged too slowly with the
                // clique shape.  (An *eq-decision* group needs all pairs –
                // separating everyone from one witness leaves the rest
                // free – but a *strict-row* chain does not.)
                //
                // Pairs are emitted in TermId order, and the refine side
                // orients every clause's strict literals along that order,
                // so the chain is born acyclic instead of a random
                // tournament the arithmetic solver must reject cycle by
                // cycle (the failure mode `add_arith_trichotomy_clause`'s
                // orientation hint exists for – a hint gated to array
                // problems for historical reasons, hence re-created here).
                //
                // Per-round cap deliberately SMALL relative to what a chain
                // needs: the cap bounds digestion, and a chain of ≤ n−1
                // consistently-oriented clauses measurably digests where a
                // same-size clique of redundant pairs derailed the
                // re-descent.
                const MAX_COLOCATED_SPLIT_PROPOSALS: usize = 256;
                // Measured activation scope: with the polarity-stamp bug
                // fixed above, this machinery engages on every asserted
                // injective-`distinct` – and on ARRAY-bearing instances
                // that measured negative (memory-alias large: conflicts
                // 4695 → 5051, decisions 1.35 M → 2.75 M; the arrangement
                // atoms it mints churn the same search the array
                // refinement walks), while pure-distinct inputs decide
                // trivially either way.  Scope it to the constituency its
                // chain shape was measured on.
                if !self.round.has_array_ops {
                    let mut proposed = 0usize;
                    'groups: for terms in by_val.values() {
                        if terms.len() < 2 {
                            continue;
                        }
                        let mut chain: Vec<TermId> = terms.clone();
                        chain.sort_unstable_by_key(|t| t.raw());
                        for w in chain.windows(2) {
                            if proposed >= MAX_COLOCATED_SPLIT_PROPOSALS {
                                break 'groups;
                            }
                            let (a, b) = (w[0], w[1]);
                            let (na, nb) =
                                (self.theories.euf().intern(a), self.theories.euf().intern(b));
                            if self.theories.euf().are_equal(na, nb) {
                                continue;
                            }
                            // `a.raw() < b.raw()` by the sort; the key is the pair.
                            if self.colocated_split_proposed.insert((a, b)) {
                                self.colocated_split_pairs.push((a, b));
                                proposed += 1;
                            }
                        }
                    }
                }
            }
            // The tight difference constraints prove a class of the
            // candidate equalities outright – a cycle of `≤` bounds, a
            // closed tight path – in one graph per round, where the probe
            // below costs two simplex checks per pair and up to the
            // candidate cap per round (issue #118).  The graph is rebuilt
            // from the facts active now, so a popped edge leaves it.
            let mut tight = self.build_tight_graph();
            let mut merged_any = false;
            for &(x, y) in &candidates {
                let l_node = self.theories.euf().intern(x);
                let r_node = self.theories.euf().intern(y);
                if self.theories.euf().are_equal(l_node, r_node) {
                    continue;
                }
                if let Some(reason) = self.tight_equal_reason(&mut tight, x, y) {
                    self.accounting.derived_reasons.record(x, reason);
                    let _ = self.theories.euf().merge(l_node, r_node, x);
                    merged_any = true;
                    continue;
                }
                // Cheap sound pre-filter: if the current arithmetic model
                // assigns x and y *different* values, then arithmetic does NOT
                // entail x = y -- a satisfying model exists with x != y, so the
                // equal-entailment probe (two simplex feasibility checks)
                // would return None.  Skip it.  On SAT instances nearly every
                // spurious difference-constraint / live-diseq candidate pair
                // has distinct model values, so this prunes the hundreds of
                // wasted probes per call to the handful that are model-equal.
                if let (Some(a), Some(b)) =
                    (self.arith_value_with_pins(x), self.arith_value_with_pins(y))
                {
                    if a != b {
                        continue;
                    }
                }
                // A deferred pair the model co-locates takes its split at the
                // end of this check (`propose_deferred_diseq_splits`), and
                // the search then tells arithmetic which way the pair goes.
                // Probing it here would cost two simplex checks per pair per
                // full assignment to learn that a free pair is not pinned
                // equal: on pete2/c7b_i the skip removes 937 probes, none
                // finding an entailment, and 143.5 G → 54.1 G instructions.
                // An equality arithmetic does *entail* against the asserted
                // disequality is still refuted, by the split's two branches.
                if self.deferred_eq_splits.contains(&(x, y)) {
                    continue;
                }
                self.accounting.statistics.equal_probes += 1;
                let Some(reason) = self.theories.arith().entailed_equal_reason(x, y) else {
                    continue;
                };
                self.accounting.derived_reasons.record(x, reason);
                let _ = self.theories.euf().merge(l_node, r_node, x);
                merged_any = true;
            }
            // cvc5 watchedVariableCannotBeZero: propagate arith-entailed
            // DISEQUALITIES.  For candidate pairs now EUF-merged (by the
            // equality loop above or by congruence), if arith forces x≠y,
            // assert the disequality in EUF → immediate conflict.
            for &(x, y) in &candidates {
                let lx = self.theories.euf().intern(x);
                let ly = self.theories.euf().intern(y);
                if !self.theories.euf().are_equal(lx, ly) {
                    continue;
                }
                let Some(reason) = self.theories.arith().entailed_disequal_reason(x, y) else {
                    continue;
                };
                self.accounting.derived_reasons.record(x, reason);
                self.theories.euf().assert_diseq(lx, ly, x);
                if let Some(conflict_terms) = self.theories.euf().check_conflicts() {
                    self.accounting.statistics.theory_conflicts += 1;
                    self.accounting.statistics.conflicts += 1;
                    if self.round.max_conflicts > 0
                        && self.accounting.statistics.conflicts >= self.round.max_conflicts
                    {
                        self.resource_exhausted = true;
                        return TheoryCheckResult::Sat;
                    }
                    return self.conflict_from_terms(&conflict_terms);
                }
                merged_any = true;
            }
            if merged_any {
                if let Some(conflict_terms) = self.theories.euf().check_conflicts() {
                    self.accounting.statistics.theory_conflicts += 1;
                    self.accounting.statistics.conflicts += 1;
                    if self.round.max_conflicts > 0
                        && self.accounting.statistics.conflicts >= self.round.max_conflicts
                    {
                        self.resource_exhausted = true;
                        return TheoryCheckResult::Sat;
                    }
                    return self.conflict_from_terms(&conflict_terms);
                }
            }
            if !merged_any {
                break;
            }

            // ---- EUF → arithmetic: the new merges may put two terms in one
            //       class with different arithmetic values; assert the equality
            //       and let the tableau refute it. ----
            let mut dedup: FxHashSet<(TermId, TermId)> = FxHashSet::default();
            let eu = self.propagate_euf_equalities_to_arith(&mut dedup);
            if let TheoryCheckResult::Conflict(_) = eu {
                self.accounting.statistics.theory_conflicts += 1;
                self.accounting.statistics.conflicts += 1;
                if self.round.max_conflicts > 0
                    && self.accounting.statistics.conflicts >= self.round.max_conflicts
                {
                    self.resource_exhausted = true;
                    return TheoryCheckResult::Sat;
                }
                return eu;
            }
            // `eu == Sat` here; any other variant would be terminal and is
            // covered by returning it directly.
            if !matches!(eu, TheoryCheckResult::Sat) {
                return eu;
            }
            match self.theories.arith().check() {
                Ok(TheoryCheckResultEnum::Sat) => {
                    // continue to the next arith→EUF round
                }
                Ok(TheoryCheckResultEnum::Unsat(conflict_terms)) => {
                    self.accounting.statistics.theory_conflicts += 1;
                    self.accounting.statistics.conflicts += 1;
                    if self.round.max_conflicts > 0
                        && self.accounting.statistics.conflicts >= self.round.max_conflicts
                    {
                        self.resource_exhausted = true;
                        return TheoryCheckResult::Sat;
                    }
                    return self.conflict_from_terms(&conflict_terms);
                }
                Ok(_) => {
                    // Arith ABSTENTION (the theory's search gave up on THIS
                    // assignment): taints only this assignment.  A later
                    // candidate checked cleanly is legitimate – the LIA
                    // branch-lemma channel may clear this via a re-solve
                    // round (see `abstention_exhausted`).  Everything else
                    // that sets `resource_exhausted` (dropped conflicts,
                    // errors, the deadline) stays sticky.
                    self.resource_exhausted = true;
                    self.abstention_exhausted = true;
                    return TheoryCheckResult::Sat;
                }
                Err(_) => {
                    self.resource_exhausted = true;
                    return TheoryCheckResult::Sat;
                }
            }
        }
        // Fixpoint reached (or round bound hit): final model-based
        // disagreement check covers any residual EUF-class/arithmetic-value
        // disagreement the entailed-equality pass did not force.
        let result = self.model_based_combination();
        if matches!(result, TheoryCheckResult::Sat) && self.propose_deferred_diseq_splits() {
            return TheoryCheckResult::Sat;
        }
        result
    }

    /// Take the solver's deferred splits for this round
    /// (`DistinctState::deferred_numeric_eq_splits`); a snapshot, see the field.
    pub(crate) fn note_deferred_eq_splits(&mut self, pairs: &FxHashSet<(TermId, TermId)>) {
        self.deferred_eq_splits = pairs.clone();
    }

    /// A deferred equality whose disequality is asserted while the
    /// arithmetic model gives both sides one value: the split is wanted,
    /// and only now is that known.  Proposed as a co-located split – the
    /// solver emits the trichotomy (`Solver::refine_colocated_splits`) and
    /// the search orders the pair.  Until the clause exists arithmetic has
    /// no word on the disequality, so a model that separates the pair
    /// needs nothing; one that collides it gets the split.
    ///
    /// A side without an arithmetic value is not a separation either: the
    /// term's only constraint was this disequality's strict atom, nothing
    /// else gave it a tableau column, and the model builder would complete
    /// it with a default that the function certificate refuses (the Wisa
    /// goals `main` answers and the first deferred build did not).  Such a
    /// pair is proposed too.  Returns whether anything was proposed.
    fn propose_deferred_diseq_splits(&mut self) -> bool {
        if self.deferred_eq_splits.is_empty() {
            return false;
        }
        let mut pairs: Vec<(TermId, TermId)> = self
            .theories
            .euf()
            .live_diseq_pairs()
            .into_iter()
            .map(|(a, b)| if a < b { (a, b) } else { (b, a) })
            .filter(|pair| self.deferred_eq_splits.contains(pair))
            .collect();
        pairs.sort_unstable();
        pairs.dedup();
        const MAX_PROPOSALS: usize = 256;
        let mut proposed = 0usize;
        let mut unvalued = 0usize;
        for (a, b) in pairs {
            if proposed >= MAX_PROPOSALS {
                break;
            }
            let (va, vb) = (self.arith_value_with_pins(a), self.arith_value_with_pins(b));
            if matches!((va, vb), (Some(x), Some(y)) if x != y) {
                continue;
            }
            if va.is_none() || vb.is_none() {
                unvalued += 1;
            }
            if self.colocated_split_proposed.insert((a, b)) {
                self.colocated_split_pairs.push((a, b));
                proposed += 1;
            }
        }
        if proposed > 0 {
            tracing::debug!(
                target: "nixie_solver::eq_defer",
                "eq_defer: a final check proposes {proposed} deferred splits, {unvalued} with a side arithmetic does not value ({} deferred)",
                self.deferred_eq_splits.len()
            );
        }
        proposed > 0
    }

    /// Sound forward theory propagation of comparison atoms (bound propagation).
    ///
    /// Scans every UNASSIGNED comparison atom and, for each whose truth is
    /// forced by the current arithmetic bounds, emits a propagation with a
    /// sound all-true-atom reason.  Resolves `ite` side-conditions
    /// deductively from decided values instead of letting CDCL branch on them.
    pub(crate) fn derive_arith_propagations(&mut self) -> Option<Vec<(Lit, SmallVec<[Lit; 8]>)>> {
        const MAX_ATOMS: usize = 1024;
        if self.tables.var_to_constraint.len() > MAX_ATOMS {
            return None;
        }
        let candidates: Vec<ArithPropCandidate> = self
            .tables
            .var_to_constraint
            .iter()
            .filter_map(|(&var, _)| {
                if self.assigned_pol_of(var).is_some() {
                    return None;
                }
                // Skip equality-constrained atoms: `var_to_parsed_arith` carries
                // an `Le` placeholder for them, so probing `x <= y` and
                // propagating the equality `x = y` would be unsound (`x <= y`
                // does not force `x = y`; `x != y` is the disjunction `x<y ∨
                // x>y`, not a single comparison). See encode.rs `TermKind::Eq`.
                if matches!(
                    self.tables.var_to_constraint.get(&var),
                    Some(Constraint::Eq(..))
                ) {
                    return None;
                }
                let parsed = self.tables.var_to_parsed_arith.get(&var)?;
                let (less, strict) = match parsed.constraint_type {
                    ArithConstraintType::Lt => (true, true),
                    ArithConstraintType::Le => (true, false),
                    ArithConstraintType::Gt => (false, true),
                    ArithConstraintType::Ge => (false, false),
                };
                Some((var, parsed.terms.to_vec(), parsed.constant, less, strict))
            })
            .collect();
        let mut props: Vec<(Lit, SmallVec<[Lit; 8]>)> = Vec::new();
        for (var, terms, constant, less, strict) in candidates {
            let Some((truth, reasons)) = self
                .theories
                .arith()
                .comparison_entailed_reason(&terms, constant, less, strict)
            else {
                continue;
            };
            let mut reason_lits: SmallVec<[Lit; 8]> = SmallVec::new();
            let mut ok = true;
            for &r in &reasons {
                match self.tables.term_to_var.get(&r) {
                    Some(&rv) if self.assigned_pol_of(rv) == Some(true) => {
                        reason_lits.push(Lit::pos(rv));
                    }
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                props.push((
                    if truth { Lit::pos(var) } else { Lit::neg(var) },
                    reason_lits,
                ));
            }
        }
        if props.is_empty() { None } else { Some(props) }
    }

    /// Incremental bound propagation: forward-propagate arithmetic atoms
    /// whose polarity is *forced* by the simplex's current variable bounds.
    ///
    /// For each UNASSIGNED `Le`/`Lt`/`Ge`/`Gt` atom `e ◦ c`, derive a SOUND
    /// bound on `e` from the variable bounds (the Dutertre–de Oliveira
    /// relaxation – never tighter than the true bound), and if that bound
    /// already forces the comparison, emit the atom's literal with the
    /// bound's antecedent atoms as the reason.
    ///
    /// This is the z3 `:arith-bound-prop` analogue: cheap (`O(atoms)`, no LP
    /// solve), sound (a looser bound that still forces ⇒ genuinely forced),
    /// and the single mechanism that closes finite-domain QF_UFIDL (vhard*) –
    /// asserting `(= x k)` pins `x ∈ [k,k]`, which forces every `x ◦ c` ite
    /// condition at the *current* (low) decision level, so conflicts that the
    /// recurrence eventually triggers are detected shallowly (level ~2, like
    /// z3) instead of deep (level ~96).
    ///
    /// `tighten = true` runs [`Simplex::propagate_bounds`] first, so a bound
    /// the pass STORES through a tableau row (e.g. a recurrence) is in the
    /// simplex's bound store when the derivation reads it.  Both modes read
    /// the same two stores per variable – the prop tracker's bounds first,
    /// the simplex's own second – so they differ only when that pass stores
    /// something, and it pays a whole-tableau scan plus a re-derivation of
    /// every marked row on every arithmetic assertion.  Measured
    /// 2026-12-20: this channel is armed for QF_UFIDL alone, and there the
    /// pass stored nothing in 377 million calls, with identical search
    /// counters in the two modes on 595 of the logic's 628 cells under a
    /// budget; on `QF_UFIDL/pete2/c7idw_s` the pass was 52 % of the run's
    /// instructions (study
    /// `agent/memory/studies/2026-12-20-bound-prop-tighten-never-stores.md`).
    /// Hence `tighten = false` is the default (`NIXIE_BOUND_PROP`).
    ///
    /// Equality atoms are EXCLUDED (the `Le`-placeholder landmine: a `not(=)`
    /// disequality is the disjunction `x<y ∨ x>y`, never a single comparison –
    /// see `encode.rs`).
    pub(crate) fn derive_arith_bound_propagations(
        &mut self,
        tighten: bool,
    ) -> Option<Vec<(Lit, SmallVec<[Lit; 8]>)>> {
        use nixie_theories::arithmetic::DeltaRational;
        // Fused single pass over `var_to_parsed_arith` – no candidate
        // collection, no per-atom probes into the second map.  The
        // historical two-loop form paid, per arith assertion, a full scan of
        // `var_to_constraint` with a `var_to_parsed_arith` hash probe per
        // entry plus a `Vec` build (the dominant QF_UFIDL cost), and then a
        // SECOND probe per candidate for `.terms`; on large DL instances
        // that owned essentially the entire solve.  Everything the pass
        // reads per atom now comes from this one map entry: the
        // `eq_placeholder` flag replaces the `var_to_constraint` kind probe
        // (equality atoms carry an `Le` placeholder whose single-comparison
        // reading would be unsound – see `encode.rs` `TermKind::Eq`), and
        // the terms are borrowed directly instead of copied.
        if self.tables.var_to_parsed_arith.is_empty() {
            return None;
        }
        // Event-driven occurrence index (issue #149, z3 `m_unassigned_bounds[v]`):
        // built once per `TheoryManager` from the frozen `var_to_parsed_arith`
        // map.  Instead of scanning every undecided inequality atom on every
        // arithmetic assertion, we drain only the terms whose simplex or
        // prop-tracker bounds changed since the last call, gather their
        // occurrence lists (lazily compacting out permanently decided atoms),
        // deduplicate, and sort by dense atom index so the evaluated atoms and
        // emitted propagations preserve the exact original iteration order.
        let initial_seed = self.arith_bound_prop.is_none();
        let mut index = self.arith_bound_prop.take().unwrap_or_else(|| {
            self.theories.arith().set_bound_dirty_tracking(true);
            super::state::ArithBoundPropIndex::build(self.tables.var_to_parsed_arith)
        });
        // Advance the monotonic undecided cursor in O(1) amortized time to test
        // whether at least one undecided inequality atom remains before paying
        // for `tighten_tableau_bounds` (preserving the empty-worklist skip).
        {
            let stamps = &self.sat.assigned_pol_gen;
            let cur = self.sat.assigned_pol_cur;
            while index.first_undecided < index.atoms.len()
                && stamps
                    .get(index.atoms[index.first_undecided].0.index())
                    .copied()
                    == Some(cur)
            {
                index.first_undecided += 1;
            }
        }
        if index.first_undecided == index.atoms.len() {
            self.arith_bound_prop = Some(index);
            return None;
        }
        // Tighten the tableau's variable bounds ONCE (to a fixpoint) BEFORE
        // draining dirty terms so transitive bounds derived through tableau
        // rows feed the dirty queue on this very call.
        if tighten {
            self.theories.arith().tighten_tableau_bounds();
        }
        if initial_seed {
            self.theories
                .arith()
                .collect_bounded_and_drain_dirty_terms(&mut index.dirty_terms);
        } else {
            self.theories
                .arith()
                .drain_bound_dirty_terms(&mut index.dirty_terms);
        }
        if index.dirty_terms.is_empty() {
            self.arith_bound_prop = Some(index);
            return None;
        }
        index.candidates.clear();
        index.seen_cur = index.seen_cur.wrapping_add(1);
        if index.seen_cur == 0 {
            index.seen_gen.fill(0);
            index.seen_cur = 1;
        }
        let cur_gen = index.seen_cur;
        {
            let stamps = &self.sat.assigned_pol_gen;
            let cur = self.sat.assigned_pol_cur;
            for &term in &index.dirty_terms {
                let Some(list) = index.occ.get_mut(&term) else {
                    continue;
                };
                let mut i = 0;
                while i < list.len() {
                    let atom_idx = list[i] as usize;
                    let atom_var = index.atoms[atom_idx].0;
                    if stamps.get(atom_var.index()).copied() == Some(cur) {
                        list.swap_remove(i);
                        continue;
                    }
                    if index.seen_gen[atom_idx] != cur_gen {
                        index.seen_gen[atom_idx] = cur_gen;
                        index.candidates.push(atom_idx as u32);
                    }
                    i += 1;
                }
            }
        }
        if index.candidates.is_empty() {
            self.arith_bound_prop = Some(index);
            return None;
        }
        // Restore exact `var_to_parsed_arith` order so emitted propagations
        // are identical in order as well as set.
        index.candidates.sort_unstable();

        let mut props: Vec<(Lit, SmallVec<[Lit; 8]>)> = Vec::new();
        for ci in 0..index.candidates.len() {
            let atom_idx = index.candidates[ci] as usize;
            let (var, parsed) = index.atoms[atom_idx];
            if parsed.eq_placeholder {
                continue;
            }
            if self.assigned_pol_of(var).is_some() {
                continue; // already decided
            }
            // Memo stamp, read AFTER the once-per-call tighten so it names
            // the exact state the derivation below reads: an unchanged
            // bound-version sum reproduces the identical derivation (a
            // pure function of the versioned bounds – see
            // `ArithSolver::expr_bound_version`), so the atom contributes
            // nothing new and is skipped outright.
            let ver = self.theories.arith().expr_bound_version(&parsed.terms);
            if index.atom_ver[atom_idx] == Some(ver) {
                continue;
            }
            let (less, strict) = match parsed.constraint_type {
                ArithConstraintType::Lt => (true, true),
                ArithConstraintType::Le => (true, false),
                ArithConstraintType::Gt => (false, true),
                ArithConstraintType::Ge => (false, false),
            };
            let constant = parsed.constant;
            let c_dr = DeltaRational::from_rational(constant);
            // Derive the bound on `e := Σ coefᵢ·termᵢ` (the atom's LHS) by
            // passing constant = 0; `constant` is the atom's RHS THRESHOLD,
            // compared below, NOT part of the expression.  (Passing `constant`
            // here would fold the threshold into the expression and make the
            // check read `e + c ○ c` ≡ `e ○ 0` – a soundness bug for any atom
            // with a non-zero threshold.)  The `&parsed.terms` borrow reads
            // the map reference field while `self.theories.arith()` is the separate
            // mutable reference field – no conflict.
            let (lo, hi) = self.theories.arith().derive_expr_bound_reasons(
                &parsed.terms,
                Rational64::from_integer(0),
                tighten,
            );
            // Record the stamp for every completed derivation (fired or
            // not): re-running it on unchanged bounds reproduces the same
            // result, including the same no-fire.
            index.atom_ver[atom_idx] = Some(ver);
            // Determine whether the atom `e ○ c` is forced TRUE or FALSE.
            //
            //   less (e ≤ c / e < c): TRUE ⇔ upper(e) ≤/< c ;  FALSE ⇔ lower(e) >/≥ c
            //   !less (e ≥ c / e > c): TRUE ⇔ lower(e) ≥/> c ;  FALSE ⇔ upper(e) </≤ c
            let forced: Option<(bool, Vec<TermId>)> = if less {
                let true_forced = hi
                    .as_ref()
                    .map(|(v, _)| if strict { *v < c_dr } else { *v <= c_dr });
                if true_forced == Some(true) {
                    hi.map(|(_, r)| (true, r))
                } else {
                    let false_forced = lo
                        .as_ref()
                        .map(|(v, _)| if strict { *v >= c_dr } else { *v > c_dr });
                    if false_forced == Some(true) {
                        lo.map(|(_, r)| (false, r))
                    } else {
                        None
                    }
                }
            } else {
                let true_forced = lo
                    .as_ref()
                    .map(|(v, _)| if strict { *v > c_dr } else { *v >= c_dr });
                if true_forced == Some(true) {
                    lo.map(|(_, r)| (true, r))
                } else {
                    let false_forced = hi
                        .as_ref()
                        .map(|(v, _)| if strict { *v <= c_dr } else { *v < c_dr });
                    if false_forced == Some(true) {
                        hi.map(|(_, r)| (false, r))
                    } else {
                        None
                    }
                }
            };
            let Some((truth, derived_reason)) = forced else {
                continue;
            };
            // Build the reason-literal set from the derived bound's antecedent
            // atoms (the cheap, derived-reason path).  SOUND only on the
            // difference-logic family (QF_IDL/QF_UFIDL): the caller gates this
            // propagator to those logics, where the prop tracker's single-atom
            // bounds are sufficient justifications.  On denser logics
            // (QF_LIA/UFLIA/ANIA) the derived reason can be an insufficient
            // subset of the true Farkas proof (the bound's real justification
            // combines many atoms the prop tracker cannot summarize), so the
            // gate excludes them.
            let reason_terms = derived_reason;
            let mut reason_lits: SmallVec<[Lit; 8]> = SmallVec::new();
            let mut ok = true;
            for &r in &reason_terms {
                let Some(&rv) = self.tables.term_to_var.get(&r) else {
                    ok = false;
                    break;
                };
                if rv == var {
                    continue;
                }
                match self.assigned_pol_of(rv) {
                    Some(true) => reason_lits.push(Lit::pos(rv)),
                    Some(false) => reason_lits.push(Lit::neg(rv)),
                    None => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok && !reason_lits.is_empty() {
                // VERIFY probe (unlandable debug oracle): the clause is valid
                // iff the current theory rows (which already contain every
                // asserted reason atom) plus the NEGATED forced literal are
                // unsatisfiable.  A satisfiable LP means the propagation is
                // invalid - dump the clause shape and drop it.
                if self.round.knobs.aprop_verify > 0 {
                    let valid = self.theories.arith().prop_verify_probe(
                        &parsed.terms,
                        parsed.constant,
                        less,
                        strict,
                        !truth,
                    );
                    if !valid {
                        let terms_s = parsed
                            .terms
                            .iter()
                            .map(|&(t, c)| {
                                let name = match self.manager.get(t).map(|x| &x.kind) {
                                    Some(nixie_core::TermKind::Var(n)) => {
                                        self.manager.resolve_str(*n).to_string()
                                    }
                                    _ => format!("t{t:?}"),
                                };
                                format!("{}*{c}", name)
                            })
                            .collect::<Vec<_>>()
                            .join(" + ");
                        let rs = reason_terms
                            .iter()
                            .map(|&t| {
                                fn d1(
                                    m: &nixie_core::TermManager,
                                    t: nixie_core::TermId,
                                ) -> String {
                                    nixie_core::stack_guard!(String::new());
                                    match m.get(t).map(|x| &x.kind) {
                                        Some(nixie_core::TermKind::Var(n)) => {
                                            m.resolve_str(*n).to_string()
                                        }
                                        Some(nixie_core::TermKind::IntConst(n)) => {
                                            format!("c{n}")
                                        }
                                        Some(nixie_core::TermKind::Le(a, b))
                                        | Some(nixie_core::TermKind::Lt(a, b)) => {
                                            format!("({}..{})", d1(m, *a), d1(m, *b))
                                        }
                                        Some(nixie_core::TermKind::Ite(c, a, b)) => {
                                            format!(
                                                "ite({},{},{})",
                                                d1(m, *c),
                                                d1(m, *a),
                                                d1(m, *b)
                                            )
                                        }
                                        Some(nixie_core::TermKind::Mod(a, b)) => {
                                            format!("mod({},{})", d1(m, *a), d1(m, *b))
                                        }
                                        Some(nixie_core::TermKind::Div(a, b)) => {
                                            format!("div({},{})", d1(m, *a), d1(m, *b))
                                        }
                                        Some(nixie_core::TermKind::Add(_)) => "add".into(),
                                        Some(nixie_core::TermKind::Mul(_)) => "mul".into(),
                                        Some(k) => format!("{k:?}"),
                                        None => format!("t{t:?}"),
                                    }
                                }
                                d1(self.manager, t)
                            })
                            .collect::<Vec<_>>()
                            .join(",");
                        // Which store provided each term's bound: tracker
                        // (single-atom consequence) vs simplex (row-derived),
                        // with the live bounds and their reason ids.
                        let store_s = parsed
                            .terms
                            .iter()
                            .map(|&(t, _)| match self.theories.arith().debug_term_bounds(t) {
                                Some(b) => format!(
                                    "[{t:?} tr_lo={:?} tr_hi={:?} sx={:?}]",
                                    b.tracker_lo, b.tracker_hi, b.simplex
                                ),
                                None => format!("[{t:?} no-arith-var]"),
                            })
                            .collect::<Vec<_>>()
                            .join(" ");
                        tracing::debug!(
                            "[aprop-INVALID] atom={var:?} truth={truth} less={less} strict={strict} c={} {terms_s} <= reasons: {rs} :: {store_s}",
                            parsed.constant,
                        );
                        // Per-term value trace: which bound the derivation
                        // read (side, value, reason ids) per term.
                        let trace = self.theories.arith().debug_derive_trace(&parsed.terms);
                        tracing::debug!("[aprop-TRACE] {trace}");
                        // VERIFY=2: reconstruct the clause as SMT-LIB and
                        // write it for external checking (reasons true,
                        // forced literal negated - a `sat` from the checker
                        // is a genuinely invalid clause).
                        // (Writing the file is `std`'.)
                        #[cfg(feature = "std")]
                        if self.round.knobs.aprop_verify == 2 {
                            static CLAUSE_N: core::sync::atomic::AtomicU32 =
                                core::sync::atomic::AtomicU32::new(0);
                            let n = CLAUSE_N.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
                            if n < 500 {
                                let atom_t = parsed.reason_term;
                                let mut vars = BTreeSet::new();
                                nixie_core::ast::pp::collect_var_names(
                                    self.manager,
                                    atom_t,
                                    &mut vars,
                                );
                                let mut body = String::new();
                                for &r in &reason_terms {
                                    nixie_core::ast::pp::collect_var_names(
                                        self.manager,
                                        r,
                                        &mut vars,
                                    );
                                    // The reason literal's polarity is the
                                    // ASSIGNED polarity recorded above.
                                    let pol = self
                                        .tables
                                        .term_to_var
                                        .get(&r)
                                        .and_then(|rv| self.assigned_pol_of(*rv));
                                    let rs = nixie_core::ast::pp::to_smt2(self.manager, r);
                                    use core::fmt::Write as _;
                                    match pol {
                                        Some(true) => {
                                            let _ = writeln!(&mut body, "(assert {rs})");
                                        }
                                        Some(false) => {
                                            let _ = writeln!(&mut body, "(assert (not {rs}))");
                                        }
                                        None => {
                                            let _ =
                                                writeln!(&mut body, "; UNASSIGNED reason dropped");
                                        }
                                    }
                                }
                                let atom_s = nixie_core::ast::pp::to_smt2(self.manager, atom_t);
                                use core::fmt::Write as _;
                                let _ = writeln!(
                                    &mut body,
                                    "(assert {})",
                                    if truth {
                                        format!("(not {atom_s})")
                                    } else {
                                        atom_s.clone()
                                    }
                                );
                                let _ = writeln!(&mut body, "(check-sat)");
                                let mut file = String::from("(set-logic QF_LIA)\n");
                                for v in &vars {
                                    let _ = writeln!(&mut file, "(declare-fun {v} () Int)");
                                }
                                file.push_str(&body);
                                let _ = std::fs::write(
                                    format!("/tmp/aprop_clauses/clause{n:03}.smt2"),
                                    file,
                                );
                            }
                        }
                        continue;
                    }
                }
                props.push((
                    if truth { Lit::pos(var) } else { Lit::neg(var) },
                    reason_lits,
                ));
            }
        }
        self.arith_bound_prop = Some(index);
        if props.is_empty() { None } else { Some(props) }
    }

    /// If `t` is a `__nixie_numarg` proxy (a fresh variable that
    /// `purify_numeric_uf_args` substituted for a numeric constant), return the
    /// constant's value.  Linear scan of `numarg_proxies` (the map is small –
    /// one entry per distinct numeric UF-arg constant, e.g. ~28 on vhard7).
    pub(crate) fn proxy_const_value(&self, t: TermId) -> Option<Rational64> {
        for (const_t, proxy_t) in self.tables.numarg_proxies.iter() {
            if *proxy_t == t {
                return direct_const_value(self.manager, *const_t);
            }
        }
        None
    }

    /// Feed one asserted atom to the incremental DL solver and report whether
    /// it was exactly handled, was outside the fragment, or created a negative
    /// cycle.  Uses the seeded-SPFA
    /// `add_*_check` (O(affected) per edge), the cheap DL-primary path.
    /// Folds `__nixie_numarg` proxies and bare constants into the atom's RHS so
    /// exact two-variable differences feed the graph; single-variable bounds
    /// deliberately remain on the simplex path.  SOUND: a DL negative cycle
    /// is a valid refutation.
    ///
    /// Normalise an atom's linear form to a difference pair `(x, y, c)`
    /// reading `x − y ○ c` per the caller's constraint type: folds every
    /// constant sub-term – whether a `purify_numeric_uf_args` proxy
    /// (`__nixie_numarg`, recoverable via `numarg_proxies`) or a bare
    /// `IntConst`/`RealConst` – into the RHS constant `c` (restoring the
    /// difference-logic shape the global purification substitute destroyed),
    /// maps a single-variable bound through the canonical zero term
    /// (`x ≤ k` ≡ `x − 0 ≤ k` – Z3's dense-solver numeral internalization),
    /// and rejects every non-unit-difference shape (3+ variables, non-unit
    /// coefficients, pure constants).  `None` = not difference-logic-shaped.
    pub(crate) fn dl_normalized_pair(
        &self,
        terms: &[(TermId, Rational64)],
        constant: Rational64,
    ) -> Option<(TermId, TermId, Rational64)> {
        let mut adj_constant = constant;
        let mut real_terms: SmallVec<[(TermId, Rational64); 4]> = SmallVec::new();
        for &(t, c) in terms {
            let folded = self
                .proxy_const_value(t)
                .or_else(|| direct_const_value(self.manager, t));
            if let Some(v) = folded {
                adj_constant -= c * v;
            } else {
                real_terms.push((t, c));
            }
        }
        let one = Rational64::from_integer(1);
        match real_terms.as_slice() {
            // Pure constant atom (e.g. `0 ≤ k`): nothing for the DL engines.
            [] => None,
            [(v, coef)] => {
                // Single-variable bound `coef·v ≤ adj_constant`: only unit
                // coefficients are difference-logic-shaped.
                if *coef == one {
                    Some((*v, self.tables.zero_term, adj_constant))
                } else if *coef == -one {
                    Some((self.tables.zero_term, *v, adj_constant))
                } else {
                    None
                }
            }
            [(a, ca), (b, cb)] => {
                // Difference `x − y`: one +1 coefficient, one −1.
                if *ca == one && *cb == -one {
                    Some((*a, *b, adj_constant))
                } else if *cb == one && *ca == -one {
                    Some((*b, *a, adj_constant))
                } else {
                    None // not a unit difference
                }
            }
            // 3+ real variables: genuinely non-difference.
            _ => None,
        }
    }

    pub(crate) fn diff_primary_check(
        &mut self,
        var: Var,
        terms: &[(TermId, Rational64)],
        constant: Rational64,
        ctype: ArithConstraintType,
        is_eq: bool,
        is_positive: bool,
    ) -> DlPrimaryResult {
        use nixie_theories::DiffLogicResult;
        let Some((xt, yt, c)) = self.dl_normalized_pair(terms, constant) else {
            return DlPrimaryResult::NotApplicable;
        };
        let dla = DlAtom {
            var,
            x: xt,
            y: yt,
            c,
            is_eq,
            ctype,
        };
        // Dense integer path (Z3 `theory_dense_diff_logic`): exact i64
        // weights over integer-sorted plain numeric terms, incremental
        // closure with occurrence-list propagation.  Serves the PURE
        // difference-logic route only – a vocabulary that mixes in UF,
        // `ite`s or quantifiers keeps the seeded-SPFA sparse engine below,
        // matching Z3 (the dense solver is installed by `setup_QF_IDL`
        // alone) and keeping mixed problems' conflict, unsat-core and
        // clause-budget behaviour byte-identical to the general path.
        if self.dl_pure
            && let Some(feed) = self.dense_feed(&dla, is_positive)
        {
            return self.feed_dense_edges(dla.var, &feed, is_positive);
        }
        // Sparse path – the dedicated difference engine for the *declared*
        // difference-logic logics that the dense integer core does not cover
        // (QF_RDL's reals; QF_UFIDL's UF combination), mirroring Z3, which
        // installs a difference solver per logic and never for the general
        // LIA mix.  Feeding it from arbitrary logics interleaves a second
        // conflict source with the simplex's explanations on shared atoms
        // and perturbs the trail-consistency invariants the conflict-clause
        // builder checks (`repro_disjunctive_lia`).
        if !self.sparse_dl {
            return DlPrimaryResult::NotApplicable;
        }
        // 2-var differences only – feeding single-var bounds through the
        // sparse zero-node hub was measured net-negative (the zero vertex
        // inflates the seeded SPFA per-edge check), so those defer to the
        // simplex here.  Both endpoints must be plain numeric Int/Real-sorted
        // terms (the dense eligibility above additionally requires Int and an
        // i64 weight).
        if yt == self.tables.zero_term || xt == self.tables.zero_term {
            return DlPrimaryResult::NotApplicable;
        }
        for t in [xt, yt] {
            let Some(td) = self.manager.get(t) else {
                return DlPrimaryResult::NotApplicable;
            };
            // `NIXIE_DL_ANY_ENDPOINT` under a declared `QF_AUFLIA`: any
            // `Int`-sorted term is an endpoint, an application or a read
            // included.  A node is a term, so two terms congruence proves
            // equal stay apart: a cycle can be missed, never invented.
            if !is_plain_numeric_term(td)
                && !(self.round.knobs.dl_any_endpoint
                    && self.round.logic == Some("QF_AUFLIA")
                    && td.sort == self.manager.sorts.int_sort)
            {
                return DlPrimaryResult::NotApplicable;
            }
            let Some(sort) = self.manager.sorts.get(td.sort) else {
                return DlPrimaryResult::NotApplicable;
            };
            if !sort.is_int() && !sort.is_real() {
                return DlPrimaryResult::NotApplicable;
            }
        }
        let origin = self.term_for_var(var);
        if let DiffLogicResult::Conflict(cycle_terms) =
            feed_dl_atom_inc(&mut *self.theories.diff(), &dla, is_positive, origin)
        {
            #[cfg(feature = "std")]
            tracing::debug!("nixie-tconf\tdiff");

            return DlPrimaryResult::Conflict(self.conflict_from_terms(&cycle_terms));
        }
        DlPrimaryResult::Consistent
    }

    /// Dense-core eligibility for one DL atom: the **watch orientation**
    /// `(s, t, k)` – the exact integer reading `t − s ≤ k` of the atom's
    /// TRUE polarity, with strict bounds tightened over ℤ – plus the edges
    /// to assert at the given polarity (Z3 `internalize_atom`: the positive
    /// edge is `(s→t, k)`, the negative edge is `(t→s, −k−1)`; an equality
    /// asserts both directions when positive and nothing when negative).
    ///
    /// `None` when the dense integer core does not apply: non-integer solver,
    /// an endpoint that is not a plain numeric Int-sorted term, or a derived
    /// weight outside the exactness envelope.
    pub(crate) fn dense_feed(&self, dla: &DlAtom, pol: bool) -> Option<DenseFeed> {
        let watch = self.dl_watch_of(dla, &dla.c)?;
        let edges = if watch.is_eq {
            if pol {
                vec![
                    (watch.watch_s, watch.watch_t, watch.watch_k),
                    (watch.watch_t, watch.watch_s, -watch.watch_k),
                ]
            } else {
                Vec::new() // disequality: not DL-representable
            }
        } else if pol {
            vec![(watch.watch_s, watch.watch_t, watch.watch_k)]
        } else {
            // ¬(t − s ≤ k) ⟺ t − s ≥ k+1 ⟺ s − t ≤ −k−1
            vec![(watch.watch_t, watch.watch_s, -watch.watch_k - 1)]
        };
        Some(DenseFeed {
            watch_s: watch.watch_s,
            watch_t: watch.watch_t,
            watch_k: watch.watch_k,
            is_eq: watch.is_eq,
            edges,
        })
    }

    /// The TRUE-polarity integer watch `(s, t, k)` of a difference atom
    /// (shared by [`Self::dense_feed`] and the eager
    /// [`Self::intern_pure_dl_atoms`] pass):
    ///
    /// - `Le: x−y ≤ c` → `(s, t, k) = (y, x, c)`
    /// - `Lt: x−y < c` → `x−y ≤ c−1` → `(y, x, c−1)`
    /// - `Ge: x−y ≥ c` → `y−x ≤ −c` → `(x, y, −c)`
    /// - `Gt: x−y > c` → `y−x ≤ −c−1` → `(x, y, −c−1)`
    /// - `Eq: x = y` → both directions ≤ `c` (and `−c`)
    ///
    /// `None` when an endpoint is not a plain numeric Int-sorted term or the
    /// tightened weight leaves the dense core's exact i64 envelope.
    pub(crate) fn dl_watch_of(&self, dla: &DlAtom, c: &Rational64) -> Option<DlWatch> {
        use ArithConstraintType::*;
        if !self.theories.diff_ref().is_integer() {
            return None;
        }
        for t in [dla.x, dla.y] {
            let td = self.manager.get(t)?;
            if !is_plain_numeric_term(td) {
                return None;
            }
            let sort = self.manager.sorts.get(td.sort)?;
            if !sort.is_int() {
                return None;
            }
        }
        let (x, y) = (dla.x, dla.y);
        let one = Rational64::from_integer(1);
        let k_of = |r: &Rational64| nixie_theories::DiffLogicSolver::dense_fit(r);
        if dla.is_eq {
            let ck = k_of(c)?;
            return Some(DlWatch {
                watch_s: y,
                watch_t: x,
                watch_k: ck,
                is_eq: true,
            });
        }
        // The TRUE-polarity reading `t − s ≤ k`:
        //   Le: x−y ≤ c       →  (s, t, k) = (y, x, c)
        //   Lt: x−y < c       →  x−y ≤ c−1 →  (y, x, c−1)
        //   Ge: x−y ≥ c       →  y−x ≤ −c  →  (x, y, −c)
        //   Gt: x−y > c       →  y−x ≤ −c−1 → (x, y, −c−1)
        let (s, t, k) = match dla.ctype {
            Le => (y, x, k_of(c)?),
            Lt => (y, x, k_of(&(c - one))?),
            Ge => (x, y, k_of(&(-*c))?),
            Gt => (x, y, k_of(&(-*c - one))?),
        };
        Some(DlWatch {
            watch_s: s,
            watch_t: t,
            watch_k: k,
            is_eq: false,
        })
    }

    /// Feed a dense-core plan: interns the atom into the closure's occurrence
    /// lists (once per SAT variable), asserts the polarity's edges, and
    /// converts conflicts / propagations back into theory results.
    pub(crate) fn feed_dense_edges(
        &mut self,
        var: Var,
        feed: &DenseFeed,
        pol: bool,
    ) -> DlPrimaryResult {
        use nixie_theories::DlAssert;
        let key = var.index() as u32;
        let (s, t) = match (
            self.theories.diff().dense_intern_term(feed.watch_s),
            self.theories.diff().dense_intern_term(feed.watch_t),
        ) {
            (Some(s), Some(t)) => (s, t),
            _ => {
                // Node budget exceeded: the dense core degrades to a partial
                // propagator; this atom defers to the sparse/simplex path.
                return DlPrimaryResult::NotApplicable;
            }
        };
        if let Some(core) = self.theories.diff().dense() {
            if !core.has_atom(key) {
                core.intern_atom(key, s, t, feed.watch_k, feed.is_eq);
            }
        }
        for &(src_term, dst_term, w) in &feed.edges {
            let (Some(src), Some(dst)) = (
                self.theories.diff().dense_intern_term(src_term),
                self.theories.diff().dense_intern_term(dst_term),
            ) else {
                return DlPrimaryResult::NotApplicable;
            };
            let outcome = self
                .theories
                .diff()
                .dense()
                .map(|core| core.assert_edge(src, dst, w, key, pol));
            match outcome {
                Some(DlAssert::Conflict(reason)) => {
                    #[cfg(feature = "std")]
                    tracing::debug!("nixie-tconf\tdiff-dense");

                    return match self.dense_reason_to_conflict(&reason) {
                        Some(c) => DlPrimaryResult::Conflict(c),
                        // A reason atom without a matching live assignment
                        // cannot form a valid conflict clause – refuse to
                        // fabricate one and defer to the simplex.
                        None => DlPrimaryResult::NotApplicable,
                    };
                }
                Some(DlAssert::Ok) => {}
                None => return DlPrimaryResult::NotApplicable,
            }
        }
        // Drain closure-derived propagations (may be empty).  Propagating is
        // a pure-difference-logic behaviour (Z3's occurrence lists belong to
        // the dense solver, which `setup_QF_IDL` installs only for a
        // difference-logic vocabulary): on the general path the closure stays
        // a conflict engine only, so mixed problems keep their clause budget.
        if self.dl_pure
            && let Some(props) = self.dense_take_propagations()
        {
            return DlPrimaryResult::Propagated(props);
        }
        // Discard anything queued (unreachable when pure: drained above).
        let _ = self.theories.diff().dense_take_propagations();
        DlPrimaryResult::Consistent
    }

    /// Pre-search, eager dense-core atom interning for the pure-DL route (Z3
    /// `internalize_atom`, which runs at clause-assertion time – before any
    /// decision): register every difference-shaped arithmetic atom's watch in
    /// the closure's occurrence lists up front, so closure improvements can
    /// propagate atoms the search has not yet assigned.  Without this, a
    /// watch exists only after the atom's first assignment, the closure can
    /// propagate nothing new, and CDCL must decide every atom by hand
    /// (super_queen37-1: 35k decisions / 1.9k conflicts where Z3's eagerly
    /// internalized closure needs 66).
    ///
    /// Asserts nothing – edges still flow only through assignments (the
    /// occurrence lists are watch-only).  Idempotent: `intern_atom` keys on
    /// the SAT variable, and re-constructions of the manager over the same
    /// vocabulary re-register nothing.  Stops early if the node budget
    /// degrades the core (assignment-time feeding then degrades exactly as
    /// before this pass existed).
    pub(crate) fn intern_pure_dl_atoms(&mut self) {
        let atoms: Vec<(Var, ParsedArithConstraint, bool)> = self
            .tables
            .var_to_parsed_arith
            .iter()
            .map(|(var, parsed)| {
                let is_eq = matches!(
                    self.tables.var_to_constraint.get(var),
                    Some(Constraint::Eq(_, _))
                );
                (*var, parsed.clone(), is_eq)
            })
            .collect();
        for (var, parsed, is_eq) in atoms {
            let Some((x, y, c)) = self.dl_normalized_pair(&parsed.terms, parsed.constant) else {
                continue;
            };
            let dla = DlAtom {
                var,
                x,
                y,
                c,
                is_eq,
                ctype: parsed.constraint_type,
            };
            let Some(watch) = self.dl_watch_of(&dla, &dla.c) else {
                continue;
            };
            if !self.theories.diff().dense_exact() {
                return;
            }
            let (Some(s), Some(t)) = (
                self.theories.diff().dense_intern_term(watch.watch_s),
                self.theories.diff().dense_intern_term(watch.watch_t),
            ) else {
                continue;
            };
            let key = var.index() as u32;
            if let Some(core) = self.theories.diff().dense()
                && !core.has_atom(key)
            {
                core.intern_atom(key, s, t, watch.watch_k, watch.is_eq);
            }
        }
    }

    /// Break pure-DL routing: the DL engines rejected an atom, so the
    /// simplex must take over arithmetic.  Every live arith assignment on
    /// the shadow trail is replayed into the simplex (in trail order), after
    /// which the caller asserts the rejected atom through the general path.
    /// Idempotent: once `dl_pure` is false this is a no-op.
    pub(crate) fn break_dl_purity(&mut self) {
        if !self.dl_pure {
            return;
        }
        self.dl_pure = false;
        // As a value provider the core is done: an atom it rejected is the
        // simplex's now, and a potential that never saw it is no model.
        self.theories.diff().dense_disable();
        let trail: Vec<(Var, bool)> = self
            .sat
            .assignment_trail
            .iter()
            .map(|a| (a.var, a.is_positive))
            .collect();
        for (var, is_positive) in trail {
            let Some(parsed) = self.tables.var_to_parsed_arith.get(&var).cloned() else {
                continue;
            };
            self.arith_assert_parsed(var, &parsed, is_positive);
        }
    }

    /// Pin every beyond-`i64` integer-constant COLUMN in a parsed row to
    /// its exact value (singleton bounds, any width; see
    /// [`ArithSolver::pin_int_const`]).  The big-const abstraction leaves
    /// such a column floating – a free variable standing for a constant –
    /// which made every `sat` rest on after-the-fact certification and let
    /// drifted columns answer `unknown` after the evaluator refuted the
    /// model.  The pin is a TAUTOLOGY (`a constant equals itself in every
    /// model`): the reason term is registered so a conflict explanation
    /// citing the pin drops it from the learned clause knowingly – the
    /// clause remains entailed by the asserted atoms, since any model of
    /// them also satisfies `col = n`.
    ///
    /// Returns whether the row carries at least one wide-constant column
    /// (the caller uses this to keep such rows off the pure-DL fast path:
    /// the difference graph cannot see the column's pinned value, so a
    /// `Consistent` over a floating column certifies a relaxation).
    ///
    /// At assert time, not parse time: bounds pop with the asserting scope,
    /// and the parse cache is untrailed – a parse-time pin would die on the
    /// first pop past it and never return (the cache remembers the parse,
    /// never re-pins).
    pub(crate) fn pin_big_const_columns(&mut self, terms: &[(TermId, Rational64)]) -> bool {
        let mut any = false;
        for &(t, _) in terms {
            if let Some(value) = self.manager.get(t).and_then(|node| match &node.kind {
                nixie_core::ast::TermKind::IntConst(v) if v.to_i64().is_none() => {
                    Some(num_rational::BigRational::from(v.clone()))
                }
                _ => None,
            }) {
                self.tautological_reasons.insert(t);
                self.theories.arith().pin_int_const(t, value);
                any = true;
            }
        }
        any
    }

    /// Assert one parsed arithmetic atom into the simplex at the current
    /// `reason term → atom var` over the parsed-atom table, for the row
    /// propagation arm and its census: the solver's cache (`aprop_reason_to_var`),
    /// rebuilt whenever the table's length differs from the one it was built
    /// at. A length is not an identity – a pop that re-asserts to the same
    /// length leaves a different table – so the retraction sites in `scope.rs`
    /// mark the cache dirty (`usize::MAX`), and the cache lives on the solver,
    /// not on the thread: two solvers on one thread never read each other's
    /// atoms.
    fn reason_to_var(&self) -> core::cell::RefMut<'a, (usize, FxHashMap<TermId, Var>)> {
        // The cell is borrowed for the manager's lifetime, not for `&self`:
        // the callers keep the map while they read and mutate the theories.
        let cell: &'a core::cell::RefCell<(usize, FxHashMap<TermId, Var>)> =
            self.tables.aprop_reason_to_var;
        let mut slot = cell.borrow_mut();
        if slot.0 != self.tables.var_to_parsed_arith.len() {
            slot.1.clear();
            for (&var, parsed) in self.tables.var_to_parsed_arith.iter() {
                slot.1.insert(parsed.reason_term, var);
            }
            slot.0 = self.tables.var_to_parsed_arith.len();
        }
        slot
    }

    /// polarity (the shared body of the `process_constraint` assert arms and
    /// the [`Self::break_dl_purity`] replay).
    /// One census line per feasible arithmetic check (see
    /// `aprop_census_enabled`). Purely diagnostic: reads the arithmetic
    /// solver and the atom tables, stores nothing.
    #[cfg(feature = "std")]
    pub(crate) fn aprop_census(&mut self) {
        thread_local! {
            // stateless: a diagnostic counter of census lines.
            static N: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
        }
        let census = self.theories.arith().debug_implied_atom_polarities();
        N.with(|n| n.set(n.get() + 1));
        {
            let slot = self.reason_to_var();
            let mut same = 0usize;
            let mut opposite = 0usize;
            let mut unassigned = 0usize;
            for &(reason, form_pol, form_le_side) in &census.forced {
                let Some(&var) = slot.1.get(&reason) else {
                    continue;
                };
                let Some(parsed) = self.tables.var_to_parsed_arith.get(&var) else {
                    continue;
                };
                let atom_le_side = matches!(
                    parsed.constraint_type,
                    ArithConstraintType::Le | ArithConstraintType::Lt
                );
                let pol = form_pol == (form_le_side == atom_le_side);
                if !self.is_level_assigned(var) {
                    unassigned += 1;
                } else {
                    match self.assigned_pol_of(var) {
                        Some(cur) if cur == pol => same += 1,
                        Some(_) => opposite += 1,
                        None => unassigned += 1,
                    }
                }
            }
            let atoms = self.tables.var_to_parsed_arith.len();
            tracing::debug!(
                "[aprop-census] check={} atoms={atoms} forms={} basic_live={} derivable={} forced={} same={same} opposite={opposite} unassigned={unassigned} fixed_terms={} fixed_pairs={}",
                N.get(),
                census.forms,
                census.basic_live,
                census.derivable,
                census.forced.len(),
                census.fixed_terms,
                census.fixed_same_value_pairs
            );
        }
    }

    /// Row-driven atom propagation, SAT half: the atom polarities the current
    /// bound store forces (`ArithSolver::implied_atom_polarities`), filtered
    /// to atoms the core has not assigned yet (z3 `bound_is_interesting`),
    /// translated through each atom's constraint type, and paired with an
    /// explanation clause built by the conflict machinery
    /// (`terms_to_conflict_clause`: the false literals of every antecedent
    /// atom, derived-equality tags expanded, tautologies dropped).
    ///
    /// Soundness rests on three things, each structural: the derivation is
    /// interval arithmetic over bounds the live atoms imply (no LP point, no
    /// value read); every consumed bound's complete antecedent set rides
    /// along (`all_reasons`); and an atom that appears among its own
    /// antecedents, or whose antecedents are not all live, is skipped – a
    /// skipped propagation costs completeness only. `just_assigned` never
    /// propagates itself.
    #[cfg(feature = "std")]
    pub(crate) fn arith_row_propagations(
        &mut self,
        just_assigned: Var,
    ) -> Option<Vec<(Lit, SmallVec<[Lit; 8]>)>> {
        const MAX_PROPS: usize = 256;
        // Touched rows only (z3 `touched_rows`): the full-table scan is the
        // census; per assertion it costs more than the search it saves.
        self.theories.arith().enable_row_propagation_tracking();
        let mut implied: Vec<nixie_theories::arithmetic::ImpliedAtom> = Vec::new();
        self.theories
            .arith()
            .drain_implied_atom_polarities(&mut implied);
        if implied.is_empty() {
            return None;
        }
        let verify_level = self.aprop_row_verify_level();
        let verify = verify_level == 1 || verify_level == 3;
        let mut props: Vec<(Lit, SmallVec<[Lit; 8]>)> = Vec::new();
        {
            let slot = self.reason_to_var();
            for imp in &implied {
                if props.len() >= MAX_PROPS {
                    break;
                }
                let Some(&var) = slot.1.get(&imp.reason) else {
                    continue;
                };
                if var == just_assigned || self.is_level_assigned(var) {
                    continue;
                }
                let Some(parsed) = self.tables.var_to_parsed_arith.get(&var) else {
                    continue;
                };
                // Equality atoms ride the `Le` placeholder in this table
                // (`encode.rs` `TermKind::Eq`): never a single comparison.
                if parsed.eq_placeholder {
                    continue;
                }
                let atom_le_side = matches!(
                    parsed.constraint_type,
                    ArithConstraintType::Le | ArithConstraintType::Lt
                );
                let pol = imp.form_pol == (imp.form_le_side == atom_le_side);
                let terms: SmallVec<[TermId; 8]> = imp.antecedents.clone();
                // Every antecedent must be live: a bound whose asserting
                // atom left the trail must not feed a propagation (the
                // conflict machinery would fall back to the whole-assignment
                // clause there, which is valid for a conflict and NOT for a
                // propagation whose derivation rests on a stale bound).
                if let Some(stale) = terms.iter().find(|t| !self.reason_literal_is_live(**t)) {
                    aprop_row_note_stale(stale);
                    continue;
                }
                // An antecedent naming the atom itself would make the clause
                // `lit ∨ ¬lit`: skip (completeness only).
                if terms
                    .iter()
                    .any(|t| self.tables.term_to_var.get(t) == Some(&var))
                {
                    continue;
                }
                let Some(false_lits) = self.terms_to_conflict_clause(&terms) else {
                    continue;
                };
                // The core's explanation contract is `(lit ∨ ¬r0 ∨ …)` over
                // the antecedents' TRUE literals (`add_theory_reason_clause`
                // negates them); the conflict machinery hands back each
                // antecedent's FALSE literal, so negate here. (Passing the
                // false literals built `lit ∨ r0 ∨ …` – a clause satisfied
                // by its own antecedents, and a false `unsat` on bofill
                // `ex24800_2600_100` once resolution resolved through it.)
                let reason_lits: SmallVec<[Lit; 8]> =
                    false_lits.iter().map(|l| l.negate()).collect();
                let lit = if pol { Lit::pos(var) } else { Lit::neg(var) };
                if props.iter().any(|(l, _)| l.var() == var) {
                    continue; // one polarity per atom per round
                }
                #[cfg(feature = "std")]
                if verify_level == 2 || verify_level == 3 {
                    self.aprop_row_dump_clause(&imp.reason, &terms, pol);
                }
                // Oracle (see `ArithSolver::verify_implied`): an unjustified
                // propagation is dropped and reported, never learned.
                if verify && !self.theories.arith().verify_implied(imp) {
                    tracing::debug!(
                        "[aprop-row-verify] UNJUSTIFIED propagation {lit:?} for reason {:?} \
                         (form pol={} le_side={}, {} antecedents)",
                        imp.reason,
                        imp.form_pol,
                        imp.form_le_side,
                        imp.antecedents.len()
                    );
                    continue;
                }
                props.push((lit, reason_lits));
            }
        }
        (!props.is_empty()).then_some(props)
    }

    /// `NIXIE_APROP_ROW_VERIFY=2`: write one propagation clause as a
    /// self-contained QF_LIB check (`/tmp/aprop_row_clauses/NNN.smt2`), the
    /// DL channel's `NIXIE_APROP_VERIFY=2` reconstruction applied to this
    /// channel: antecedent atoms asserted with their assigned polarity, the
    /// forced literal negated, the clause's variables declared. An
    /// antecedent without a SAT variable (a derived-equality tag or a
    /// tautology) is marked, not dropped silently.
    #[cfg(feature = "std")]
    pub(crate) fn aprop_row_dump_clause(&self, reason_term: &TermId, terms: &[TermId], pol: bool) {
        static CLAUSE_N: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
        let limit = crate::diagnostics::diag().aprop_row_dump_n;
        let n = CLAUSE_N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        if n >= limit {
            return;
        }
        use std::fmt::Write as _;
        let mut vars = std::collections::BTreeSet::new();
        nixie_core::ast::pp::collect_var_names(self.manager, *reason_term, &mut vars);
        let mut body = String::new();
        for &r in terms {
            nixie_core::ast::pp::collect_var_names(self.manager, r, &mut vars);
            let rs = nixie_core::ast::pp::to_smt2(self.manager, r);
            match self
                .tables
                .term_to_var
                .get(&r)
                .and_then(|rv| self.assigned_pol_of(*rv))
            {
                Some(true) => {
                    let _ = writeln!(&mut body, "(assert {rs})");
                }
                Some(false) => {
                    let _ = writeln!(&mut body, "(assert (not {rs}))");
                }
                None => {
                    let _ = writeln!(&mut body, "; NO-SAT-VAR antecedent: {rs}");
                }
            }
        }
        let atom_s = nixie_core::ast::pp::to_smt2(self.manager, *reason_term);
        let _ = writeln!(
            &mut body,
            "(assert {})",
            if pol {
                format!("(not {atom_s})")
            } else {
                atom_s.clone()
            }
        );
        let _ = writeln!(&mut body, "(check-sat)");
        let mut file = String::from("(set-logic QF_LIA)\n");
        for v in &vars {
            let _ = writeln!(&mut file, "(declare-fun {v} () Int)");
        }
        file.push_str(&body);
        let _ = std::fs::create_dir_all("/tmp/aprop_row_clauses");
        let _ = std::fs::write(format!("/tmp/aprop_row_clauses/clause{n:03}.smt2"), file);
    }

    /// Convert dense-core propagations into `(literal, reason literals)`
    /// pairs, dropping every propagation whose head is already assigned or
    /// whose reasons are not all currently assigned with the justifying
    /// polarity (a stale edge from a mid-level flip).  Returns `None` when
    /// nothing survives.
    pub(crate) fn dense_take_propagations(&mut self) -> Option<Vec<(Lit, SmallVec<[Lit; 8]>)>> {
        let pending = self.theories.diff().dense_take_propagations();
        if pending.is_empty() {
            return None;
        }
        let mut out: Vec<(Lit, SmallVec<[Lit; 8]>)> = Vec::new();
        for prop in pending {
            let head = Var::new(prop.key);
            if self.trail_idx_of(head).is_some() {
                continue; // already assigned – nothing to propagate
            }
            let mut reason: SmallVec<[Lit; 8]> = SmallVec::new();
            let mut ok = true;
            for &(rkey, rpol) in &prop.reason {
                let rvar = Var::new(rkey);
                let Some(idx) = self.trail_idx_of(rvar) else {
                    ok = false;
                    break;
                };
                // Use the *currently assigned* polarity; it must match the
                // justification's (edges pop in sync with scopes).  A
                // mismatch means the trail diverged – drop the propagation
                // rather than risk an invalid reason clause.
                if self.sat.assignment_trail[idx].is_positive != rpol {
                    ok = false;
                    break;
                }
                reason.push(if rpol { Lit::pos(rvar) } else { Lit::neg(rvar) });
            }
            if ok && !reason.is_empty() {
                out.push((
                    if prop.pol {
                        Lit::pos(head)
                    } else {
                        Lit::neg(head)
                    },
                    reason,
                ));
            }
        }
        if out.is_empty() { None } else { Some(out) }
    }

    /// Convert a dense-core conflict reason into a `TheoryCheckResult`
    /// conflict clause.  `None` when a reason atom has no matching live
    /// assignment (cannot happen in a scope-consistent trail; guards
    /// against flips).
    pub(crate) fn dense_reason_to_conflict(
        &mut self,
        reason: &[(u32, bool)],
    ) -> Option<TheoryCheckResult> {
        let mut lits: SmallVec<[Lit; 8]> = SmallVec::new();
        for &(rkey, rpol) in reason {
            let rvar = Var::new(rkey);
            let idx = self.trail_idx_of(rvar)?;
            if self.sat.assignment_trail[idx].is_positive != rpol {
                return None;
            }
            lits.push(if rpol { Lit::pos(rvar) } else { Lit::neg(rvar) });
        }
        // The conflict clause refutes the conjunction of the justifying
        // atoms: negate every reason literal.
        let conflict: SmallVec<[Lit; 8]> = lits.iter().map(|l| l.negate()).collect();
        Some(TheoryCheckResult::Conflict(conflict))
    }
}

#[cfg(test)]
mod tests;
