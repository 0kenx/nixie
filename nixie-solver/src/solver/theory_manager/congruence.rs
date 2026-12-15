//! `TheoryManager`: the congruence half of the implementation, split out of the
//! parent module so that file holds the struct, the configuration and
//! construction only (issue #64).

use super::*;

impl TheoryManager<'_> {
    /// Intern a term into EUF, using `intern_app` for Apply terms and
    /// `TermKind::Select` terms so that congruence closure works correctly.
    ///
    /// Plain `intern` creates opaque nodes with no function-symbol or argument
    /// information, which prevents the congruence closure algorithm from firing
    /// when argument classes are merged.
    ///
    /// `Select(array, index)` is treated as a binary function application with
    /// the special function ID `SELECT_FUNC_ID` (0).  This ensures that when
    /// `x = y` causes their EUF nodes to merge, congruence automatically
    /// derives `select(a, x) = select(a, y)`, which in turn allows further
    /// congruence steps (e.g., `f(select(a,x)) = f(select(a,y))`).
    ///
    /// Iterative: `Apply` arguments and `Select` operands are interned through
    /// an explicit frame stack (post-order, left to right – the recursive
    /// order), so operand nesting depth cannot overflow the native call
    /// stack.  `euf.term_to_node` remains the cross-call memo, so shared
    /// sub-terms of the hash-consed DAG are interned once.
    /// The application structure of `term` for EUF interning: `Apply` uses its
    /// function symbol, `Select(array, index)` is a binary application of the
    /// sentinel [`Self::SELECT_FUNC_ID`] so that congruence closure fires when
    /// the index (or array) arguments become equal.  Everything else is a leaf.
    pub(crate) fn intern_operands(
        term: TermId,
        manager: &TermManager,
    ) -> Option<(u32, SmallVec<[TermId; 4]>)> {
        match manager.get(term).map(|t| &t.kind) {
            Some(TermKind::Apply { func, args, .. }) => {
                Some((func.into_inner().get(), args.clone()))
            }
            Some(TermKind::Select(array, index)) => Some((
                Self::SELECT_FUNC_ID,
                SmallVec::from_slice(&[*array, *index]),
            )),
            // Built-in array operators share reserved function id zero.
            // Signature arity distinguishes ternary store from binary select;
            // user function symbols are nonzero interner keys.
            Some(TermKind::Store(array, index, value)) => Some((
                Self::SELECT_FUNC_ID,
                SmallVec::from_slice(&[*array, *index, *value]),
            )),
            // Floating-point operations as congruence applications: the
            // function symbol encodes (op, rounding mode) so that
            // operand-class merges propagate through every fp operation,
            // exactly like `f(x) = f(y)` for uninterpreted `f`.
            Some(TermKind::FpAbs(a)) => Some((Self::fp_func_id(0, 0), SmallVec::from_slice(&[*a]))),
            Some(TermKind::FpNeg(a)) => Some((Self::fp_func_id(1, 0), SmallVec::from_slice(&[*a]))),
            Some(TermKind::FpSqrt(rm, a)) => Some((
                Self::fp_func_id(2, Self::rm_idx(*rm)),
                SmallVec::from_slice(&[*a]),
            )),
            Some(TermKind::FpRoundToIntegral(rm, a)) => Some((
                Self::fp_func_id(3, Self::rm_idx(*rm)),
                SmallVec::from_slice(&[*a]),
            )),
            Some(TermKind::FpAdd(rm, a, b)) => Some((
                Self::fp_func_id(4, Self::rm_idx(*rm)),
                SmallVec::from_slice(&[*a, *b]),
            )),
            Some(TermKind::FpSub(rm, a, b)) => Some((
                Self::fp_func_id(5, Self::rm_idx(*rm)),
                SmallVec::from_slice(&[*a, *b]),
            )),
            Some(TermKind::FpMul(rm, a, b)) => Some((
                Self::fp_func_id(6, Self::rm_idx(*rm)),
                SmallVec::from_slice(&[*a, *b]),
            )),
            Some(TermKind::FpDiv(rm, a, b)) => Some((
                Self::fp_func_id(7, Self::rm_idx(*rm)),
                SmallVec::from_slice(&[*a, *b]),
            )),
            Some(TermKind::FpRem(a, b)) => {
                Some((Self::fp_func_id(8, 0), SmallVec::from_slice(&[*a, *b])))
            }
            Some(TermKind::FpMin(a, b)) => {
                Some((Self::fp_func_id(9, 0), SmallVec::from_slice(&[*a, *b])))
            }
            Some(TermKind::FpMax(a, b)) => {
                Some((Self::fp_func_id(10, 0), SmallVec::from_slice(&[*a, *b])))
            }
            Some(TermKind::FpFma(rm, a, b, c)) => Some((
                Self::fp_func_id(11, Self::rm_idx(*rm)),
                SmallVec::from_slice(&[*a, *b, *c]),
            )),
            _ => None,
        }
    }

    /// Rounding-mode slot of an FP congruence function id.
    pub(crate) fn rm_idx(rm: RoundingMode) -> u32 {
        match rm {
            RoundingMode::RNE => 0,
            RoundingMode::RNA => 1,
            RoundingMode::RTP => 2,
            RoundingMode::RTN => 3,
            RoundingMode::RTZ => 4,
        }
    }

    /// The (op, rm) congruence function symbol.
    pub(crate) fn fp_func_id(op: u32, rm: u32) -> u32 {
        Self::FP_FUNC_BASE + op * 5 + rm
    }

    /// Intern a term into EUF for congruence closure, using `intern_app` for
    /// Apply and Select terms so that congruence fires correctly.
    ///
    /// Unlike `intern_term_deep`, this variant does NOT add IntConst pairwise
    /// disequality edges.  Those edges are necessary for conflict detection when
    /// numeric constants are compared via the EUF layer, but they cause spurious
    /// UNSAT in SAT cases where the ArithSolver is the one tracking numeric
    /// inequalities.  This function is used exclusively inside
    /// `process_constraint` for equality/disequality assertions so that
    /// `f(a)=f(b)` congruence works while arithmetic stays in the ArithSolver.
    ///
    /// Iterative: `Apply` arguments and `Select` operands are interned through
    /// an explicit [`InternFrame`] stack in post-order, left to right – exactly
    /// the order the recursive version used, which matters because
    /// `intern_app` assigns node indices in creation order.  Operand nesting
    /// depth is therefore bounded by memory rather than by the native call
    /// stack.  `euf.term_to_node` remains the memo, so shared sub-terms of the
    /// hash-consed DAG are interned once.
    pub(crate) fn intern_term_for_congruence(
        &mut self,
        term: TermId,
        manager: &TermManager,
    ) -> u32 {
        let mut frames: Vec<InternFrame> = Vec::new();
        let mut current = term;
        'open: loop {
            // Intern `current`, descending into application operands first.
            let mut value: u32 = loop {
                if let Some(idx) = self.theories.euf().term_to_node(current) {
                    break idx;
                }
                match Self::intern_operands(current, manager) {
                    Some((func_id, operands)) => match operands.first().copied() {
                        Some(first) => {
                            frames.push(InternFrame {
                                term: current,
                                func_id,
                                operands,
                                next: 1,
                                nodes: SmallVec::new(),
                            });
                            current = first;
                        }
                        None => {
                            break self.theories.euf().intern_app(
                                current,
                                func_id,
                                SmallVec::<[u32; 4]>::new(),
                            );
                        }
                    },
                    None => break self.intern_leaf_for_congruence(current, manager),
                }
            };

            // Hand the finished operand node to the innermost application.
            loop {
                let Some(mut frame) = frames.pop() else {
                    return value;
                };
                frame.nodes.push(value);
                if let Some(&child) = frame.operands.get(frame.next) {
                    frame.next += 1;
                    frames.push(frame);
                    current = child;
                    continue 'open;
                }
                value = self
                    .theories
                    .euf()
                    .intern_app(frame.term, frame.func_id, frame.nodes);
            }
        }
    }

    /// Intern a non-application term for [`Self::intern_term_for_congruence`]:
    /// bit-vector constants get a canonical node plus pairwise disequalities
    /// against the other distinct constants of the same width, everything else
    /// a plain opaque node.  Unlike [`Self::intern_leaf_deep`], integer
    /// constants get **no** disequality edges (see the caller's docs).
    pub(crate) fn intern_leaf_for_congruence(
        &mut self,
        term: TermId,
        manager: &TermManager,
    ) -> u32 {
        if let Some(t) = manager.get(term) {
            // Floating-point literals: mark as distinguished-value constants
            // keyed by bit pattern BEFORE the intern so the node is born
            // marked (the mirror of the BV arm below).  SMT-LIB `=` on floats
            // is datum identity – `(_ +zero e s) ≠ (_ -zero e s)`, two
            // different payloads of NaN are distinct datums – so merging two
            // different bit patterns must raise a value conflict instead of
            // silently succeeding (the false-`sat` class: `(assert (= c1
            // c2))` over distinct fp literals used to answer `sat`).  All
            // spellings of one datum share one id, so same-value spellings
            // (`FpLit` bits, the dedicated zero/inf/NaN kinds, fold-minted
            // literals) merge without conflict.  See
            // [`EufSolver::declare_fp_const`] and the fp fold pass
            // (`solver/fp_fold.rs`).
            if let Some(value) = super::super::fp_fold::fp_const_value(term, manager) {
                self.theories
                    .euf()
                    .declare_fp_const(term, super::super::fp_fold::fp_const_key(&value));
                return self.theories.euf().intern(term);
            }
            // String literals: the same distinguished-value treatment as
            // floats and bit-vectors above. `nixie-solver` wires no string
            // theory, so EUF is the only thing that can keep two literals
            // apart, and without a mark it keeps them apart only when the
            // atom survives to be folded. A congruence chain that equates a
            // node merged with `"a"` and one merged with `"b"` -- `x = "a"`,
            // `x = "b"`, both reached through clauses rather than as top-level
            // assertions -- produced no conflict and answered `sat`.
            //
            // Keyed by the string's own text, so every spelling of the same
            // literal shares one id and merges freely, while two different
            // literals can never land in one class. One mark per literal,
            // O(k) rather than the C(k,2) pairwise disequality edges.
            if let TermKind::StringLit(text) = &t.kind {
                let text = text.clone();
                let next = self.theories.euf().fresh_value_id();
                let id = *self.interned_string_constants.entry(text).or_insert(next);
                self.theories.euf().declare_value_const(term, id);
                return self.theories.euf().intern(term);
            }
            if let TermKind::BitVecConst { value, width } = &t.kind {
                // Register the BV constant as an EUF node and maintain pairwise
                // disequalities between *distinct* same-width constant values.
                //
                // EUF has no built-in notion that two different bit-vector
                // literals are unequal.  Without explicit disequality edges, a
                // congruence chain that equates a node merged with `#x00` and one
                // merged with `#x01` (e.g. `g(a)=#x00`, `g(b)=#x01`, `a=b`) would
                // not produce a conflict.  We therefore assert `#x00 ≠ #x01` etc.
                //
                // As with `interned_int_constants`, we keep one canonical EUF
                // node per distinct `(value, width)` pair: when the same value
                // reappears (a fresh TermId) we merge it into the canonical node,
                // bounding the number of pairwise edges by the count of distinct
                // BV literals rather than the total number of term IDs.
                //
                // The key carries every limb of the value.  Truncating it to
                // the low 64 bits made `0` and `2^64` the *same* key at width
                // 128, so the two constants were merged into one EUF class –
                // and the merge was recorded as tautological, which is exactly
                // what it was not.  `(distinct (g a) (g b))` over those two
                // constants was then reported `unsat`.
                let key = (
                    value.iter_u64_digits().collect::<SmallVec<[u64; 2]>>(),
                    *width,
                );
                // Distinctness between different constant values is carried by
                // the e-graph's distinguished-value marks instead of pairwise
                // `assert_diseq` edges: k distinct literals cost k marks
                // (O(k)) rather than C(k,2) edges (O(k^2)), and a merge that
                // would equate two different constants raises a value
                // conflict whose explanation is the complete proof-forest
                // core between the two witness nodes.  The mark is declared
                // BEFORE `intern` so this node is born marked; re-declaring
                // on a rebuild keeps the first id (registry is
                // `entry().or_insert`), and ids come from the e-graph's
                // monotone counter, so two different constants can never
                // share one.
                let fresh_id = self.theories.euf().fresh_value_id();
                self.theories.euf().declare_value_const(term, fresh_id);
                let new_node = self.theories.euf().intern(term);
                // The same-value merge below carries `term` as its reason and
                // `term` names no literal: two ids for the same constant
                // really are equal, in every model.  Declare that so a
                // conflict clause can omit it *knowingly*.
                self.tautological_reasons.insert(term);
                if let Some(&canonical) = self.interned_bv_constants.get(&key) {
                    let _ = self.theories.euf().merge(new_node, canonical, term);
                    return canonical;
                }
                self.interned_bv_constants.insert(key, new_node);
                return new_node;
            }
        }
        self.theories.euf().intern(term)
    }

    /// Ensure canonical EUF nodes for Boolean true/false exist, with a
    /// disequality between them.  Returns `(true_node, false_node)`.
    pub(crate) fn ensure_bool_nodes(&mut self) -> (u32, u32) {
        if let (Some(t), Some(f)) = (self.bool_true_node, self.bool_false_node) {
            return (t, f);
        }
        // The graph is also read by datatype refinement and model extraction.
        // Use actual typed Boolean constants, not out-of-manager sentinel
        // TermIds which those consumers cannot interpret. This also makes the
        // predicate and Boolean-argument bridges share the literal nodes.
        let true_term = self.manager.true_id;
        let false_term = self.manager.false_id;
        let t = self.theories.euf().intern(true_term);
        let f = self.theories.euf().intern(false_term);
        // `true ≠ false` holds in every model and rests on no literal.
        self.tautological_reasons.insert(true_term);
        self.theories.euf().assert_diseq(t, f, true_term);
        self.bool_true_node = Some(t);
        self.bool_false_node = Some(f);
        (t, f)
    }

    /// Look up the term ID for a SAT variable.
    /// Returns a sentinel zero TermId if not found.
    #[inline]
    pub(crate) fn term_for_var(&self, var: Var) -> TermId {
        self.tables
            .var_to_term
            .get(var.index())
            .copied()
            .unwrap_or_else(|| TermId::new(0))
    }

    /// Register every shared term of a parsed arithmetic constraint in EUF.
    ///
    /// `intern_term_for_congruence` descends only through the *arguments* of an
    /// application, so an application buried inside an arithmetic expression –
    /// the `f(a)` of `(+ (f a) b)` – never reached congruence closure at all.
    /// With `a = b` asserted, `f(a) = f(b)` was therefore never derived and
    /// `(= a b) ∧ (> (+ (f a) b) (+ (f b) a))` came back `sat`, a model that
    /// does not exist.  The same hole swallowed `(select arr i)` under `(+ …)`.
    ///
    /// The linear parser has already reduced the expression to exactly the
    /// opaque terms the tableau reasons about, so interning those – and only
    /// those – is both necessary and sufficient: after it, the two solvers share
    /// the same atoms and every congruence the tableau could use is available.
    pub(crate) fn intern_arith_shared_terms(&mut self, var: Var, manager: &TermManager) {
        // Lean-BV (see `bv_pure`): the shared terms exist to expose
        // UF/select congruence hidden inside arithmetic – `(+ (f a) b)`.  In
        // exactly-QF_BV no such applications exist, and interning the
        // operands of every BV comparison floods congruence with
        // blast-decided merges (the `add_proof_edge` churn the CDCL(T)
        // residual profile showed at 87% of callback time).
        if self.bv_pure {
            return;
        }
        let Some(parsed) = self.tables.var_to_parsed_arith.get(&var) else {
            return;
        };
        // Copy the term ids out so the map borrow ends before the `&mut self`
        // interning calls below.
        let shared: SmallVec<[TermId; 4]> = parsed.terms.iter().map(|&(t, _c)| t).collect();
        for term in shared {
            self.intern_term_for_congruence(term, manager);
        }
    }

    /// Run the embedded BV SAT check after the caller has asserted a constraint.
    ///
    /// Records `constraint_term` so the conflict clause is non-empty, then
    /// returns `Some(Conflict(..))` if the embedded solver reports UNSAT and
    /// `None` otherwise (so the caller falls through to its conservative path).
    ///
    /// `operands` are the two sides of the atom just asserted.  When the check
    /// comes back SAT they are handed to [`debug_verify_bv_circuits`], the
    /// debug-only model-validity net: every bit-blasted node under them must
    /// reproduce its own operation concretely on the model the solver just
    /// found.  That is the check which distinguishes "the search is right" from
    /// "the circuit is wrong", and it costs nothing in release builds.
    pub(crate) fn bv_run_check(
        &mut self,
        constraint_term: TermId,
        operands: (TermId, TermId),
        manager: &TermManager,
        asserted: bool,
    ) -> Option<TheoryCheckResult> {
        if !asserted {
            self.bv_atom_unmodelled = true;
            return None;
        }
        use nixie_theories::Theory;
        use nixie_theories::TheoryCheckResult as TheoryCheckResultEnum;
        self.theories.bv().record_constraint_term(constraint_term);
        if self.charge_bv_embedded_check() {
            self.resource_exhausted = true;
            return None;
        }
        match self.theories.bv().check() {
            Ok(TheoryCheckResultEnum::Unsat(conflict_terms)) => {
                Some(self.conflict_from_terms(&conflict_terms))
            }
            Ok(TheoryCheckResultEnum::Sat) => {
                debug_verify_bv_circuits(self.theories.bv(), operands.0, manager);
                debug_verify_bv_circuits(self.theories.bv(), operands.1, manager);
                None
            }
            Ok(TheoryCheckResultEnum::Unknown | TheoryCheckResultEnum::Propagate(_)) | Err(_) => {
                self.resource_exhausted = true;
                None
            }
        }
    }

    /// Bit-blast `lhs`/`rhs`, assert `lhs != b` at the bit level, and check.
    ///
    /// Returns `Some(Conflict(..))` on a detected BV theory conflict, `None`
    /// otherwise (including when the operands are not equal-width BV terms).
    ///
    /// **Unified generation** (`bv_unified`): when the atom's circuit is
    /// linked into the main SAT core, its semantics are ordinary clauses
    /// there – the embedded assert+check round-trip is dead work and is
    /// skipped.  When the generation is unified but this atom has no link
    /// (late-minted), the atom is recorded as pending: the owning solver
    /// builds its circuit at the next round boundary, and a `Sat` exit with
    /// pending atoms is refused by the honesty gate.
    pub(crate) fn bv_check_neq(
        &mut self,
        lhs: TermId,
        rhs: TermId,
        constraint_term: TermId,
        manager: &TermManager,
    ) -> Option<TheoryCheckResult> {
        if self.theories.bv().is_unified() {
            self.note_pending_bv_equality(lhs, rhs, constraint_term, manager);
            return None;
        }
        if !self.bit_blast_bv_pair(lhs, rhs, manager) {
            return None;
        }
        let asserted = self.theories.bv().assert_neq(lhs, rhs);
        self.bv_run_check(constraint_term, (lhs, rhs), manager, asserted)
    }

    /// Bit-blast `lhs`/`rhs`, assert `lhs = b` at the bit level, and check.
    ///
    /// Returns `Some(Conflict(..))` on a detected BV theory conflict, `None`
    /// otherwise (including when the operands are not equal-width BV terms).
    ///
    /// **Unified generation**: see [`Self::bv_check_neq`].
    pub(crate) fn bv_check_eq(
        &mut self,
        lhs: TermId,
        rhs: TermId,
        constraint_term: TermId,
        manager: &TermManager,
    ) -> Option<TheoryCheckResult> {
        if self.theories.bv().is_unified() {
            self.note_pending_bv_equality(lhs, rhs, constraint_term, manager);
            return None;
        }
        if !self.bit_blast_bv_pair(lhs, rhs, manager) {
            return None;
        }
        let asserted = self.theories.bv().assert_eq(lhs, rhs);
        self.bv_run_check(constraint_term, (lhs, rhs), manager, asserted)
    }
    /// Unified generation: record `constraint_term` as a late-minted atom
    /// awaiting its circuit, when its two sides are bit-vectors.  Only a
    /// bit-vector equality has a circuit to build – the embedded path these
    /// two checks mirror declines every other operand sort – and an equality
    /// over another sort recorded here is never linked: the link pass stops
    /// at its first operand it cannot encode, the `Sat` exit's honesty gate
    /// counts the round, and after eight it answers `unknown` for a goal
    /// with no bit-vector in it (a `distinct` over bounded integers: its
    /// pairwise and injective-map equalities held the generation pending).
    fn note_pending_bv_equality(
        &mut self,
        lhs: TermId,
        rhs: TermId,
        constraint_term: TermId,
        manager: &TermManager,
    ) {
        if self.bv_width_of(lhs, manager).is_none() || self.bv_width_of(rhs, manager).is_none() {
            return;
        }
        if !self.theories.bv().is_unified_atom(constraint_term) {
            self.theories
                .bv()
                .note_unlinked_atom_assigned(constraint_term);
        }
    }
}
