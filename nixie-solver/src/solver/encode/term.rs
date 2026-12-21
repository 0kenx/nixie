//! `Solver`: the term half of the implementation, split out of the parent module
//! so that file holds the struct, the configuration and construction only (issue
//! #64).

use super::*;

impl Solver {
    /// Encode a term into SAT clauses using Tseitin transformation.
    ///
    /// Thin wrapper over [`Solver::encode_depth`] that starts the recursion at
    /// depth 0.  The depth counter guards against native-stack overflow on
    /// adversarially deep formulas (see [`ENCODE_DEPTH_LIMIT`](super::super::ENCODE_DEPTH_LIMIT)).
    pub(crate) fn encode(&mut self, term: TermId, manager: &mut TermManager) -> Lit {
        self.mark_array_ops(term, manager);
        self.encode_shared_interfaces(term, manager);
        self.encode_depth(term, manager, 0)
    }

    /// Internalize Boolean arguments of ground theory applications. Array
    /// indices and store values need the same two-value domain as UF arguments
    /// (Z3 `theory_array::internalize_term_core`, merge-tf). The SAT literal may
    /// be negated and may already belong to another theory atom; retain its
    /// encoding unchanged and let the final EUF bridge read that literal.
    pub(crate) fn encode_shared_interfaces(&mut self, root: TermId, manager: &mut TermManager) {
        let mut stack = vec![root];
        let mut seen = FxHashSet::default();
        let mut arguments = FxHashSet::default();
        let mut numeric = FxHashSet::default();
        let mut array_ites = Vec::new();
        while let Some(term) = stack.pop() {
            if !seen.insert(term) {
                continue;
            }
            let Some(node) = manager.get(term) else {
                self.asserted.encode_depth_exceeded = true;
                continue;
            };
            // Bound terms are instantiated before they acquire ground circuits.
            if matches!(node.kind, TermKind::Forall { .. } | TermKind::Exists { .. }) {
                continue;
            }
            if let TermKind::Ite(cond, then_term, else_term) = node.kind
                && manager
                    .sorts
                    .get(node.sort)
                    .is_some_and(|sort| matches!(sort.kind, SortKind::Array { .. }))
            {
                array_ites.push((term, cond, then_term, else_term));
            }
            let children = get_children(&node.kind);
            if matches!(
                node.kind,
                TermKind::Apply { .. } | TermKind::Select(..) | TermKind::Store(..)
            ) {
                arguments.extend(children.iter().copied().filter(|&arg| {
                    manager
                        .get(arg)
                        .is_some_and(|a| a.sort == manager.sorts.bool_sort)
                }));
                // Constant-array applications are interpreted array terms,
                // not ordinary functions: their defaults retain numeric pins.
                let ordinary_uf = matches!(node.kind, TermKind::Apply { func, .. }
                    if manager.resolve_str(func) != nixie_core::reserved::CONST_ARRAY_FUNC);
                let numeric_args = children.iter().copied().filter(|&arg| {
                    manager.get(arg).is_some_and(|a| {
                        a.sort == manager.sorts.int_sort || a.sort == manager.sorts.real_sort
                    })
                });
                if ordinary_uf {
                    // Journal exactly the obligations whose eager pins this
                    // encoding omits. Generated model-only applications and
                    // internal distinct witnesses did not pass this interface.
                    if numeric_args.into_iter().any(|arg| {
                        !self.arith_enc.interface_const_pins.contains_key(&arg)
                            && self.interface_constant_value(arg, manager).is_some()
                    }) && self.certify.unpinned_uf_apps.insert(term)
                    {
                        self.scopes.trail.push(TrailOp::UnpinnedUfAppAdded { term });
                    }
                } else {
                    numeric.extend(numeric_args);
                }
            }
            stack.extend(children);
        }
        let mut numeric: Vec<_> = numeric.into_iter().collect();
        numeric.sort_unstable();
        for arg in numeric {
            self.pin_interface_const(arg, manager);
        }
        let mut arguments: Vec<_> = arguments.into_iter().collect();
        arguments.sort_unstable();
        // A Boolean in a term position is used at both polarities, even if
        // its enclosing formula was analysed under just one polarity.
        let polarity_aware = self.atoms.polarity_aware;
        self.atoms.polarity_aware = false;
        for arg in arguments {
            self.encode_depth(arg, manager, 0);
            // A Boolean used as a term – a `select` index, a store index, a
            // function's argument – is compared by value with the other
            // arguments of its kind (two reads at indices that are the same
            // Boolean must agree).  Under relevancy its trichotomy with an
            // unassigned equality is left alone, and so would it be: decided
            // as a clause's variable is.  A compound argument – `(not p)`,
            // `(and p q)` – has no atom of its own: its variable is the one
            // its encoding names (a negation reads its atom's, a conjunction
            // its Tseitin var's).  Left alone, `(select a (not (>= x y)))`
            // was evaluated by the Boolean bridge against a polarity stamp
            // from an earlier descent – a merge nothing on the trail
            // justified.
            let var = self
                .atoms
                .term_to_var
                .get(&arg)
                .copied()
                .or_else(|| self.atoms.encoded_terms.get(&arg).map(|(lit, _)| lit.var()));
            if let Some(var) = var {
                self.sat.keep_relevant(var);
            }
        }
        // Z3 context::internalize_ite_term: a term-valued ITE is equal to
        // its selected branch even when it occurs only in a disequality or
        // a function argument. Read axioms alone do not establish this.
        // Use the original term as its EUF name, avoiding duplicate array roots.
        array_ites.sort_unstable();
        for (term, cond, then_term, else_term) in array_ites {
            if !self.arrays.array_ite_definitions.insert(term) {
                continue;
            }
            self.scopes.trail.push(TrailOp::ArrayIteDefined { term });
            let cond_lit = self.encode_depth(cond, manager, 0);
            let then_eq = manager.mk_eq(term, then_term);
            let else_eq = manager.mk_eq(term, else_term);
            // Discover reads and extensionality for these conditional atoms
            // without promoting either equality to an asserted fact.
            self.register_ground_instance_root(then_eq, manager);
            self.register_ground_instance_root(else_eq, manager);
            let then_lit = self.encode_depth(then_eq, manager, 0);
            let else_lit = self.encode_depth(else_eq, manager, 0);
            self.sat.add_clause([cond_lit.negate(), then_lit]);
            self.sat.add_clause([cond_lit, else_lit]);
        }
        self.atoms.polarity_aware = polarity_aware;
    }

    /// Depth-tracked recursive Tseitin encoder: memo check, depth guard, then
    /// the arm dispatch in [`Solver::encode_depth_uncached`].
    ///
    /// # Memoisation (`Solver::encoded_terms`)
    ///
    /// Each term's clauses are emitted at most once per polarity coverage:
    /// without the memo, a shared sub-term of the hash-consed DAG was
    /// re-descended once per *edge*, which is `2^n` re-encodes and `2^n`
    /// duplicate clauses on a doubling DAG (each level referencing the
    /// previous twice) – a hang at roughly depth 40.  The assert-time
    /// pre-check `term_exceeds_encode_depth` cannot catch that input: it
    /// measures depth and deliberately prunes shared nodes.
    ///
    /// A cached entry is only reused when the polarity it was encoded under
    /// covers the polarity the current occurrence needs (see the field doc on
    /// [`Solver::encoded_terms`]): `And`/`Or` under `polarity_aware` emit only
    /// one implication direction, every other arm is polarity-independent.  On
    /// a widening miss the term is re-encoded, which appends the missing
    /// direction; re-emitting the direction that already exists only
    /// duplicates clauses and cannot change the encoded semantics.
    ///
    /// The memo is consulted *before* the depth guard: a hit means the term's
    /// full encoding already exists in the SAT core, so returning it is always
    /// complete, whereas the pre-memo code would have set
    /// [`Solver::encode_depth_exceeded`] even for an already-encoded term.
    ///
    /// # Depth guard
    ///
    /// When the structural recursion exceeds [`ENCODE_DEPTH_LIMIT`](super::super::ENCODE_DEPTH_LIMIT) we stop
    /// descending, set [`Solver::encode_depth_exceeded`], and return a fresh
    /// Encode the conditional-equality semantics of a non-Bool `ite` that appears
    /// as an operand of a theory equality `(= a b)`.
    ///
    /// `(= a (ite c t e))` (non-Bool sort) holds iff `(c -> a=t) & (~c -> a=e)`.
    /// EUF has no built-in `ite`, so without these clauses the `ite` is interned
    /// as an opaque leaf and the conditional equality never reaches congruence
    /// closure – a false-SAT on mux-heavy QF_UF (e.g. firewire). Only the forward
    /// direction is added (soundness needs the theory to detect every conflict);
    /// each generated `(= a t)` / `(= a e)` atom recurses through `encode_depth`,
    /// so nested `ite`s are handled. Bool-sorted `ite`s are left to the gate
    /// encoder.
    pub(crate) fn encode_nonbool_ite_equality(
        &mut self,
        eq_var: Var,
        lhs: TermId,
        rhs: TermId,
        manager: &mut TermManager,
        depth: u32,
    ) {
        nixie_core::stack_guard!();
        let eq_neg = Lit::neg(eq_var);
        for (a, b) in [(lhs, rhs), (rhs, lhs)] {
            let Some(bt) = manager.get(b) else {
                continue;
            };
            let TermKind::Ite(cond, then_br, else_br) = &bt.kind else {
                continue;
            };
            // Same scope as `eliminate_nonbool_ite`: only sorts EUF owns
            // (uninterpreted / Int / Real). BitVec/String/Float ite is
            // the theory encoder's business (it recurses through `ite`
            // directly when bit-blasting / axiomatising). Array ITEs receive
            // unconditional branch definitions in `encode_shared_interfaces`.
            if !needs_ite_elimination(bt.sort, manager) {
                continue;
            }
            // Clone out of the immutable borrow before mutating `manager`.
            let (cond, then_br, else_br) = (*cond, *then_br, *else_br);
            let cond_lit = self.encode_depth(cond, manager, depth + 1);
            let lt = manager.mk_eq(a, then_br);
            let le = manager.mk_eq(a, else_br);
            let lt_lit = self.encode_depth(lt, manager, depth + 1);
            let le_lit = self.encode_depth(le, manager, depth + 1);
            // eq &  c -> a=t
            self.sat.add_clause([eq_neg, cond_lit.negate(), lt_lit]);
            // eq & ~c -> a=e
            self.sat.add_clause([eq_neg, cond_lit, le_lit]);
            break; // handled the (a,b) direction; no need to also do (b,a)
        }
    }

    /// Eliminate every non-Bool `ite` from `term`, returning an equivalent term
    /// with the side-conditions conjoined.
    ///
    /// Each non-Bool `(ite c t e)` of sort `s` is replaced everywhere it appears
    /// by a fresh constant `v` of sort `s`, with two side-conditions conjoined:
    /// `(=> c (= v t))` and `(=> (not c) (= v e))`. Once encoded, these pin
    /// `(= v t)` when `c` is true and `(= v e)` when `c` is false, so EUF merges
    /// the selected branch – recovering the conditional-equality semantics an
    /// opaque `ite` leaf would lose. Handles `ite` in every position,
    /// superseding the narrower [`encode_nonbool_ite_equality`] clauses (kept as
    /// a no-op backstop). Bool-sorted `ite`s are left for the gate encoder. The
    /// fresh constant is keyed by the `ite`'s `TermId` (hash-consed, so a
    /// structurally identical `ite` shares one var across assertions).
    pub(crate) fn eliminate_nonbool_ite(
        &mut self,
        term: TermId,
        manager: &mut TermManager,
    ) -> TermId {
        use crate::prelude::FxHashMap;

        let mut map: FxHashMap<TermId, TermId> = FxHashMap::default();
        // First pass: assign a fresh var to each ite subterm whose sort the
        // pass actually owns (see `needs_ite_elimination`). BitVec/Array/
        // String/Float ite must be left intact: their theory encoders recurse
        // through `ite` directly (bit-blasting a mux), and several BV ops are
        // desugared into a BitVec ite, so eliminating them would delete the
        // structure the blaster recurses on and yield a false `sat`.
        // The walk (`collect_ground_subterms`) stops at quantifier binders but
        // descends into `let` – see its doc comment.
        for st in collect_ground_subterms(term, manager) {
            let Some(t) = manager.get(st) else {
                continue;
            };
            if matches!(t.kind, TermKind::Ite(..)) && needs_ite_elimination(t.sort, manager) {
                let is_set = matches!(
                    manager.sorts.get(t.sort).map(|s| &s.kind),
                    Some(nixie_core::SortKind::Set(_))
                );
                let v = manager.mk_var(
                    &nixie_core::reserved::reserved_name("ite", &st.0.to_string()),
                    t.sort,
                );
                self.ite.ite_result_terms.insert(v);
                map.insert(st, v);
                if is_set {
                    self.ite.set_ites_eliminated += 1;
                }
            }
        }
        if map.is_empty() {
            return term;
        }
        // Second pass: build side-conditions with inner ites already substituted.
        let mut side: Vec<TermId> = Vec::with_capacity(map.len() * 2);
        for (ite_term, v) in &map {
            let Some(t) = manager.get(*ite_term) else {
                continue;
            };
            let TermKind::Ite(c, tb, eb) = &t.kind else {
                continue;
            };
            let (c, tb, eb) = (*c, *tb, *eb);
            let c_sub = manager.substitute(c, &map);
            let t_sub = manager.substitute(tb, &map);
            let e_sub = manager.substitute(eb, &map);
            // Record the definition (branches substituted) so the mod-2
            // parity derivation (`derive_parity_lemmas`) can evaluate the
            // variable's two-phase image exactly.  Idempotent: the fresh
            // variable is keyed by the hash-consed `ite` term, so a
            // re-assertion of the same `ite` re-inserts the same entry.
            self.ite.ite_defs.insert(*v, (c_sub, t_sub, e_sub));
            let eq_v_t = manager.mk_eq(*v, t_sub);
            let eq_v_e = manager.mk_eq(*v, e_sub);
            let not_c = manager.mk_not(c_sub);
            side.push(manager.mk_implies(c_sub, eq_v_t));
            side.push(manager.mk_implies(not_c, eq_v_e));
            // Domain lemma for constant branches: `v` equals one of two
            // numeric constants, so `min <= v <= max` is implied – sound
            // by construction, and it hands the arithmetic solver the
            // finite interval *now* instead of only after the condition is
            // decided.  Without it, a `(= i_e (ite b_e 1 0))` link leaves
            // `i_e` an unbounded integer for LIA until CDCL case-splits
            // `b_e`, and parity-style obligations over linked variables
            // stall at `unknown` (obligation fuzzer finding: mixed
            // Bool+LIA parity, even charge, ~26 vertices) where the pure
            // CNF/BV realizations of the same obstruction are decided.
            if let Some((lo, hi)) = const_branch_bounds(t_sub, e_sub, manager) {
                side.push(manager.mk_le(*v, lo));
                side.push(manager.mk_ge(*v, hi));
            }
        }
        // Preserve define-fun body aliases / table-index keys across mux rewrite.
        // The alias machinery exists only to help flattened table indices inherit
        // bounds; with no tables it is pure overhead (on ite-heavy QF_UF like
        // firewire, `unit_eq_rep` balloons to tens of thousands of ordinary
        // `(= var var)` constraint equalities, and rebinding them per-mux turns a
        // 1.5s solve into 23s).  Skip unless this formula actually has tables.
        if !self.ite.table_index_terms.is_empty() {
            self.rebind_aliases_through_map(manager, &map);
            self.rebind_table_indices_through_map(manager, &map);
        }
        let rewritten = manager.substitute(term, &map);
        let mut parts = side;
        parts.insert(0, rewritten);
        manager.mk_and(parts)
    }

    /// Abstract compound Bool subterms that appear as (or under) uninterpreted-
    /// function arguments, replacing each with a fresh Bool variable plus a
    /// defining equality.
    ///
    /// EUF congruence compares applications by their arguments' classes, and Bool
    /// completion merges Bool *variables* with canonical true/false by SAT
    /// value. A compound Bool argument such as `(and a b)` is neither a variable
    /// (so not completed) nor encoded as a SAT atom when the application is a
    /// theory term the theory interns directly. Two such arguments that are
    /// logically equal but syntactically distinct never merge, and congruence
    /// over the application never fires – a false-SAT. Abstracting each to a
    /// fresh variable `v` with `(= v (and a b))` makes the argument a variable
    /// (now completed) while the defining equality ties `v` to the gate. Bool
    /// variables and Bool applications are left alone (already handled).
    pub(crate) fn abstract_compound_bool_args(
        &mut self,
        term: TermId,
        manager: &mut TermManager,
    ) -> TermId {
        use crate::prelude::FxHashMap;
        use nixie_core::ast::collect_subterms;

        let bool_sort = manager.sorts.bool_sort;
        let mut to_abstract: Vec<TermId> = Vec::new();
        // Identify compound Bool terms that are arguments of some Apply.
        for st in collect_subterms(term, manager) {
            let Some(t) = manager.get(st) else {
                continue;
            };
            if let TermKind::Apply { args, .. } = &t.kind {
                for &arg in args {
                    let Some(at) = manager.get(arg) else {
                        continue;
                    };
                    if at.sort == bool_sort
                        && !matches!(at.kind, TermKind::Var(_) | TermKind::Apply { .. })
                    {
                        to_abstract.push(arg);
                    }
                }
            }
        }
        if to_abstract.is_empty() {
            return term;
        }
        let mut map: FxHashMap<TermId, TermId> = FxHashMap::default();
        for arg in to_abstract {
            if map.contains_key(&arg) {
                continue;
            }
            let v = manager.mk_var(
                &nixie_core::reserved::reserved_name("boolarg", &arg.0.to_string()),
                bool_sort,
            );
            map.insert(arg, v);
        }
        let mut side: Vec<TermId> = Vec::with_capacity(map.len());
        for (arg, v) in &map {
            side.push(manager.mk_eq(*v, *arg));
        }
        let rewritten = manager.substitute(term, &map);
        let mut parts = side;
        parts.insert(0, rewritten);
        manager.mk_and(parts)
    }

    /// literal for the sub-term.  The truncated encoding is deliberately
    /// incomplete: `check` observes the flag and answers `Unknown` rather than
    /// crashing the process with a stack overflow or trusting a partial model.
    /// Nothing is memoised on this path – the term was *not* encoded, and a
    /// later shallower occurrence must still get a real encoding.
    /// The stand-in of the stack budget (`nixie_core::stack`): what the
    /// encoder's own depth limit hands back – the term's own atom, with the
    /// check flagged as over depth, so that it answers `unknown`.
    fn stack_budget_stand_in(&mut self, term: TermId) -> Lit {
        self.asserted.encode_depth_exceeded = true;
        let var = self.get_or_create_var(term);
        Lit::pos(var)
    }

    pub(crate) fn encode_depth(
        &mut self,
        term: TermId,
        manager: &mut TermManager,
        depth: u32,
    ) -> Lit {
        nixie_core::stack_guard!(self.stack_budget_stand_in(term));
        let lit = self.encode_depth_memoized(term, manager, depth);
        // Depth 0 is every *top-level* entry into the encoder – `encode`, and
        // the lemma emitters that call `encode_depth(.., 0)` directly.  The
        // trichotomy clauses owed by the atoms this encode just minted are
        // emitted here, before the caller adds the clause that will use them,
        // so no lemma can reach the SAT core with a numeric equality atom the
        // arithmetic solver cannot hear about.  See
        // [`Solver::pending_numeric_eq_splits`].
        if depth == 0 {
            self.drain_numeric_eq_splits(manager);
        }
        lit
    }

    pub(crate) fn encode_depth_memoized(
        &mut self,
        term: TermId,
        manager: &mut TermManager,
        depth: u32,
    ) -> Lit {
        nixie_core::stack_guard!(self.stack_budget_stand_in(term));
        // The polarity the And/Or arms would emit clauses under right now.
        // This must be the same lookup those arms perform; the map is not
        // mutated while an encode is in flight, so the two reads agree.
        let needed = if self.atoms.polarity_aware {
            self.atoms
                .polarities
                .get(&term)
                .copied()
                .unwrap_or(Polarity::Both)
        } else {
            Polarity::Both
        };
        if let Some(&(lit, cached)) = self.atoms.encoded_terms.get(&term) {
            if cached == Polarity::Both || cached == needed {
                return lit;
            }
        }
        if depth > super::super::encode_depth_limit() {
            self.asserted.encode_depth_exceeded = true;
            let var = self.get_or_create_var(term);
            return Lit::pos(var);
        }
        let lit = self.encode_depth_uncached(term, manager, depth);
        // The And/Or arms have already inserted their entry with the polarity
        // they actually used; every other arm's clause set is
        // polarity-independent, so `Both` is the correct coverage for it.
        if !self.atoms.encoded_terms.contains_key(&term) {
            self.memoize_encoding(term, lit, Polarity::Both);
        }
        lit
    }

    /// Whether any subterm is an `ite` (the assertion fold pass's cost
    /// gate at its call sites): explicit-stack, early-exit, DAG-safe walk
    /// in the `subtree_has_set_or_bag_sort` shape.  The fold only pays
    /// its composition on assertions that carry the structure it feeds
    /// on; every other goal skips it outright.
    pub(crate) fn subtree_has_ite(&self, term: TermId, manager: &TermManager) -> bool {
        // Delegates to the manager's memoized `contains_ite` (completed
        // negative traversals cache every visited subterm, so sibling
        // assertions sharing a meganode prefix stop re-walking it – the
        // local walk below was the per-assert cost on QF_BV-class input).
        manager.contains_ite(term)
    }

    /// Whether any subterm of `term` has a set- or bag-sorted type.
    /// Explicit-stack walk with a `seen` memo (linear in the term's unique
    /// DAG nodes); used to gate the per-assertion set/bag survey.
    pub(crate) fn subtree_has_set_or_bag_sort(&self, term: TermId, manager: &TermManager) -> bool {
        // Delegates to the manager's memoized `contains_set_or_bag_sort`
        // (same shape as `contains_quantifier`: negative traversals cache
        // every visited subterm – the per-assert survey gate becomes a
        // set lookup after the first assertion over a shared prefix).
        manager.contains_set_or_bag_sort(term)
    }

    /// The bag-sorted equality atoms the *user* wrote: in this term and in
    /// every earlier certificate assertion (the untouched copies). Used by
    /// the bag reduction to exempt user equalities from the
    /// minted-atom witness suppression.
    pub(crate) fn bag_user_eq_atoms(
        &self,
        term: TermId,
        manager: &TermManager,
    ) -> FxHashSet<TermId> {
        let mut out = FxHashSet::default();
        let bag_es = |t: TermId| -> Option<nixie_core::SortId> {
            manager
                .sorts
                .get(manager.get(t)?.sort)
                .and_then(|s| match &s.kind {
                    nixie_core::SortKind::Bag(e) => Some(*e),
                    _ => None,
                })
        };
        let mut stack: Vec<TermId> = self.asserted.certificate_assertions.clone();
        stack.push(term);
        let mut seen = FxHashSet::default();
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            let Some(data) = manager.get(t) else { continue };
            if let TermKind::Eq(a, b) = &data.kind
                && bag_es(*a).is_some()
                && bag_es(*b).is_some()
            {
                out.insert(t);
            }
            stack.extend(nixie_core::ast::traversal::get_children(&data.kind));
        }
        out
    }

    /// The arm dispatch of the Tseitin encoder.  Only called by
    /// [`Solver::encode_depth`], which owns the memo lookup and the depth
    /// guard; recursive descent goes back through `encode_depth` so every
    /// sub-term gets both.
    pub(crate) fn encode_depth_uncached(
        &mut self,
        term: TermId,
        manager: &mut TermManager,
        depth: u32,
    ) -> Lit {
        nixie_core::stack_guard!(self.stack_budget_stand_in(term));
        // Clone the term data to avoid borrowing issues
        let Some(t) = manager.get(term).cloned() else {
            let var = self.get_or_create_var(term);
            return Lit::pos(var);
        };

        match &t.kind {
            TermKind::Sequence(_, _) => {
                self.sets.set_terms_unconstrained = true;
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            // A membership or subset atom is an opaque Boolean *to the SAT
            // layer*, but it is not unconstrained: `set_theory::reduce` has
            // already conjoined its defining axioms onto the assertion, so the
            // propositional structure and EUF decide it. No honesty gate is
            // needed here – only `set.card`, which the reduction does not
            // cover, still raises one.
            TermKind::SetMember(_, _) | TermKind::SetSubset(_, _) => {
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            // `bag.member` and `bag.subbag` are opaque Booleans to the SAT
            // layer, with their defining axioms conjoined by
            // `bag_theory::reduce` – the same contract as the set atoms.
            TermKind::BagMember(_, _) | TermKind::BagSubbag(_, _) => {
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            // A relation compound in atom position: the reduction defines
            // its memberships, but if it reached here *before* that (or a
            // construct the reduction declines), the honesty gate keeps the
            // verdict honest – the same rule as the set constructor arm in
            // the main encoder.
            TermKind::SetRelJoin(_, _)
            | TermKind::SetRelProduct(_, _)
            | TermKind::SetRelTranspose(_)
            | TermKind::SetRelIden(_) => {
                self.sets.set_terms_unconstrained = true;
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            // A bag compound in atom position: `bag_theory::reduce` conjoins
            // its defining axioms onto the assertion; one that reached here
            // anyway (or a construct the reduction declines) keeps the
            // honesty gate up – the same rule as the relation compounds.
            TermKind::BagEmpty(_)
            | TermKind::BagMake(_, _)
            | TermKind::BagUnionMax(_, _)
            | TermKind::BagUnionDisjoint(_, _)
            | TermKind::BagInterMin(_, _)
            | TermKind::BagDifferenceSubtract(_, _)
            | TermKind::BagDifferenceRemove(_, _)
            | TermKind::BagCount(_, _)
            | TermKind::BagCard(_)
            | TermKind::BagSetof(_) => {
                self.sets.set_terms_unconstrained = true;
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            // `bag.choose` is element-sorted, so a well-typed formula never
            // reaches here (a literal is expected); the arm exists so the
            // encoder stays exhaustive, and keeps the honesty gate up the
            // same way the bag compounds' arm does. `bag.map`/`bag.filter`
            // are bag compounds of the same kind as the arm above.
            TermKind::BagChoose(_) | TermKind::BagMap { .. } | TermKind::BagFilter { .. } => {
                self.sets.set_terms_unconstrained = true;
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            // `bag.fold` in atom position (a `Bool` accumulator): an opaque
            // Boolean to the SAT layer whose defining equation – the
            // unrolled chain, or nothing when declined – the reduction
            // conjoined onto the assertion, exactly the `bag.member`
            // contract. The gate is NOT raised here: a declined fold
            // already raised it at the reduction, and a defined fold is
            // fully constrained by its equation.
            TermKind::BagFold { .. } => {
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            TermKind::True => {
                let var = self.get_or_create_var(manager.mk_true());
                self.sat.add_clause([Lit::pos(var)]);
                Lit::pos(var)
            }
            TermKind::False => {
                let var = self.get_or_create_var(manager.mk_false());
                self.sat.add_clause([Lit::neg(var)]);
                Lit::pos(var)
            }
            TermKind::Var(_) => self.encode_depth_var(term, &t, manager),
            TermKind::Not(arg) => {
                let arg_lit = self.encode_depth(*arg, manager, depth + 1);
                arg_lit.negate()
            }
            TermKind::And(args) => self.encode_depth_and(term, args, manager, depth),
            TermKind::Or(args) => self.encode_depth_or(term, args, manager, depth),
            TermKind::Xor(lhs, rhs) => {
                let lhs_lit = self.encode_depth(*lhs, manager, depth + 1);
                let rhs_lit = self.encode_depth(*rhs, manager, depth + 1);

                let result_var = self.get_or_create_var(term);
                let result = Lit::pos(result_var);

                // result <=> (lhs xor rhs)
                // result <=> (lhs and ~rhs) or (~lhs and rhs)

                // result => (lhs or rhs)
                self.sat.add_clause([result.negate(), lhs_lit, rhs_lit]);
                // result => (~lhs or ~rhs)
                self.sat
                    .add_clause([result.negate(), lhs_lit.negate(), rhs_lit.negate()]);

                // (lhs and ~rhs) => result
                self.sat.add_clause([lhs_lit.negate(), rhs_lit, result]);
                // (~lhs and rhs) => result
                self.sat.add_clause([lhs_lit, rhs_lit.negate(), result]);

                result
            }
            TermKind::Implies(lhs, rhs) => {
                let lhs_lit = self.encode_depth(*lhs, manager, depth + 1);
                let rhs_lit = self.encode_depth(*rhs, manager, depth + 1);

                let result_var = self.get_or_create_var(term);
                let result = Lit::pos(result_var);

                // result <=> (~lhs or rhs)
                // result => ~lhs or rhs
                self.sat
                    .add_clause([result.negate(), lhs_lit.negate(), rhs_lit]);

                // (~lhs or rhs) => result
                // lhs or result, ~rhs or result
                self.sat.add_clause([lhs_lit, result]);
                self.sat.add_clause([rhs_lit.negate(), result]);

                result
            }
            TermKind::Ite(cond, then_br, else_br) => {
                let cond_lit = self.encode_depth(*cond, manager, depth + 1);
                let then_lit = self.encode_depth(*then_br, manager, depth + 1);
                let else_lit = self.encode_depth(*else_br, manager, depth + 1);

                let result_var = self.get_or_create_var(term);
                let result = Lit::pos(result_var);

                // result <=> (cond ? then : else)
                // cond and result => then
                self.sat
                    .add_clause([cond_lit.negate(), result.negate(), then_lit]);
                // cond and then => result
                self.sat
                    .add_clause([cond_lit.negate(), then_lit.negate(), result]);

                // ~cond and result => else
                self.sat.add_clause([cond_lit, result.negate(), else_lit]);
                // ~cond and else => result
                self.sat.add_clause([cond_lit, else_lit.negate(), result]);

                result
            }
            TermKind::Eq(lhs, rhs) => self.encode_depth_eq(term, lhs, rhs, manager, depth),
            TermKind::Distinct(args) => self.encode_depth_distinct(term, args, manager, depth),
            TermKind::Let { bindings, body } => {
                // For encoding, we can substitute the bindings into the body
                // This is a simplification - a more sophisticated approach would
                // memoize the bindings
                let substituted = *body;
                for (name, value) in bindings.iter().rev() {
                    // In a full implementation, we'd perform proper substitution
                    // For now, just encode the body directly
                    let _ = (name, value);
                }
                self.encode_depth(substituted, manager, depth + 1)
            }
            // Theory atoms (arithmetic, bitvec, arrays, UF)
            // These get fresh boolean variables - the theory solver handles the semantics
            TermKind::IntConst(_) | TermKind::RealConst(_) | TermKind::BitVecConst { .. } => {
                // Constants are theory terms, not boolean formulas
                // Should not appear at top level in boolean context
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            TermKind::Neg(_)
            | TermKind::Exp(_)
            | TermKind::Log(_)
            | TermKind::Sin(_)
            | TermKind::Cos(_)
            | TermKind::Atan(_)
            | TermKind::Sqrt(_)
            | TermKind::Add(_)
            | TermKind::Sub(_, _)
            | TermKind::Mul(_)
            | TermKind::Div(_, _)
            | TermKind::Mod(_, _) => {
                // Arithmetic terms - should not appear at boolean top level
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            TermKind::Lt(lhs, rhs) => {
                // Arithmetic predicate: lhs < rhs
                let var = self.get_or_create_var(term);
                self.record_constraint(var, Constraint::Lt(*lhs, *rhs));
                // Parse and store linear constraint for ArithSolver
                if let Some(parsed) =
                    self.parse_arith_comparison(*lhs, *rhs, ArithConstraintType::Lt, term, manager)
                {
                    self.atoms.var_to_parsed_arith.insert(var, parsed);
                }
                // Track theory variables for model extraction
                self.track_theory_vars(*lhs, manager);
                self.track_theory_vars(*rhs, manager);
                Lit::pos(var)
            }
            TermKind::Le(lhs, rhs) => {
                // Arithmetic predicate: lhs <= rhs
                let var = self.get_or_create_var(term);
                self.record_constraint(var, Constraint::Le(*lhs, *rhs));
                // Parse and store linear constraint for ArithSolver
                if let Some(parsed) =
                    self.parse_arith_comparison(*lhs, *rhs, ArithConstraintType::Le, term, manager)
                {
                    self.atoms.var_to_parsed_arith.insert(var, parsed);
                }
                // Track theory variables for model extraction
                self.track_theory_vars(*lhs, manager);
                self.track_theory_vars(*rhs, manager);
                Lit::pos(var)
            }
            TermKind::Gt(lhs, rhs) => {
                // Arithmetic predicate: lhs > rhs
                let var = self.get_or_create_var(term);
                self.record_constraint(var, Constraint::Gt(*lhs, *rhs));
                // Parse and store linear constraint for ArithSolver
                if let Some(parsed) =
                    self.parse_arith_comparison(*lhs, *rhs, ArithConstraintType::Gt, term, manager)
                {
                    self.atoms.var_to_parsed_arith.insert(var, parsed);
                }
                // Track theory variables for model extraction
                self.track_theory_vars(*lhs, manager);
                self.track_theory_vars(*rhs, manager);
                Lit::pos(var)
            }
            TermKind::Ge(lhs, rhs) => {
                // Arithmetic predicate: lhs >= rhs
                let var = self.get_or_create_var(term);
                self.record_constraint(var, Constraint::Ge(*lhs, *rhs));
                // Parse and store linear constraint for ArithSolver
                if let Some(parsed) =
                    self.parse_arith_comparison(*lhs, *rhs, ArithConstraintType::Ge, term, manager)
                {
                    self.atoms.var_to_parsed_arith.insert(var, parsed);
                }
                // Track theory variables for model extraction
                self.track_theory_vars(*lhs, manager);
                self.track_theory_vars(*rhs, manager);
                Lit::pos(var)
            }
            TermKind::BvConcat(_, _)
            | TermKind::BvExtract { .. }
            | TermKind::BvNot(_)
            | TermKind::BvAnd(_, _)
            | TermKind::BvOr(_, _)
            | TermKind::BvXor(_, _)
            | TermKind::BvShl(_, _)
            | TermKind::BvLshr(_, _)
            | TermKind::BvAshr(_, _) => {
                // Bitvector terms - should not appear at boolean top level
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            TermKind::BvAdd(_, _) | TermKind::BvSub(_, _) => {
                // Ring operations: recorded for the unified-blasting routing
                // gate (`bv_unified::bv_unified_window_open` – ring-dominated
                // formulas with the arith relaxation active stay lazy).
                self.bv_route.has_bv_ring_ops = true;
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            TermKind::BvMul(lhs, _) => {
                self.bv_route.has_bv_ring_ops = true;
                // Wide multipliers keep the dispatch under stage-4 routing
                // (CEGAR preservation; over-approximates the abstraction's
                // non-constant-operand condition).
                if manager
                    .get(*lhs)
                    .and_then(|t| manager.sorts.get(t.sort))
                    .and_then(|s| s.bitvec_width())
                    .is_some_and(|w| w >= 32)
                {
                    self.bv_route.has_bv_wide_mul = true;
                }
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            TermKind::BvUdiv(_, _)
            | TermKind::BvSdiv(_, _)
            | TermKind::BvUrem(_, _)
            | TermKind::BvSrem(_, _) => {
                // Bitvector arithmetic terms (division/remainder)
                // Mark that we have arithmetic BV ops for conflict checking
                self.bv_route.has_bv_arith_ops = true;
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            TermKind::BvUlt(lhs, rhs) => {
                // Bitvector unsigned less-than: treat as integer comparison
                let var = self.get_or_create_var(term);
                self.record_constraint(var, Constraint::Lt(*lhs, *rhs));
                // Parse as arithmetic constraint (bitvector as bounded integer)
                if let Some(parsed) =
                    self.parse_arith_comparison(*lhs, *rhs, ArithConstraintType::Lt, term, manager)
                {
                    self.atoms.var_to_parsed_arith.insert(var, parsed);
                }
                // Track theory variables for model extraction
                self.track_theory_vars(*lhs, manager);
                self.track_theory_vars(*rhs, manager);
                Lit::pos(var)
            }
            TermKind::BvUle(lhs, rhs) => {
                // Bitvector unsigned less-than-or-equal: treat as integer comparison
                let var = self.get_or_create_var(term);
                self.record_constraint(var, Constraint::Le(*lhs, *rhs));
                if let Some(parsed) =
                    self.parse_arith_comparison(*lhs, *rhs, ArithConstraintType::Le, term, manager)
                {
                    self.atoms.var_to_parsed_arith.insert(var, parsed);
                }
                // Track theory variables for model extraction
                self.track_theory_vars(*lhs, manager);
                self.track_theory_vars(*rhs, manager);
                Lit::pos(var)
            }
            TermKind::BvSlt(lhs, rhs) => {
                // Bitvector *signed* less-than.  The `Constraint::Lt` recorded
                // here is consumed by the BV theory path in
                // `TheoryManager::process_constraint`, which recovers the
                // signedness from this term's `TermKind` and asserts a proper
                // two's-complement `assert_slt` into the BV solver.
                //
                // We deliberately do NOT populate `var_to_parsed_arith`: that
                // path parses BV operands as plain *unsigned* non-negative
                // integers and asserts them into the linear ArithSolver.  For a
                // signed comparison that is wrong – mixing signed and unsigned
                // orders over the same shared integer variable yields spurious
                // UNSAT (e.g. `(bvslt x #b0000) ∧ (bvult #b0100 x)` is SAT with
                // x = 9, but the unsigned arith parse derives x < 0 ∧ x > 4).
                // Signed BV comparisons therefore stay purely in the BV solver.
                let var = self.get_or_create_var(term);
                self.record_constraint(var, Constraint::Lt(*lhs, *rhs));
                // Track theory variables for model extraction
                self.track_theory_vars(*lhs, manager);
                self.track_theory_vars(*rhs, manager);
                Lit::pos(var)
            }
            TermKind::BvSle(lhs, rhs) => {
                // Bitvector *signed* less-than-or-equal.  As for `BvSlt`, the
                // recorded `Constraint::Le` is handled with correct signed
                // (two's-complement) semantics by the BV theory path.  We do NOT
                // create a `var_to_parsed_arith` entry, because the linear-arith
                // parse treats BV operands as unsigned non-negative integers and
                // would mix signed/unsigned orders in one integer space,
                // producing spurious UNSAT.  Signed BV comparisons stay purely
                // in the BV solver.
                let var = self.get_or_create_var(term);
                self.record_constraint(var, Constraint::Le(*lhs, *rhs));
                // Track theory variables for model extraction
                self.track_theory_vars(*lhs, manager);
                self.track_theory_vars(*rhs, manager);
                Lit::pos(var)
            }
            // A set-sorted or Int-sorted set term reaching the Tseitin encoder
            // is being used where a literal is expected. There is no set
            // theory to give it meaning, so it becomes an opaque atom and the
            // honesty gate degrades any resulting `Sat` to `Unknown` – see
            // `Solver::set_terms_unconstrained`.
            TermKind::SetEmpty(_)
            | TermKind::SetUniv(_)
            | TermKind::SetSingleton(_)
            | TermKind::SetUnion(_, _)
            | TermKind::SetInter(_, _)
            | TermKind::SetMinus(_, _)
            | TermKind::SetCard(_)
            | TermKind::SetComplement(_)
            | TermKind::SetChoose(_) => {
                self.sets.set_terms_unconstrained = true;
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            // A finite-field term reaching the Tseitin encoder means the
            // eager FF dispatch declined the goal (mixed logic, Boolean
            // structure beyond its scope, or the dispatch's budget). No
            // engine here owns field semantics – an FF atom is not a free
            // Boolean – so the honesty gate degrades any resulting `Sat` to
            // `Unknown`; see `Solver::ff_terms_unconstrained`.
            TermKind::FfConst { .. }
            | TermKind::FfAdd(_)
            | TermKind::FfMul(_)
            | TermKind::FfNeg(_)
            | TermKind::FfBitsum(_) => {
                self.ff.ff_terms_unconstrained = true;
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            TermKind::Select(_, _) | TermKind::Store(_, _, _) => {
                self.encode_depth_select_store(term, manager)
            }
            TermKind::Apply { .. } => {
                // Uninterpreted function application - theory term
                let var = self.get_or_create_var(term);
                // Register Bool-valued function applications as theory
                // constraints so that EUF congruence closure can detect
                // conflicts when the SAT solver assigns opposite polarities
                // to congruent applications (e.g., t(m)=true, t(co)=false,
                // but m=co implies t(m)=t(co)).
                if t.sort == manager.sorts.bool_sort {
                    self.record_constraint(var, Constraint::BoolApp(term));
                }
                Lit::pos(var)
            }
            // Quantifiers are *registered* with MBQI / E-matching by
            // `register_asserted_quantifiers`, which runs on the asserted spine
            // before this encoder does.  This pass is the Tseitin transform and
            // is polarity-blind by construction, so it must not decide which
            // quantifiers are facts: MBQI turns a registered universal into
            // ground unit clauses, and registering one that sits behind a
            // polarity boundary refuted satisfiable formulas such as
            // `(not (forall ((x Int)) (P x))) ∧ (not (P 5))`.
            TermKind::Forall { .. } | TermKind::Exists { .. } => {
                self.quant.has_quantifiers = true;
                // Create a boolean variable for the quantifier
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            // String operations - theory terms and predicates
            TermKind::StringLit(_)
            | TermKind::StrConcat(_, _)
            | TermKind::StrLen(_)
            | TermKind::StrSubstr(_, _, _)
            | TermKind::StrAt(_, _)
            | TermKind::StrReplace(_, _, _)
            | TermKind::StrReplaceAll(_, _, _)
            | TermKind::StrReplaceRe(_, _, _)
            | TermKind::StrReplaceReAll(_, _, _)
            | TermKind::StrToInt(_)
            | TermKind::IntToStr(_)
            | TermKind::StrToCode(_)
            | TermKind::StrFromCode(_)
            | TermKind::StrInRe(_, _) => {
                // String terms - theory solver handles these
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            TermKind::StrContains(_, _)
            | TermKind::StrPrefixOf(_, _)
            | TermKind::StrSuffixOf(_, _)
            | TermKind::StrLt(_, _)
            | TermKind::StrLe(_, _)
            | TermKind::StrIndexOf(_, _, _) => {
                // String predicates - theory atoms
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            // Floating-point constants and special values
            TermKind::FpLit { .. }
            | TermKind::FpPlusInfinity { .. }
            | TermKind::FpMinusInfinity { .. }
            | TermKind::FpPlusZero { .. }
            | TermKind::FpMinusZero { .. }
            | TermKind::FpNaN { .. } => {
                // FP constants - theory terms
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            // Floating-point operations
            TermKind::FpAbs(_)
            | TermKind::FpNeg(_)
            | TermKind::FpSqrt(_, _)
            | TermKind::FpRoundToIntegral(_, _)
            | TermKind::FpAdd(_, _, _)
            | TermKind::FpSub(_, _, _)
            | TermKind::FpMul(_, _, _)
            | TermKind::FpDiv(_, _, _)
            | TermKind::FpRem(_, _)
            | TermKind::FpMin(_, _)
            | TermKind::FpMax(_, _)
            | TermKind::FpFma(_, _, _, _) => {
                // FP operations - theory terms
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            // Floating-point predicates: theory atoms, AND EUF-tracked
            // (`Constraint::BoolApp`) so a positive assignment reaches the
            // same-argument refutation in `process_constraint`
            // (`fp.lt x x` / `fp.gt x x` are false for EVERY `x`, NaN
            // included, so a positive assignment whose operand classes
            // merge is a conflict carrying the merge's explanation).
            TermKind::FpLeq(_, _)
            | TermKind::FpLt(_, _)
            | TermKind::FpGeq(_, _)
            | TermKind::FpGt(_, _)
            | TermKind::FpEq(_, _)
            | TermKind::FpIsNormal(_)
            | TermKind::FpIsSubnormal(_)
            | TermKind::FpIsZero(_)
            | TermKind::FpIsInfinite(_)
            | TermKind::FpIsNaN(_)
            | TermKind::FpIsNegative(_)
            | TermKind::FpIsPositive(_) => {
                let var = self.get_or_create_var(term);
                self.record_constraint(var, Constraint::BoolApp(term));
                Lit::pos(var)
            }
            // Floating-point conversions
            TermKind::FpToFp { .. }
            | TermKind::FpToSBV { .. }
            | TermKind::FpToUBV { .. }
            | TermKind::FpToReal(_)
            | TermKind::RealToFp { .. }
            | TermKind::SBVToFp { .. }
            | TermKind::UBVToFp { .. } => {
                // FP conversions - theory terms
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            // Datatype operations
            TermKind::DtConstructor { .. }
            | TermKind::DtTester { .. }
            | TermKind::DtSelector { .. } => {
                // Datatype operations - theory terms
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
            // Match expressions on datatypes
            TermKind::Match { .. } => {
                // Match expressions - theory terms
                let var = self.get_or_create_var(term);
                Lit::pos(var)
            }
        }
    }

    /// The `Var` arm of [`Self::encode_depth_uncached`], moved out whole.
    fn encode_depth_var(
        &mut self,
        term: TermId,
        t: &nixie_core::ast::Term,
        manager: &mut TermManager,
    ) -> Lit {
        let var = self.get_or_create_var(term);
        // Bool completion: register Bool-sorted variables so EUF merges
        // them with the canonical true/false node by SAT value. Two Bool
        // variables with the same value ARE equal (Bool has two values),
        // and this is what lets congruence fire over UF applications that
        // take Bool arguments. Without it, distinct-but-equal Bool terms
        // stay in separate classes and f(b1)=f(b2) is never derived.
        if t.sort == manager.sorts.bool_sort {
            self.record_constraint(var, Constraint::BoolApp(term));
        }
        // Track theory terms for model extraction
        let is_int = t.sort == manager.sorts.int_sort;
        let is_real = t.sort == manager.sorts.real_sort;

        if is_int || is_real {
            // Track arithmetic terms
            if !self.arith_enc.arith_terms.contains(&term) {
                self.arith_enc.arith_terms.insert(term);
                self.scopes.trail.push(TrailOp::ArithTermAdded { term });
                // Register with arithmetic solver; Int-sorted terms
                // are integer variables (per-sort integrality).
                if is_int {
                    self.arith.intern_integer(term);
                } else {
                    self.arith.intern(term);
                }
            }
        } else if let Some(sort) = manager.sorts.get(t.sort)
            && sort.is_bitvec()
            && !self.bv_route.bv_terms.contains(&term)
        {
            if matches!(
                sort.kind,
                nixie_core::SortKind::Set(_) | nixie_core::SortKind::Bag(_)
            ) {
                self.sets.has_set_or_bag_terms = true;
            }
            self.bv_route.bv_terms.insert(term);
            self.scopes.trail.push(TrailOp::BvTermAdded { term });
            // Register with BV solver if not already registered
            if let Some(width) = sort.bitvec_width() {
                self.bv_new_free_vector(term, width);
            }
            // Bit-vector content present: fall back to the cadical
            // focused-mode VMTF scores (see `Solver::new`'s
            // `focused_vmtf` note).  The embedded BV solver has a
            // latent, trajectory-dependent hanging-unit defect that a
            // changed outer search order can expose as a spurious
            // conflict inside its probes
            // (`bv_disjunction_requires_concrete_model_eval_unsat`);
            // until that is root-caused, keep bit-vector problems on
            // the exact search shape they were validated under.
            // Non-BV logics (the QF_UF family this switch was measured
            // on, 91:45 vs VMTF-focused) keep the VSIDS schedule.
            if self.sat.is_focused_vmtf_enabled() {
                self.sat.restore_focused_vmtf();
            }
        }
        Lit::pos(var)
    }

    /// The `and` arm of [`Self::encode_depth_uncached`], moved out whole.
    fn encode_depth_and(
        &mut self,
        term: TermId,
        args: &[TermId],
        manager: &mut TermManager,
        depth: u32,
    ) -> Lit {
        nixie_core::stack_guard!(self.stack_budget_stand_in(term));
        let result_var = self.get_or_create_var(term);
        let result = Lit::pos(result_var);

        let mut arg_lits: Vec<Lit> = Vec::new();
        for &arg in args {
            arg_lits.push(self.encode_depth(arg, manager, depth + 1));
        }

        // Get polarity for optimization
        let polarity = if self.atoms.polarity_aware {
            self.atoms
                .polarities
                .get(&term)
                .copied()
                .unwrap_or(Polarity::Both)
        } else {
            Polarity::Both
        };

        // result => all args (needed when result is positive)
        // ~result or arg1, ~result or arg2, ...
        if polarity != Polarity::Negative {
            for &arg in &arg_lits {
                self.sat.add_clause([result.negate(), arg]);
            }
        }

        // all args => result (needed when result is negative)
        // ~arg1 or ~arg2 or ... or result
        if polarity != Polarity::Positive {
            let mut clause: Vec<Lit> = arg_lits.iter().map(|l| l.negate()).collect();
            clause.push(result);
            self.sat.add_clause(clause);
        }

        // Record the polarity these clauses were emitted under; a later
        // occurrence needing the other direction must re-encode (see
        // `encode_depth`).  An overwriting write (not `or_insert`) so a
        // widening re-encode upgrades a previously narrower entry.
        self.memoize_encoding(term, result, polarity);

        result
    }

    /// The `or` arm of [`Self::encode_depth_uncached`], moved out whole.
    fn encode_depth_or(
        &mut self,
        term: TermId,
        args: &[TermId],
        manager: &mut TermManager,
        depth: u32,
    ) -> Lit {
        nixie_core::stack_guard!(self.stack_budget_stand_in(term));
        let result_var = self.get_or_create_var(term);
        let result = Lit::pos(result_var);

        let mut arg_lits: Vec<Lit> = Vec::new();
        for &arg in args {
            arg_lits.push(self.encode_depth(arg, manager, depth + 1));
        }

        // Get polarity for optimization
        let polarity = if self.atoms.polarity_aware {
            self.atoms
                .polarities
                .get(&term)
                .copied()
                .unwrap_or(Polarity::Both)
        } else {
            Polarity::Both
        };

        // result => some arg (needed when result is positive)
        // ~result or arg1 or arg2 or ...
        if polarity != Polarity::Negative {
            let mut clause: Vec<Lit> = vec![result.negate()];
            clause.extend(arg_lits.iter().copied());
            self.sat.add_clause(clause);
        }

        // some arg => result (needed when result is negative)
        // ~arg1 or result, ~arg2 or result, ...
        if polarity != Polarity::Positive {
            for &arg in &arg_lits {
                self.sat.add_clause([arg.negate(), result]);
            }
        }

        // Same polarity bookkeeping as the `And` arm above.
        self.memoize_encoding(term, result, polarity);

        result
    }

    /// The `=` arm of [`Self::encode_depth_uncached`], moved out whole.
    fn encode_depth_eq(
        &mut self,
        term: TermId,
        lhs: &TermId,
        rhs: &TermId,
        manager: &mut TermManager,
        depth: u32,
    ) -> Lit {
        nixie_core::stack_guard!(self.stack_budget_stand_in(term));
        // Check if this is a boolean equality or theory equality
        // Extract the array domain sort (if any) in a SEPARATE borrow
        // before `lhs_term`, and immediately pre-create the
        // extensionality witness terms (mk_var/mk_select) while
        // `manager` is free – `lhs_term` below will borrow it
        // immutably for the rest of this arm.
        let array_domain_sort = manager.get(*lhs).and_then(|t| {
            manager.sorts.get(t.sort).and_then(|s| {
                if let SortKind::Array { domain, .. } = s.kind {
                    Some(domain)
                } else {
                    None
                }
            })
        });
        let lhs_is_array = array_domain_sort.is_some();
        if lhs_is_array {
            self.arrays.has_array_ops = true;
            if let Some(domain) = array_domain_sort {
                let (lo, hi) = if lhs.raw() <= rhs.raw() {
                    (lhs.raw(), rhs.raw())
                } else {
                    (rhs.raw(), lhs.raw())
                };
                let k = manager.mk_var(
                    &format!(
                        "{}{lo}!{hi}",
                        nixie_core::reserved::ARRAY_EXT_WITNESS_PREFIX
                    ),
                    domain,
                );
                let sa = manager.mk_select(*lhs, k);
                let sb = manager.mk_select(*rhs, k);
                self.arrays
                    .array_theory
                    .add_ext_witness(*lhs, *rhs, k, sa, sb);
            }
        }
        let lhs_term = manager.get(*lhs);
        let is_bool_eq = lhs_term.is_some_and(|t| t.sort == manager.sorts.bool_sort);

        if is_bool_eq {
            // Boolean equality: encode as iff
            let lhs_lit = self.encode_depth(*lhs, manager, depth + 1);
            let rhs_lit = self.encode_depth(*rhs, manager, depth + 1);

            let result_var = self.get_or_create_var(term);
            let result = Lit::pos(result_var);

            // result <=> (lhs <=> rhs)
            // result => (lhs => rhs) and (rhs => lhs)
            self.sat
                .add_clause([result.negate(), lhs_lit.negate(), rhs_lit]);
            self.sat
                .add_clause([result.negate(), rhs_lit.negate(), lhs_lit]);

            // (lhs <=> rhs) => result
            self.sat.add_clause([lhs_lit, rhs_lit, result]);
            self.sat
                .add_clause([lhs_lit.negate(), rhs_lit.negate(), result]);

            // ALSO register this equality as a theory constraint so EUF
            // learns `lhs = rhs` and propagates congruence to Bool-sorted
            // function applications. The iff gate handles pure-boolean
            // propagation but cannot express congruence: `a = a'` (a Bool
            // equality) must force `f(a) = f(a')` for a Bool-returning f.
            // Without this EUF never merges the operands, that congruence
            // is lost, and QF_UF problems over Bool-sorted UF go false-SAT.
            // Both the iff gate and the theory constraint are sound and
            // complementary: when `result` is true the iff clauses force
            // equal SAT values *and* EUF merges them; when false EUF
            // records the disequality.
            self.record_constraint(result_var, Constraint::Eq(*lhs, *rhs));
            self.track_theory_vars(*lhs, manager);
            self.track_theory_vars(*rhs, manager);

            result
        } else {
            // Theory equality: create a fresh boolean variable
            // Store the constraint for theory propagation
            let var = self.get_or_create_var(term);
            self.record_constraint(var, Constraint::Eq(*lhs, *rhs));

            // Track theory variables for model extraction
            self.track_theory_vars(*lhs, manager);
            self.track_theory_vars(*rhs, manager);

            // Soundness: an equality between array-sorted terms (e.g.
            // `(= (store ...) (store ...))` or `(= (store ...) b)`) is
            // *not* a free Boolean – it can only be satisfied/discharged
            // by the array decision procedure (read-over-write +
            // extensionality).  The operands are array terms, so flag
            // `has_array_ops` so `check_core`'s lazy array-axiom
            // refinement loop actually runs; otherwise the atom is left
            // as an unconstrained Boolean and a spurious `sat` is
            // reported for an UNSAT goal (observed on the `storecomm`
            // family: a disequality of two provably-equal store chains).
            // (Extensionality witness was pre-created above, before
            // `lhs_term` borrowed `manager` – no action needed here.)

            // Pre-parse arithmetic equality for ArithSolver
            // Only for Int/Real sorts, not BitVec
            let is_arith = lhs_term.is_some_and(|t| {
                t.sort == manager.sorts.int_sort || t.sort == manager.sorts.real_sort
            });
            if is_arith {
                // Array read-over-write and extensionality introduce
                // families of numeric equality guards.  Their natural
                // first candidate is the non-aliasing branch (distinct
                // indices); letting random polarity/rephasing flip a
                // few guards creates mutually inconsistent partial
                // tableaux that are expensive to repair.  Preserve the
                // ordinary negative phase deterministically once array
                // structure is present.  This is not an assignment:
                // asserted equalities and lemma propagation still force
                // `var` true in the usual way.
                if self.arrays.has_array_ops {
                    self.sat.set_deterministic_phase(var, false);
                }
                // We use Le type as placeholder since equality will be asserted
                // as both Le and Ge
                if let Some(mut parsed) =
                    self.parse_arith_comparison(*lhs, *rhs, ArithConstraintType::Le, term, manager)
                {
                    // Mark the placeholder so the DL bound-propagator
                    // can skip equality atoms without probing
                    // `var_to_constraint` per atom.
                    parsed.eq_placeholder = true;
                    self.atoms.var_to_parsed_arith.insert(var, parsed);
                }
                // Lemma-minted atoms only: the assertion spine is
                // covered by `ensure_numeric_equality_splits` at the
                // top of `check`, and queueing spine atoms here as
                // well would only move the identical clauses earlier.
                if self.solving && !self.distinct.suppress_numeric_eq_trichotomy {
                    self.distinct.pending_numeric_eq_splits.push((*lhs, *rhs));
                }
            }

            // Non-Bool `ite` in either operand: `(= a (ite c t e))` is
            // equivalent to `(c -> a=t) & (~c -> a=e)`. EUF otherwise
            // treats the `ite` as an opaque leaf and misses the
            // conditional equality, yielding false-SAT on mux-heavy
            // benchmarks (e.g. firewire). Add the forward implication
            // clauses so that, once the SAT core pins `c`, the
            // corresponding `(= a t)` / `(= a e)` atom is forced and EUF
            // merges them. Nested `ite`s are handled by recursing through
            // `encode_depth` on those atoms.
            self.encode_nonbool_ite_equality(var, *lhs, *rhs, manager, depth);

            Lit::pos(var)
        }
    }

    /// The `distinct` arm of [`Self::encode_depth_uncached`], moved out whole.
    fn encode_depth_distinct(
        &mut self,
        term: TermId,
        args: &[TermId],
        manager: &mut TermManager,
        depth: u32,
    ) -> Lit {
        nixie_core::stack_guard!(self.stack_budget_stand_in(term));
        // `distinct` beyond a small arity is *not* one flat constraint but
        // a family, and the encoding is chosen per shape (Z3's
        // `euf_internalize.cpp`, `add_distinct_axiom` /
        // `add_not_distinct_axiom`):
        //
        // 1. n ≤ 1: trivially true.
        // 2. finite argument sort with |S| < n: pigeonhole – the term is
        //    logically false, so `result` is forced false with one unit
        //    clause instead of letting SAT rediscover the pigeonhole
        //    through C(n,2) disequality atoms (Z3 emits the empty clause
        //    at assertion root; the unit ¬`result` is the Tseitin-honest
        //    equivalent for a term that may also appear nested).
        // 3. n ≤ 32: pairwise disequalities – the Tseitin classic.
        // 4. n > 32 over a sort EUF owns (uninterpreted): the injective
        //    map encoding – O(n) theory atoms instead of O(n²) – see
        //    [`Solver::encode_distinct_injective`].
        // 5. n > 32 over any other sort: pairwise (as before).  Z3 uses
        //    the injective map here too, but that leans on theory
        //    combination propagating *every* semantically-derived
        //    equality between arguments into the e-graph (Z3's th_eq);
        //    nixie's combination is atom-driven, so an equality that
        //    holds only through, say, arithmetic bounds would bypass
        //    congruence and the encoding would be too weak.  Restricting
        //    case 4 to EUF-owned sorts keeps the O(n) win exactly where
        //    the blowup actually occurs (QF_UF-style inputs) without
        //    weakening any non-EUF decision path.
        if args.len() <= 1 {
            // trivially true
            let var = self.get_or_create_var(manager.mk_true());
            return Lit::pos(var);
        }

        let result_var = self.get_or_create_var(term);
        let result = Lit::pos(result_var);

        // An integer `distinct` registers its arguments for Hall's
        // condition, whatever encoding follows: before the search, more
        // arguments than the values of a window they are all bounded to
        // earn the clause that refutes them at the root (see
        // `distinct_hall`).
        if let Some(sort) = Self::common_distinct_sort(args, manager)
            && manager
                .sorts
                .get(sort)
                .is_some_and(|s| matches!(s.kind, nixie_core::SortKind::Int))
        {
            self.distinct
                .numeric_distinct_specs
                .push((term, args.to_vec()));
            self.scopes
                .trail
                .push(crate::solver::trail::TrailOp::NumericDistinctSpecAdded);
        }

        // (2) Pigeonhole short-circuit on a finite sort too small for
        // the arity.  Valid for every occurrence position, asserted or
        // nested, so it needs no polarity information.
        if let Some(arg_sort) = Self::common_distinct_sort(args, manager)
            && let Some(cardinality) = Self::finite_sort_cardinality(arg_sort, manager)
            && args.len() as u128 > u128::from(cardinality)
        {
            self.sat.add_clause([result.negate()]);
            return result;
        }

        // (4) Large arity over an EUF-owned or arithmetic sort:
        // injective map.  Uninterpreted sorts are decided by
        // congruence alone.  Int/Real lean on the combination layer:
        // the care graph merges pairs the tableau *pins* to one value
        // (complete derived reason, congruence conflict), and
        // [`Solver::refine_colocated_splits`] separates pairs the
        // tableau merely *co-locates* – the candidate's final checks
        // propose them, one valid trichotomy clause per pair is
        // emitted, and CDCL commits the arrangement (see the study
        // for the full soundness story and the measurements).
        // Falls back to pairwise if the fresh witnesses could not be
        // minted unambiguously (name collision with a user symbol).
        if Self::distinct_takes_injective(args, manager)
            && self.encode_distinct_injective(term, result_var, args, manager, depth)
        {
            return result;
        }

        // (3)/(5) Pairwise disequalities, for every arity Z3 would also
        // keep pairwise (and, for now, for large non-EUF-owned sorts).
        // distinct(a,b,c) <=> (a!=b) and (a!=c) and (b!=c)
        let mut diseq_lits = Vec::new();
        for i in 0..args.len() {
            for j in (i + 1)..args.len() {
                let eq = manager.mk_eq(args[i], args[j]);
                let eq_lit = self.encode_depth(eq, manager, depth + 1);
                diseq_lits.push(eq_lit.negate());
            }
        }

        // result => all disequalities
        for &diseq in &diseq_lits {
            self.sat.add_clause([result.negate(), diseq]);
        }

        // all disequalities => result
        let mut clause: Vec<Lit> = diseq_lits.iter().map(|l| l.negate()).collect();
        clause.push(result);
        self.sat.add_clause(clause);

        result
    }

    /// The `select` / `store` arm of [`Self::encode_depth_uncached`], moved out whole.
    fn encode_depth_select_store(&mut self, term: TermId, manager: &mut TermManager) -> Lit {
        // Array operations - theory terms
        self.arrays.has_array_ops = true;
        // Stage 1 array-theory bookkeeping (agent/memory/handoffs/2026-09-array-theory-plan.md):
        // record the read/write structure so the incremental theory
        // (stages 2–5) can react to it during search.  Pure
        // bookkeeping; no behaviour change.
        match &manager.get(term).map(|d| d.kind.clone()) {
            Some(TermKind::Select(array, index)) => {
                self.arrays.array_select_terms.push((term, *array, *index));
                self.arrays.array_theory.add_select(*array, term);
                // Pre-create the read-over-write-DIFFERENT target
                // `select(base, index)` for a select that reads a store
                // directly, so the theory-side propagation can fire
                // both RoW cases without `mk_select` mid-search (it
                // only holds `&TermManager`).
                if let Some(ad) = manager.get(*array) {
                    if let TermKind::Store(..) = &ad.kind {
                        // Walk the store chain and index every
                        // read-over-write level, so a single
                        // `final_check` pass cascades the RoW axiom
                        // through `select(store(store(...),i,v), j)` to
                        // the matching value (or `select(base, j)`),
                        // not just the outermost link.  Each
                        // intermediate `select(base_k, j)` is
                        // pre-created here (the theory holds
                        // `&TermManager`).
                        let read_idx = *index;
                        let mut cur_array = *array;
                        let mut cur_select = term;
                        while let Some(ad) = manager.get(cur_array) {
                            let TermKind::Store(base, store_idx, store_val) = &ad.kind else {
                                break;
                            };
                            let (base, store_idx, store_val) = (*base, *store_idx, *store_val);
                            let base_read = manager.mk_select(base, read_idx);
                            self.arrays.array_theory.add_row_target(
                                cur_select, store_idx, read_idx, store_val, base_read,
                            );
                            // Index `base_read` so the propagation
                            // pass visits it and fires its own RoW too.
                            self.arrays.array_theory.add_select(base, base_read);
                            cur_array = base;
                            cur_select = base_read;
                        }
                    }
                }
            }
            Some(TermKind::Store(base, index, value)) => {
                self.arrays
                    .array_store_terms
                    .push((term, *base, *index, *value));
                self.arrays.array_theory.add_store(*base, term);
            }
            _ => {}
        }
        let var = self.get_or_create_var(term);
        Lit::pos(var)
    }
}
