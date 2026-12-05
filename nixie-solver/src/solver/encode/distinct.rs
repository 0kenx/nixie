//! `Solver`: the distinct half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl Solver {
    /// Static care-graph `ensureLiteral` (cvc5-style).  Before the search,
    /// create CDCL decision atoms `(= a b)` for undecided shared-term pairs so
    /// the solver can branch on the equality arrangement *during* the single
    /// search, instead of via post-Sat refinement rounds that each backtrack
    /// to root, reset every theory, rebuild the TheoryManager and re-solve.
    ///
    /// cvc5 adds the same literals incrementally via `ensureLiteral` inside
    /// `combineTheories` (called from the theory's final-check, mid-search, no
    /// restart).  nixie's `TheoryCallback` cannot encode mid-search, so the
    /// faithful analog is a single up-front pass: the literals exist from the
    /// first decision, CDCL explores them with the rest of the formula, and no
    /// re-solve is ever paid.  The previous post-Sat `refine_care_graph_splits`
    /// restarted the whole solve per batch of atoms; on satisfiable instances
    /// that multiplied into 3-4 full re-solves adding 500+ atoms each, turning
    /// fast correct `sat` answers into timeouts for zero soundness gain (the
    /// atoms never actually surfaced the hidden conflict -- CDCL still returned
    /// `sat` even with every pair encoded).
    pub(crate) fn pre_encode_care_graph_atoms(&mut self, manager: &mut TermManager) {
        if self.quant.has_quantifiers {
            return;
        }
        const MAX_CARE_ATOMS: usize = 1024;
        // Shared interface = terms visible to BOTH EUF (as an application
        // argument) and arithmetic.  cvc5 builds its care graph from the
        // shared-terms set; nixie has no purification so the interface is the
        // arith-interned terms that also appear under a function symbol.
        let interface = self.euf.app_argument_terms();
        let shared: Vec<TermId> = self
            .arith
            .interface_terms()
            .iter()
            .copied()
            .filter(|t| interface.contains(t))
            .collect();
        if shared.len() < 2 {
            return;
        }
        // cvc5's care graph is small (~10-50) thanks to tight purification.
        // nixie has none, so a large shared interface yields O(n^2) care atoms
        // that bloat CDCL without helping (the equality arrangements that
        // matter are far fewer than the pairs).  Skip when the interface is
        // too large: the cost (timeouts on satisfiable hash/distinct instances
        // with dozens of shared terms) outweighs the convexity-completeness
        // benefit.  The remaining false-SAT is closed by UF-argument
        // purification, not by this enumeration.
        const MAX_CARE_INTERFACE: usize = 24;
        if shared.len() > MAX_CARE_INTERFACE {
            return;
        }
        let mut added = 0usize;
        'outer: for i in 0..shared.len() {
            let a = shared[i];
            let sa = manager.get(a).map(|t| t.sort);
            let na = match self.euf.term_to_node(a) {
                Some(n) => n,
                None => continue,
            };
            let ra = self.euf.find(na);
            for &b in shared.iter().skip(i + 1) {
                if added >= MAX_CARE_ATOMS {
                    break 'outer;
                }
                if manager.get(b).map(|t| t.sort) != sa {
                    continue;
                }
                let nb = match self.euf.term_to_node(b) {
                    Some(n) => n,
                    None => continue,
                };
                if ra == self.euf.find(nb) {
                    continue;
                } // already EUF-equal
                // Cheap pre-filter: skip pairs already pinned by level-0 bounds.
                if !matches!(
                    self.arith.equality_status(a, b),
                    nixie_theories::arithmetic::ArithEqualityStatus::Unknown
                ) {
                    continue;
                }
                let pair = if a < b { (a, b) } else { (b, a) };
                if !self.distinct.care_split_pairs.insert(pair) {
                    continue;
                }
                // ensureLiteral: create the equality atom so CDCL can decide it.
                let eq_term = manager.mk_eq(a, b);
                let eq_lit = self.encode(eq_term, manager);
                // cvc5 prefers the positive phase (try `a = b` first).
                self.sat.set_preferred_phase(eq_lit.var(), true);
                self.scopes.trail.push(TrailOp::CareSplitAdded {
                    a: pair.0,
                    b: pair.1,
                });
                added += 1;
            }
        }
    }

    /// Theory-aware decision hint: bump value atoms of `(or (= x v0) … (= x vn))`
    /// enumerations so CDCL decides them early (and prefers positive phase).
    pub(crate) fn bump_finite_domain_enumerations(&mut self, manager: &TermManager) {
        use crate::prelude::FxHashSet;
        let mut atoms: Vec<nixie_sat::Var> = Vec::new();
        let mut seen_or: FxHashSet<TermId> = FxHashSet::default();
        for &assertion in &self.asserted.assertions {
            for st in collect_subterms(assertion, manager) {
                let Some(t) = manager.get(st) else { continue };
                if !matches!(t.kind, TermKind::Or(_)) {
                    continue;
                }
                if !seen_or.insert(st) {
                    continue;
                }
                let mut leaves: Vec<TermId> = Vec::new();
                let mut stack: Vec<TermId> = vec![st];
                let mut the_var: Option<TermId> = None;
                let mut ok = true;
                while let Some(n) = stack.pop() {
                    let Some(nt) = manager.get(n) else {
                        ok = false;
                        break;
                    };
                    match &nt.kind {
                        TermKind::Or(args) => {
                            if leaves.len() + stack.len() + args.len() > 256 {
                                ok = false;
                                break;
                            }
                            for &a in args {
                                stack.push(a);
                            }
                        }
                        TermKind::Eq(l, r) => {
                            let v = match (manager.get(*l), manager.get(*r)) {
                                (Some(lt), _) if matches!(lt.kind, TermKind::Var(_)) => *l,
                                (_, Some(rt)) if matches!(rt.kind, TermKind::Var(_)) => *r,
                                _ => {
                                    ok = false;
                                    break;
                                }
                            };
                            match the_var {
                                None => the_var = Some(v),
                                Some(p) if p == v => {}
                                _ => {
                                    ok = false;
                                    break;
                                }
                            }
                            leaves.push(n);
                        }
                        _ => {
                            ok = false;
                            break;
                        }
                    }
                }
                if !ok || !(2..=64).contains(&leaves.len()) {
                    continue;
                }
                for &eq_term in &leaves {
                    if let Some(&v) = self.atoms.term_to_var.get(&eq_term) {
                        atoms.push(v);
                        self.sat.set_preferred_phase(v, true);
                    }
                }
            }
        }
        if !atoms.is_empty() {
            self.sat.bump_decision_hint(&atoms);
        }
    }

    /// Decision hint for equality-`ite` lookup tables: bump the guards
    /// `(= index k)` of every table index and prefer them true, so the
    /// search selects a row of each table before it decides comparisons
    /// between table results – whose values the row selection determines,
    /// and which it otherwise decides in their dozens per conflict
    /// (issue #139: the NEC `int_from_list` and `checkpass_pwd` shapes).
    pub(crate) fn bump_table_index_guards(&mut self, manager: &mut TermManager) {
        if !self.config.knobs.table_guard_hint || self.ite.table_index_keys.is_empty() {
            return;
        }
        let indices: Vec<(TermId, Vec<i64>)> = self
            .ite
            .table_index_keys
            .iter()
            .map(|(&k, v)| (k, v.clone()))
            .collect();
        let mut atoms: Vec<nixie_sat::Var> = Vec::new();
        for (index, keys) in indices {
            for k in keys {
                let k_term = manager.mk_int(k);
                let guard = manager.mk_eq(index, k_term);
                if let Some(&v) = self.atoms.term_to_var.get(&guard) {
                    atoms.push(v);
                    self.sat.set_preferred_phase(v, true);
                }
            }
        }
        if !atoms.is_empty() {
            self.sat.bump_decision_hint(&atoms);
        }
    }

    /// Assert a named term (for unsat core tracking)
    ///
    /// Invalidates the last verdict for the same reason as [`Solver::assert`].
    /// Ensure arith trichotomy clauses for ALL numeric equalities/disequalities,
    /// including those nested inside `let` bindings or array `select` results
    /// that `add_arith_diseq_split`'s walk misses (swap/storecomm: `let`-bound
    /// `(not (= (select…) (select…)))` → `term_to_var=1`, opaque Boolean).
    ///
    /// Scans every assertion's subterms (collect_subterms handles `let`) for
    /// `Not(Eq(a,b))` and `Eq(a,b)` where both sides are Int/Real-sorted, and
    /// calls `add_arith_trichotomy_clause` for each.  This makes the arith
    /// solver SEE the equality, enabling the combination to reason about array
    /// select results.
    /// Emit `(a = b) ∨ (a < b) ∨ (a > b)` for one pair, journaled by the same
    /// per-scope memo the assertion walk uses; `false` = pair already covered.
    pub(crate) fn emit_collision_trichotomy(
        &mut self,
        lhs: TermId,
        rhs: TermId,
        manager: &mut TermManager,
    ) -> bool {
        let is_numeric = manager
            .get(lhs)
            .is_some_and(|t| t.sort == manager.sorts.int_sort || t.sort == manager.sorts.real_sort);
        if !is_numeric {
            return false;
        }
        let pair = if lhs < rhs { (lhs, rhs) } else { (rhs, lhs) };
        if !self.distinct.numeric_eq_split_pairs.insert(pair) {
            return false;
        }
        self.scopes
            .trail
            .push(crate::solver::trail::TrailOp::NumericEqSplitPairAdded { pair });
        self.add_arith_trichotomy_clause(lhs, rhs, manager, false);
        true
    }

    /// Assert `term` by emitting its top-level Boolean structure as clauses
    /// directly, with **no auxiliary Tseitin variables** for that skeleton.
    ///
    /// * `(and A B …)` splits into the assertions of `A`, `B`, …
    /// * `(not A)` flips to asserting `A` negatively.
    /// * `(or A B …)` asserted positively becomes the single clause
    ///   `A ∨ B ∨ …`, with nested `(or …)` args flattened into the same clause;
    ///   asserted negatively it splits into the assertions of `¬A`, `¬B`, …
    /// * `(and …)` asserted negatively becomes the clause `¬A ∨ ¬B ∨ …`.
    /// * `(implies A B)` asserted positively is the clause `¬A ∨ B`.
    /// * `true`/`false` are absorbed (a falsified assertion marks the context
    ///   inconsistent, exactly like the pre-encoding simplification would).
    ///
    /// Anything that is not this plain skeleton – equality atoms, theory
    /// atoms, `xor`, bool `ite`, quantified or deeply-shared subformulas –
    /// falls back to the full memoised Tseitin encoder for that subterm, so
    /// the emitted clauses are logically identical to the previous
    /// `encode(term); add_clause([lit])` shape.
    ///
    /// # Why not Tseitin the top level?
    ///
    /// An auxiliary variable per and/or node is only ever useful when the node
    /// is *shared or referenced by polarity*; the root of an assertion is
    /// referenced exactly once, positively. Minting a variable for it instead
    /// multiplies the case-split space the branching heuristic must search:
    /// on the QG quasigroup benchmarks the Tseitin-encoded skeleton carried
    /// ~5× more Boolean variables than atoms (6071 vars vs Z3's 1149 on
    /// `gensys_icl_sk004`), and the search needed ~45× more conflicts than Z3
    /// – decisions wasted on definition-determined auxiliaries instead of the
    /// equality atoms that actually carry the combinatorics. Z3's
    /// preprocessing flattens top-level Boolean structure the same way
    /// (`smt2parser` / `pp` flatten conjunctive assertions; the smt context
    /// never Tseitin-izes the assertion root).
    ///
    /// Stack-safe: the skeleton walk is an explicit heap stack, and the clause
    /// argument collection flattens nested same-polarity or/and chains with
    /// its own worklist (input DAGs are user-controlled depth).
    /// Eagerly bit-blast every bit-vector term of `term` **at the embedded
    /// solver's base scope**, so every circuit is in place before the CDCL(T)
    /// search opens its first theory scope.
    ///
    /// This is z3's internalize-then-search discipline (`euf_egraph::mk` at
    /// assert time, not lazily during search) and it is what keeps the
    /// encode memo truthful: `encode_bv_term_recursive` skips any term whose
    /// bits are already registered, treating the registry entry as "the
    /// circuit clauses exist" – but those clauses are scope-tracked by the
    /// embedded SAT solver.  A circuit first blasted *during* the search, at
    /// decision level k, is deleted when the search backtracks past k while
    /// the registry entry survives, and the memo then skips rebuilding it on
    /// re-assignment: the equality atom is asserted against output bits whose
    /// defining circuit is gone, and the embedded check reports `Sat` over a
    /// formula that no longer constrains the atom – a **false `sat`**
    /// (demonstrated by `bv_soundness_integration::issue_17` under VSIDS
    /// branching: `bvurem`'s circuit popped, zero clauses left referencing
    /// the dividend's bits, model claimed `urem(0,3) = 0x80`).
    ///
    /// Blasting at the base scope makes the circuits permanent *by
    /// construction* (no clause-level scope redirection needed: nothing has
    /// been pushed yet, so plain `add_clause` registers at the base level),
    /// and the per-atom `bv_check_eq`/`bv_check_neq` during search then only
    /// add the level-scoped equality/disequality pins against already-wired
    /// bits.
    ///
    /// Gated on [`BvSolver::at_base_scope`]: an incremental client that
    /// asserts while user scopes are open keeps the lazy blast (and the
    /// narrow pop-decapitation window it carries) rather than silently
    /// installing a circuit at the wrong level.
    pub(crate) fn blast_bv_circuits_at_base_scope(&mut self, term: TermId, manager: &TermManager) {
        if !self.bv.at_base_scope() {
            return;
        }
        // Cheap pre-filter: the formula registered no bit-vector terms at
        // encode time -> nothing to walk (keeps non-BV logics at zero cost).
        if self.bv_route.bv_terms.is_empty() {
            return;
        }
        let mut encoded = FxHashSet::default();
        blast_bv_term(&mut self.bv, term, manager, &mut encoded);
    }

    /// Whether the injective map owns this `distinct`: the arity exceeds the
    /// pairwise threshold of the argument sort's family (numeric sorts use
    /// the measured lower threshold; everything else Z3's 32).
    pub(crate) fn distinct_takes_injective(args: &[TermId], manager: &TermManager) -> bool {
        let Some(sort) = Self::common_distinct_sort(args, manager) else {
            return false;
        };
        let Some(kind) = manager.sorts.get(sort).map(|s| &s.kind) else {
            return false;
        };
        if !matches!(
            kind,
            SortKind::Uninterpreted(_) | SortKind::Int | SortKind::Real
        ) {
            return false;
        }
        let numeric = matches!(kind, SortKind::Int | SortKind::Real);
        let threshold = if numeric {
            Self::DISTINCT_NUMERIC_PAIRWISE_MAX_ARGS
        } else {
            Self::DISTINCT_PAIRWISE_MAX_ARGS
        };
        args.len() > threshold
    }

    /// The common sort of a `distinct` argument list, or `None` when the
    /// arguments are not all of one sort (ill-typed input; the caller falls
    /// back to the sort-agnostic pairwise encoding, which is what the encoder
    /// did for every arity before this helper existed).
    pub(crate) fn common_distinct_sort(args: &[TermId], manager: &TermManager) -> Option<SortId> {
        let first = manager.get(args[0]).map(|t| t.sort)?;
        args.iter()
            .all(|&a| manager.get(a).is_some_and(|t| t.sort == first))
            .then_some(first)
    }

    /// Cardinality of a *known-finite* sort, as `Some(count)`; `None` means
    /// "not known finite" (uninterpreted, Int/Real, String, Array, FP, and
    /// datatypes with selectors – recursive or carrying fields, whose exact
    /// cardinality is not computed here).
    ///
    /// Only sorts whose entire element set is enumerated by construction count:
    /// `Bool` (2), the five IEEE rounding modes, `BitVec(w)` for `w < 64`
    /// (2^w), and selector-free datatypes (SMT-LIB enumerations, one element
    /// per constructor; a parametric datatype all of whose constructors are
    /// nullary still has exactly that many elements, so parameters are
    /// irrelevant here).  A `None` is always the conservative answer: it merely
    /// forgoes the pigeonhole short-circuit.
    pub(crate) fn finite_sort_cardinality(sort: SortId, manager: &TermManager) -> Option<u64> {
        // Visited-set entry point for the recursive case: mutual/self
        // recursion makes the cardinality infinite, and the visited set is
        // what detects it (a cycle re-entering a sort mid-computation
        // cannot contribute a finite factor).
        let mut visited: FxHashSet<SortId> = FxHashSet::default();
        Self::finite_sort_cardinality_vis(sort, manager, &mut visited)
    }

    /// The recursive body of [`Self::finite_sort_cardinality`].
    ///
    /// Beyond the base sorts and plain enumerations, a *composite* finite
    /// datatype counts too: a datatype whose every constructor's selectors are
    /// themselves of finite-cardinality sorts has cardinality
    /// `Σ_ctor Π_selector |selector sort|` (Z3 computes exactly this in
    /// `get_num_elements`).  Recursive or mutually-recursive references hit the
    /// visited set and answer `None` – the conservative infinite – and so does
    /// any over-64-bit product, which can never be smaller than a real
    /// argument list anyway.  A `None` only forgoes the pigeonhole
    /// short-circuit; it is never a wrong answer.
    pub(crate) fn finite_sort_cardinality_vis(
        sort: SortId,
        manager: &TermManager,
        visited: &mut FxHashSet<SortId>,
    ) -> Option<u64> {
        let s = manager.sorts.get(sort)?;
        match &s.kind {
            SortKind::Bool => Some(2),
            SortKind::RoundingMode => Some(5),
            SortKind::BitVec(w) => {
                // 2^w for w < 64; wider sorts always have more elements than
                // any argument list memory can hold.
                (*w < 64).then(|| 1u64 << w)
            }
            SortKind::Datatype(_) => {
                let name = manager.sorts.datatype_name(sort)?;
                let def = manager.sorts.get_datatype(name)?;
                if !visited.insert(sort) {
                    // Recursive (or mutually recursive) reference: the
                    // carrier is infinite.
                    return None;
                }
                let mut total: u64 = 0;
                for c in &def.constructors {
                    let mut product: u64 = 1;
                    for &(_, selector_sort) in &c.selectors {
                        product = product.checked_mul(Self::finite_sort_cardinality_vis(
                            selector_sort,
                            manager,
                            visited,
                        )?)?;
                    }
                    total = total.checked_add(product)?;
                }
                visited.remove(&sort);
                Some(total)
            }
            _ => None,
        }
    }

    /// The injective-map encoding of a large `distinct` (Z3's
    /// `add_distinct_axiom` / `add_not_distinct_axiom` large-arity branches,
    /// unified into one Tseitin-equivalent literal).
    ///
    /// For `result ⟺ distinct(t_1..t_n)` over an EUF-owned sort S, mint
    ///
    /// - a fresh uninterpreted sort U (Z3: `"distinct-elems"`),
    /// - fresh unary functions `f : S → U` and `g : U → S`
    ///   (Z3: `dist-f` / `dist-g`),
    /// - a fresh constant `a : U`, and
    /// - constants `m_1..m_n : U` declared pairwise-distinct in the e-graph
    ///   via [`EufSolver::declare_value_const`] (Z3: `mk_model_value` +
    ///   `mark_interpreted`),
    ///
    /// and emit, with `F_i := f(t_i) = m_i` and `L_i := f(t_i) = a`:
    ///
    /// - **A** (units): `g(f(t_i)) = t_i` for every i.
    /// - **B**: `result → F_i` for every i.
    /// - **C**: `F_1 ∧ … ∧ F_n → result`.
    /// - **D**: `¬result → at_least_two(L_1..L_n)` (a sequential counter, see
    ///   [`Solver::encode_at_least_two`]).
    ///
    /// Why this is an exact Tseitin equivalent of `distinct(t_1..t_n)` over
    /// the shared vocabulary:
    ///
    /// *result true ⇒ distinct*. B forces every `f(t_i) = m_i`. If some
    /// `t_i = t_j` (i≠j), congruence gives `f(t_i) = f(t_j)`, so `m_i = m_j` –
    /// excluded by the e-graph distinctness marks, so no model of the extended
    /// vocabulary has both.
    ///
    /// *result false ⇒ ¬distinct*. D forces two of the `L_i` true, say
    /// `f(t_i) = a = f(t_j)`; A then gives `t_i = g(a) = t_j`.
    ///
    /// *Completeness of both directions.* A model with `distinct` true
    /// extends: interpret `f(t_i) = m_i` (the marks keep the `m_i` apart) and
    /// `g` as f's inverse on their image, `a` anywhere else. A model with some
    /// `t_i = t_j` and `result` false extends: map that whole class through
    /// `f` onto `a`, everything else onto distinct unused `m_k`, `g`
    /// accordingly. Hence the added clauses change no verdict and the SAT value
    /// of `result` is exactly the truth value of the `distinct` term – which is
    /// what model extraction and nested occurrences require (Z3 only needs the
    /// two one-sided assertion-root forms; the Tseitin form subsumes both).
    ///
    /// Cost: `3n` theory atoms (`A`, `B`, `L` families), O(n) clauses and aux
    /// variables – instead of C(n,2) equality atoms, each of which EUF must
    /// watch, explain and re-derive.
    ///
    /// The units in A constrain only the fresh `f`/`g` – never a caller's
    /// symbol – so they are satisfiability-neutral by the extension argument
    /// above.
    pub(crate) fn encode_distinct_injective(
        &mut self,
        term: TermId,
        result_var: Var,
        args: &[TermId],
        manager: &mut TermManager,
        depth: u32,
    ) -> bool {
        let n = args.len();
        let result = Lit::pos(result_var);
        let Some(s_sort) = Self::common_distinct_sort(args, manager) else {
            // Defensive: the caller checks this; the pairwise arm is the
            // correct encoding for mixed-sort garbage either way.
            return false;
        };

        let id = self.distinct.next_distinct_id;
        self.distinct.next_distinct_id = id
            .checked_add(1)
            .expect("distinct-encoding id space exhausted (2^64 encodings)");

        // Fresh sort U and the two fresh function names.  Names carry the
        // per-encoding counter so two different `Distinct` terms (or two
        // encoding passes over the same one after a pop) never share symbols.
        let u_spur = manager.intern_str(&nixie_core::reserved::reserved_name(
            "dist-sort",
            &id.to_string(),
        ));
        let u_sort = manager.sorts.intern(SortKind::Uninterpreted(u_spur));
        let f_name = nixie_core::reserved::reserved_name("dist-f", &id.to_string());
        let g_name = nixie_core::reserved::reserved_name("dist-g", &id.to_string());

        // The pairwise-distinct witnesses m_i.  `mk_var` hash-conses by name,
        // so a user symbol colliding with one of these names comes back
        // pre-interned and (having been used in an assertion) carrying a SAT
        // variable – detected here, and the whole encoding bails to pairwise
        // rather than impose our distinctness marks on the user's constant.
        // Nothing has been emitted yet at this point, so the fallback is exact.
        let mut m_terms: Vec<TermId> = Vec::with_capacity(n);
        for i in 0..n {
            let m = manager.mk_var(
                &nixie_core::reserved::reserved_name("dist-v", &format!("{id}!{i}")),
                u_sort,
            );
            if self.atoms.term_to_var.contains_key(&m) {
                debug_assert!(
                    false,
                    "fresh distinct-witness name collided with a user symbol"
                );
                // `add_arith_diseq_split` skipped this distinct on the
                // assumption the injective map owns it; the pairwise
                // fallback must carry the trichotomies itself or the
                // numeric disequality atoms lose their case splits.
                self.emit_distinct_pairwise_trichotomies(args, manager);
                return false;
            }
            self.euf
                .declare_value_const(m, u32::try_from(i).expect("n fits u32"));
            m_terms.push(m);
        }
        let a_term = manager.mk_var(
            &nixie_core::reserved::reserved_name("dist-a", &id.to_string()),
            u_sort,
        );

        // A, B and the L family.  All three go through `encode_depth` so the
        // equality atoms get SAT variables, `Constraint::Eq` registration and
        // EUF tracking exactly like user-written equalities.
        let mut f_lits: Vec<Lit> = Vec::with_capacity(n);
        let mut l_lits: Vec<Lit> = Vec::with_capacity(n);
        for (i, &t) in args.iter().enumerate() {
            let f_app = manager.mk_apply(&f_name, [t], u_sort);

            // A: g(f(t_i)) = t_i, as a unit.
            //
            // The numeric-eq trichotomy (`add_arith_eq_trichotomy`) is
            // suppressed for this atom: its equality is a level-0 unit, so
            // the trichotomy clause is forever satisfied and its two `lt`/
            // `gt` atoms are pure decision fodder – measured as the thrash
            // driver on satisfiable instances (each free comparator-ish
            // atom conflicts only at final_check, one arrangement per full
            // ~n·30-decision re-descent; 4.3M decisions at n = 40).
            let g_app = manager.mk_apply(&g_name, [f_app], s_sort);
            let eq_a = manager.mk_eq(g_app, t);
            let saved_suppress = self.distinct.suppress_numeric_eq_trichotomy;
            self.distinct.suppress_numeric_eq_trichotomy = true;
            let lit_a = self.encode_depth(eq_a, manager, depth + 1);
            self.distinct.suppress_numeric_eq_trichotomy = saved_suppress;
            self.sat.add_clause([lit_a]);

            // B: result → f(t_i) = m_i.  Phase guidance: the natural model
            // for the NEGATED side keeps every F false (nothing forces them
            // true, and a true F merges an `m` into the chase – with default
            // true-first phases every descent collided value-marked
            // witnesses and re-descended, the measured ¬distinct wander).
            let eq_f = manager.mk_eq(f_app, m_terms[i]);
            let lit_f = self.encode_depth(eq_f, manager, depth + 1);
            self.sat.set_preferred_phase(lit_f.var(), false);
            f_lits.push(lit_f);
            self.sat.add_clause([result.negate(), lit_f]);

            // L_i := f(t_i) = a, an input of the at-least-two counter.
            let eq_l = manager.mk_eq(f_app, a_term);
            l_lits.push(self.encode_depth(eq_l, manager, depth + 1));
        }

        // C: F_1 ∧ … ∧ F_n → result.
        let mut clause: Vec<Lit> = f_lits.iter().map(|l| l.negate()).collect();
        clause.push(result);
        self.sat.add_clause(clause);

        // D: ¬result → at_least_two(L_1..L_n).
        let at_least_two = self.encode_at_least_two(&l_lits, manager, id);
        self.sat.add_clause([result, at_least_two]);

        // Witness guidance for the negated side: a satisfying witness for
        // ¬distinct needs exactly two `L`s true, and nothing else in the
        // encoding points the search at any particular pair – the `L`s are
        // fresh equality atoms over the fresh sort, propagation-free until
        // decided, so CDCL wandered (measured: a bare ¬distinct over 33
        // free Int variables took 10 s; n = 100 timed out).  Pointing the
        // first two at their true branch makes the first descent witness
        // the collision directly (the g-units then merge the two arguments,
        // exactly the semantics of ¬distinct).  Harmless on the positive
        // side: with `result` true the E-clause refutes any two-true `L`
        // pair in a few propagations.  Phases are hints – every branch
        // stays reachable, no answer changes.
        if let Some(&l1) = l_lits.first()
            && let Some(&l2) = l_lits.get(1)
        {
            self.sat.set_preferred_phase(l1.var(), true);
            self.sat.set_preferred_phase(l2.var(), true);
        }

        // E: result → ¬at_least_two(L_1..L_n).
        //
        // Valid: with `result` true, every `F_i` holds, so two true `L`s
        // would give `m_i = f(t_i) = a = f(t_j) = m_j` across distinct
        // distinguished values – impossible.  Semantically E is already
        // implied (the e-graph value marks refute the merge), but *as a
        // clause* it moves that refutation from a final-check theory
        // conflict – one arrangement per full-assignment re-descent, the
        // measured thrash driver (4.3M decisions at n = 40) – into ordinary
        // unit propagation through the counter, where the descent never
        // even reaches a bad full assignment.
        self.sat
            .add_clause([result.negate(), at_least_two.negate()]);

        // Register the encoding for the two Int/Real safety mechanisms that
        // live outside the encoder: the care-graph co-location proposals
        // (theory layer) and the post-model honesty gate (verdict layer).
        // Uninterpreted sorts need neither – the e-graph alone owns equality
        // there – but recording the spec unconditionally keeps the gate
        // cheap and uniform.
        self.distinct.has_injective_distinct = true;
        // The spec carries the `Distinct` term itself so the honesty gate
        // applies only when a model makes it true.
        self.distinct
            .injective_distinct_specs
            .push((term, args.to_vec()));
        self.scopes.trail.push(TrailOp::DistinctSpecAdded);
        true
    }

    /// The per-pair trichotomy splits `add_arith_diseq_split` would have
    /// emitted for a pairwise-encoded numeric `distinct` – used by the
    /// injective encoder's bail-to-pairwise path so that the
    /// (astronomically unlikely) fresh-name-collision fallback is exactly as
    /// strong as the pre-pass path it replaces.
    pub(crate) fn emit_distinct_pairwise_trichotomies(
        &mut self,
        args: &[TermId],
        manager: &mut TermManager,
    ) {
        for i in 0..args.len() {
            for j in (i + 1)..args.len() {
                self.add_arith_trichotomy_clause(args[i], args[j], manager, false);
            }
        }
    }

    /// Full Tseitin encoding of *at least two of `lits` are true*, returning
    /// the equivalent literal (a *sound in both directions* sequential
    /// counter: the returned literal true really forces two inputs true, not
    /// just the forward propagation direction – `encode_distinct_injective`'s
    /// D direction needs exactly that reverse soundness to keep `¬distinct`
    /// from being satisfiable vacuously).
    ///
    /// `ge1_k` ↔ "≥1 of lits[0..=k]", `ge2_k` ↔ "≥2 of lits[0..=k]";
    /// `ge1_0` reuses `lits[0]`'s own variable, `ge2_0` is false (not minted).
    /// O(n) auxiliary variables and clauses.  Duplicate input literals are
    /// counted per occurrence, which is the semantics the caller wants: two
    /// equal `f(t_i)`/`f(t_j)` atoms are two indices, one witness.
    pub(crate) fn encode_at_least_two(
        &mut self,
        lits: &[Lit],
        manager: &mut TermManager,
        id: u64,
    ) -> Lit {
        let Some((&first, rest)) = lits.split_first() else {
            // At-least-two of nothing is false; the caller always passes n ≥ 2
            // (DISTINCT_PAIRWISE_MAX_ARGS gate), so this is defensive.  A false
            // literal keeps clause D vacuous under ¬result rather than
            // unsatisfiable – the honest encoding of an impossible input.
            let var = self.get_or_create_var(manager.mk_false());
            return Lit::neg(var);
        };

        let bool_sort = manager.sorts.bool_sort;
        let mut ge1 = first.var();
        // ge2 of the first k inputs; None while k < 2 ("fewer than two so far"
        // is false, and needs no variable until a second input exists).
        let mut ge2: Option<Var> = None;

        for (k, &lit) in rest.iter().enumerate() {
            let next_ge1 = self.get_or_create_var(manager.mk_var(
                &nixie_core::reserved::reserved_name("dist-ge1", &format!("{id}!{}", k + 1)),
                bool_sort,
            ));
            // ge1_{k+1} ↔ ge1_k ∨ lit
            self.sat
                .add_clause([Lit::neg(next_ge1), Lit::pos(ge1), lit]);
            self.sat.add_clause([Lit::pos(next_ge1), Lit::neg(ge1)]);
            self.sat.add_clause([Lit::pos(next_ge1), lit.negate()]);

            let next_ge2 = self.get_or_create_var(manager.mk_var(
                &nixie_core::reserved::reserved_name("dist-ge2", &format!("{id}!{}", k + 1)),
                bool_sort,
            ));
            match ge2 {
                None => {
                    // k+1 == 1: ge2_1 ↔ ge1_0 ∧ lit (both of the two inputs
                    // seen so far).
                    self.sat.add_clause([Lit::neg(next_ge2), Lit::pos(ge1)]);
                    self.sat.add_clause([Lit::neg(next_ge2), lit]);
                    self.sat
                        .add_clause([Lit::pos(next_ge2), Lit::neg(ge1), lit.negate()]);
                }
                Some(prev_ge2) => {
                    // ge2_{k+1} ↔ ge2_k ∨ (ge1_k ∧ lit)
                    self.sat
                        .add_clause([Lit::neg(next_ge2), Lit::pos(prev_ge2), Lit::pos(ge1)]);
                    self.sat
                        .add_clause([Lit::neg(next_ge2), Lit::pos(prev_ge2), lit]);
                    self.sat
                        .add_clause([Lit::pos(next_ge2), Lit::neg(prev_ge2)]);
                    self.sat
                        .add_clause([Lit::pos(next_ge2), Lit::neg(ge1), lit.negate()]);
                }
            }
            ge1 = next_ge1;
            ge2 = Some(next_ge2);
        }

        ge2.map_or(Lit::neg(first.var()), Lit::pos)
    }
}
