//! Model and unsat core building

use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::sort::{SortId, SortKind};
use num_traits::ToPrimitive;
use smallvec::SmallVec;

use super::Solver;
use super::dt_axioms::{DeclInfo, resolve_decl};
use super::types::Constraint;
use super::types::{Model, UnsatCore};

/// The datatype equalities the search decided: the pairs it made *false*
/// (ordered by term id), and the adjacency of the ones it made *true*.
type DecidedEqualities = (Vec<(TermId, TermId)>, FxHashMap<TermId, Vec<TermId>>);

mod opaque_leaves;
mod separation;

impl Solver {
    /// Restore ground definitions eliminated before a specialized arithmetic
    /// engine built its scalar witness. Only asserted conjunction equalities
    /// supply definitions, and only concretely evaluable right-hand sides are
    /// installed. Conditional equalities and cyclic aliases remain untouched.
    pub(super) fn recover_ground_model_definitions(&mut self, manager: &mut TermManager) {
        let Some(mut model) = self.outcome.model.take() else {
            return;
        };
        let mut definitions = Vec::new();
        let mut stack = self.asserted.certificate_assertions.clone();
        let mut seen = FxHashSet::default();
        while let Some(term) = stack.pop() {
            if !seen.insert(term) {
                continue;
            }
            match manager.get(term).map(|t| &t.kind) {
                Some(TermKind::And(args)) => stack.extend(args.iter().copied()),
                Some(TermKind::Eq(a, b)) => {
                    for (variable, value) in [(*a, *b), (*b, *a)] {
                        if manager
                            .get(variable)
                            .is_some_and(|t| matches!(t.kind, TermKind::Var(_)))
                        {
                            definitions.push((variable, value));
                        }
                    }
                }
                _ => {}
            }
        }
        for _ in 0..definitions.len() {
            let mut changed = false;
            for &(variable, rhs) in &definitions {
                if model.get(variable).is_some() {
                    continue;
                }
                let value = self.model_value_in(rhs, &model, manager).or_else(|| {
                    let free = manager.free_vars_including_patterns(rhs);
                    if free.contains(&variable) {
                        return None;
                    }
                    let replacements: Option<FxHashMap<_, _>> = free
                        .into_iter()
                        .map(|var| model.get(var).map(|value| (var, value)))
                        .collect();
                    let rhs = manager.substitute(rhs, &replacements?);
                    super::array_completion_certify::is_array_value(rhs, manager).then_some(rhs)
                });
                if let Some(value) = value
                    && manager
                        .get(variable)
                        .zip(manager.get(value))
                        .is_some_and(|(a, b)| a.sort == b.sort)
                {
                    model.set(variable, value);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        self.outcome.model = Some(model);
    }

    /// Distinct default for an unconstrained integer-sorted UF argument:
    /// the first non-negative value not already used by a pinned entry,
    /// reusing an EUF-merged partner's value when one is already pinned
    /// (merged arguments MUST share).
    fn next_unconstrained_uf_arg_value(
        &self,
        term: TermId,
        model: &Model,
        manager: &TermManager,
    ) -> i64 {
        let mut used: Vec<i64> = Vec::new();
        let my_node = self.euf.term_to_node(term);
        for (&t, &v) in model.assignments().iter() {
            let Some(TermKind::IntConst(n)) = manager.get(v).map(|n| &n.kind) else {
                continue;
            };
            let Some(i) = n.to_i64() else { continue };
            if t != term {
                used.push(i);
                // EUF-merged partners keep ONE value: reuse it.
                if let (Some(na), Some(nb)) = (self.euf.term_to_node(t), my_node)
                    && self.euf.find_immutable(na) == self.euf.find_immutable(nb)
                {
                    return i;
                }
            }
        }
        let mut candidate = 0i64;
        while used.contains(&candidate) {
            candidate += 1;
        }
        candidate
    }

    pub(super) fn build_model(&mut self, manager: &mut TermManager) {
        // `nixie_solver::model=debug`: the wall-clock time of the model build
        // and of its set pass – which of the two a slow `sat` spends its
        // time in.
        let times = tracing::enabled!(target: "nixie_solver::model", tracing::Level::DEBUG);
        let started = nixie_time::Instant::now();
        let mut model = Model::new();
        let sat_model = self.sat.model();

        // Get boolean values from SAT model
        for (&term, &var) in &self.atoms.term_to_var {
            let val = sat_model.get(var.index()).copied();
            if let Some(v) = val {
                let bool_val = if v.is_true() {
                    manager.mk_true()
                } else if v.is_false() {
                    manager.mk_false()
                } else {
                    continue;
                };
                model.set(term, bool_val);
            }
        }

        // Extract values from equality constraints (e.g., x = 5)
        // This handles cases where a variable is equated to a constant
        //
        // `array_alias_eqs` collects the committed-true array-sorted
        // equalities whose NEITHER side is a store – `f = g` – for the
        // second pass below the loop; see the deferral note in the alias
        // arm.
        let mut array_alias_eqs: Vec<(TermId, TermId)> = Vec::new();
        for (&var, constraint) in &self.atoms.var_to_constraint {
            // Check if the equality is assigned true in the SAT model
            let is_true = sat_model
                .get(var.index())
                .copied()
                .is_some_and(|v| v.is_true());

            if !is_true {
                continue;
            }

            if let Constraint::Eq(lhs, rhs) = constraint {
                // An **array-sorted** equality: `x = (store … )`. Neither side
                // is a constant in the arithmetic sense, so the code below
                // skips it – and then nothing in the model answers for `x`,
                // and every `select` through it is unreducible. That is what
                // `agent/memory/studies/2026-09-14-no-model-for-array-variables.md`
                // recorded: an array-sorted variable had no value at all.
                //
                // The equality is assigned *true* in this model, so the two
                // sides denote the same array and recording one as the other's
                // value states exactly what the query already forced. It is
                // not a literal, but `Model::eval` returns terms, and its
                // `select`/`store` reduction is what turns it back into an
                // element.
                // A **string** equality, `x = "issued"`. The selection below
                // recognises arithmetic, bit-vector and uninterpreted-function
                // terms only, so a string-sorted name fell through and took a
                // default of `""` later – a model value contradicting the very
                // assertion that pinned it, which is what
                // `agent/memory/studies/2026-09-14-model-completion-overrides-\
                // datatype-fields.md` recorded.
                {
                    let lit = |t: TermId| {
                        manager
                            .get(t)
                            .is_some_and(|d| matches!(d.kind, TermKind::StringLit(_)))
                    };
                    let pair = match (lit(*lhs), lit(*rhs)) {
                        (false, true) => Some((*lhs, *rhs)),
                        (true, false) => Some((*rhs, *lhs)),
                        _ => None,
                    };
                    if let Some((name, value)) = pair
                        && model.get(name).is_none()
                    {
                        model.set(name, value);
                        continue;
                    }
                }
                if is_array_sorted(manager, *lhs) && is_array_sorted(manager, *rhs) {
                    let written = |t: TermId| {
                        manager
                            .get(t)
                            .is_some_and(|d| matches!(d.kind, TermKind::Store(..)))
                    };
                    let pair = if written(*rhs) {
                        Some((*lhs, *rhs))
                    } else if written(*lhs) {
                        Some((*rhs, *lhs))
                    } else {
                        None
                    };
                    if let Some((name, value)) = pair {
                        if model.get(name).is_none()
                            // `x = (store x i v)` would make evaluating `x`
                            // descend into itself forever. A name that occurs in
                            // its own value is left unassigned, which is the
                            // answer it had before.
                            && !occurs_in(manager, name, value)
                        {
                            model.set(name, value);
                        }
                    } else {
                        // Neither side is a store – a pure ALIAS, `f = g`.
                        // Deferred to a second pass below the loop: the order
                        // this map iterates is arbitrary, and an alias firing
                        // before the name's store equality would record
                        // `g -> f` and (first-wins) block `g -> store(…)` –
                        // strictly less information for every reader.
                        array_alias_eqs.push((*lhs, *rhs));
                    }
                    continue;
                }
                // Check if one side is a tracked variable and the other is a constant.
                // Also handle Apply terms (uninterpreted function applications) that are
                // not in arith_terms due to the restriction on Apply terms with arith args.
                let lhs_is_apply = manager
                    .get(*lhs)
                    .is_some_and(|t| matches!(t.kind, TermKind::Apply { .. }));
                let rhs_is_apply = manager
                    .get(*rhs)
                    .is_some_and(|t| matches!(t.kind, TermKind::Apply { .. }));
                let (var_term, const_term) = if self.arith_enc.arith_terms.contains(lhs)
                    || self.bv_route.bv_terms.contains(lhs)
                    || lhs_is_apply
                {
                    (*lhs, *rhs)
                } else if self.arith_enc.arith_terms.contains(rhs)
                    || self.bv_route.bv_terms.contains(rhs)
                    || rhs_is_apply
                {
                    (*rhs, *lhs)
                } else {
                    continue;
                };

                // Check if const_term is actually a constant
                let Some(const_term_data) = manager.get(const_term) else {
                    continue;
                };

                match &const_term_data.kind {
                    TermKind::IntConst(n) => {
                        if let Some(val) = n.to_i64() {
                            // Sort-honest spelling: a REAL-sorted variable
                            // pinned by an integer literal (`(= yr 5)` –
                            // the parser builds `IntConst(5)` for the
                            // numeral) gets `RealConst(5)`, not the
                            // integer spelling.  The arith-value path
                            // below already had this rule (its comment:
                            // a Real term's integer-ratio value must be
                            // `RealConst`); the equality-extraction path
                            // predated it and echoed `((yr 5))` – valid
                            // in a Real position, but not the sort's
                            // canonical spelling and inconsistent with
                            // every other Real entry.
                            let is_real_sort = manager
                                .get(var_term)
                                .is_some_and(|t| t.sort == manager.sorts.real_sort);
                            let value_term = if is_real_sort {
                                manager.mk_real(num_rational::Rational64::from_integer(val))
                            } else {
                                manager.mk_int(val)
                            };
                            model.set(var_term, value_term);
                        }
                    }
                    TermKind::RealConst(r) => {
                        let value_term = manager.mk_real(*r);
                        model.set(var_term, value_term);
                    }
                    TermKind::BitVecConst { value, width } => {
                        // The whole literal, not just the part that fits a
                        // `u64`: a 128-bit constant used to be dropped here and
                        // the variable then took a default of `0`.
                        let (value, width) = (value.clone(), *width);
                        let value_term = manager.mk_bitvec(value, width);
                        model.set(var_term, value_term);
                    }
                    _ => {}
                }
            }
        }

        // **Second pass: array aliases** (`f = g`, neither side a store).
        // The equality is committed true in this model, so the two names
        // denote the same array and recording one as the other's value
        // states exactly what the query forced – the same justification the
        // store arm runs under, and the one
        // `agent/memory/studies/2026-09-14-no-model-for-array-variables.md` gives for
        // chains. Without this pass an UNCHANGED-style variable – `x@2 =
        // x@1`, no store anywhere – has no value at all, every read of it is
        // unreducible, and a reader completing it (the TLA+ trace decoder)
        // has to invent a point value the taken branch may disagree with.
        //
        // After the store pass, so a name's own chain always wins; and each
        // alias resolves through the entries that exist at record time, so
        // `f = g` lands as `f -> g`'s chain when `g` has one.
        for &(l, r) in &array_alias_eqs {
            let is_name = |t: TermId| {
                manager
                    .get(t)
                    .is_some_and(|d| matches!(d.kind, TermKind::Var(_)))
            };
            for (name, other) in [(l, r), (r, l)] {
                if !is_name(name) || model.get(name).is_some() {
                    continue;
                }
                // Prefer the other side's recorded value: it is the same
                // array, and a chain beats a name for every reader. A value
                // that mentions `name` itself (the self-referential shape
                // `x = y` with `y = store(x, 1, 7)`) falls back to the RAW
                // name: the walk (`select_in`) follows it to the chain one
                // hop later, and no entry ever contains its own key.
                let value = match model.get(other) {
                    Some(v) if !occurs_in(manager, name, v) => v,
                    _ if !occurs_in(manager, name, other) => other,
                    _ => continue,
                };
                model.set(name, value);
            }
        }

        // Get arithmetic values from theory solver
        // Iterate over tracked arithmetic terms
        for &term in &self.arith_enc.arith_terms {
            // Don't overwrite if already set (e.g., from equality extraction above)
            if model.get(term).is_some() {
                continue;
            }

            let arith_value = self.arith.value(term).or_else(|| {
                // The DL potentials may only serve a term the simplex does
                // NOT own: both `value` and the exact channel below
                // already declined any term the tableau has a value for,
                // and a DL potential for a term outside the DL graph is a
                // fabrication – observed as a published `0` for a wide
                // basic resting at `-9.2e18`, which the evaluator refuted
                // (`Genuine`) and the blocking loop degraded to
                // `unknown`.
                if self.arith.value_exact(term).is_some() {
                    None
                } else {
                    // Pure-DL routing: the simplex never saw these atoms,
                    // so the dense closure is the value provider (its
                    // negated-row-minimum assignment satisfies every
                    // asserted edge – see `DenseDlCore::value`).  On the
                    // sparse engine's pure route the multi-source
                    // distances play the same role (a feasible potential
                    // for every asserted difference constraint, refreshed
                    // by the final-check backstop's full `check()`).
                    self.diff
                        .dense_value(term)
                        .map(num_rational::Rational64::from_integer)
                        .or_else(|| self.diff.sparse_value_of(term))
                }
            });
            if let Some(value) = arith_value {
                // Determine whether the term has Int or Real sort, and create the
                // matching constant kind.  Using the term sort (rather than the
                // denominator of the rational value) is essential: a Real-sorted
                // term whose arith model value happens to be an integer ratio (e.g.
                // 2/1) must be represented as RealConst(2), not IntConst(2).  If
                // stored as IntConst, mixed-type comparisons like (f(c) <= 1.0)
                // become symbolic because eval_le requires both sides to be the
                // same constant kind, preventing counterexample detection.
                let is_int_sort = manager
                    .get(term)
                    .map(|t| t.sort == manager.sorts.int_sort)
                    .unwrap_or(true);
                let value_term = if is_int_sort {
                    // Integer-sorted term: convert to BigInt
                    manager.mk_int(*value.numer())
                } else {
                    // Real-sorted term: always use RealConst regardless of denominator
                    manager.mk_real(value)
                };
                model.set(term, value_term);
            } else if let Some(exact) = self.arith.value_exact(term) {
                // Wide-value publication: the term's exact value is known
                // but does not fit `Rational64` (a wide basic's own
                // re-derived value – e.g. `xr = -3·(2^63+7)/13` over
                // QF_LRA, whose numerator alone exceeds `i64`).  Publish
                // it as a TERM the evaluator handles exactly: REAL
                // division `(/ numer denom)` for Real sorts (an `rdiv`
                // node evaluates exactly in the certifier – the INTEGER
                // `div` constructor would evaluate to the FLOOR, a
                // published witness violating its own assertion), and the
                // plain numeral for Int sorts (an exact integral value –
                // `value_exact` declines fractional ones).
                let is_int_sort = manager
                    .get(term)
                    .map(|t| t.sort == manager.sorts.int_sort)
                    .unwrap_or(true);
                let value_term = if is_int_sort {
                    manager.mk_int(exact.numer().clone())
                } else {
                    let numer = manager.mk_int(exact.numer().clone());
                    let denom = manager.mk_int(exact.denom().clone());
                    manager.mk_rdiv(numer, denom)
                };
                model.set(term, value_term);
            } else {
                // If no value from ArithSolver (e.g., unconstrained variable), use default
                // Get the sort to determine if it's Int or Real
                let is_int = manager
                    .get(term)
                    .map(|t| t.sort == manager.sorts.int_sort)
                    .unwrap_or(true);

                // Unconstrained UF ARGUMENTS default pairwise-distinct
                // (unless EUF-merged): two free arguments both defaulting
                // to 0 collide the applications' arguments in every
                // printed model while the core never decided them – the
                // UCLID-pred wrong-model class (`fdi0 = emi0 = 0` pinned,
                // the structurally identical ite chains over
                // `ifield(fdi0)` / `ifield(emi0)` then demanding opposite
                // branches of one function value).  Distinct defaults keep
                // the printed model congruence-honest without deciding
                // anything the search left open.
                let is_uf_arg = self.euf.app_argument_terms().contains(&term);
                let value_term = if is_int {
                    let v = if is_uf_arg {
                        self.next_unconstrained_uf_arg_value(term, &model, manager)
                    } else {
                        0i64
                    };
                    manager.mk_int(v)
                } else {
                    manager.mk_real(num_rational::Rational64::from_integer(0))
                };
                model.set_default(term, value_term);
            }
        }

        // EUF-class reconciliation for arith-pinned entries: two terms the
        // congruence closure MERGED (e.g. `ifield(fdi0)` and `ifield(emi0)`
        // once `fdi0 = emi0` committed) are one value in any real model,
        // but the tableau pins each term's OWN value above – printing both
        // contradicts the merge itself (found on UCLID-pred `DLX1C0`: the
        // model pinned `fdi0 = emi0 = 0` yet the merged applications read
        // `-1` and `4`).  Overwrite every member's entry with its class
        // representative's value.
        //
        // OCCURS GUARD: the representative's value may *mention* the member
        // – an array-sorted class whose members hold each other's store
        // chains (`x@1 -> store(x@0,…)` for a merged `x@0 ≈ x@1`) would
        // otherwise install `x@0 -> store(x@0,…)`, a value containing its
        // own name.  `Model::eval` on such an entry ping-pongs through the
        // assignment table (`select_in` re-resolves the base every link),
        // so the entry is worse than none: it spins the walk to its chain
        // bound and reads back garbage.  The equality-recording pass above
        // already applies exactly this check (`occurs_in`); this pass must
        // too, because it installs values the recording pass never chose.
        {
            let keys: Vec<TermId> = model.assignments().keys().copied().collect();
            let mut reconciled: Vec<(TermId, TermId)> = Vec::new();
            for term in keys {
                let Some(node) = self.euf.term_to_node(term) else {
                    continue;
                };
                let rep_node = self.euf.find_immutable(node);
                if rep_node == node {
                    continue;
                }
                let Some(rep_term) = self.euf.node_term(rep_node) else {
                    continue;
                };
                if rep_term == term {
                    continue;
                }
                reconciled.push((term, rep_term));
            }
            for (term, rep_term) in reconciled {
                if let Some(rep_value) = model.get(rep_term)
                    && !occurs_in(manager, term, rep_value)
                {
                    model.set(term, rep_value);
                }
            }
        }

        // **EUF-representative export** (the theory layer's word on
        // uninterpreted-sorted classes – the mapped route for the
        // pigeonhole completeness gap, see the sixteenth follow-up):
        // every internalized term of an uninterpreted sort whose class
        // carries no pinned value is recorded as its class
        // representative.  Without the export, a class nothing pinned
        // (a declared constant `c0` of sort `S`, a free application
        // `f(c0)`) has *no* value in the readback, the completion's
        // universe collection sees "nothing about this sort", and the
        // synthetic seeder mints `u!0..u!7` instead – a universe of
        // phantoms the problem's own enumeration axiom
        // (`forall x. x = c0 || x = c1 || x = c2`) then falsifies at
        // every point, while the real elements never enter the domain
        // and the falsifier's identification instance can never land.
        // With the export, the universe is exactly the e-graph's classes
        // (`{c0, c1, c2, f(c0), ...}`): the enumeration axiom falsifies
        // at the extra classes through the universe-distinctness fold,
        // the instance identifies them (a sound consequence), and the
        // loop converges on the quotient.
        //
        // Soundness: a merge the e-graph committed is a consequence of
        // the asserted constraints, so `term -> rep` is a fact, and a
        // self-representative assignment (`rep -> rep`) is trivially
        // true – the export never fabricates a value.
        //
        // Gate (the sixteenth follow-up's lesson, refined): the export
        // covers only terms **mentioned in the goal's assertions**.
        // The decoded false-`sat` pollution channel ran through the
        // *search's own* terms – instance-minted compounds whose
        // exported equality values re-keyed onto minted elements and
        // mutated rows post-mint; those terms appear in no assertion,
        // so a mention gate closes the channel without declining the
        // export on table goals wholesale.  Declining wholesale (the
        // first cut, gated on the static table test) kept the
        // *assertion-mentioned* compounds value-less too – and those
        // are exactly the terms the refutation side needs: the
        // extensional family's `a = difference(union(a b), b)` never
        // conflicts, because the falsifier mining's `value_to_term`
        // never maps the semantic values back to the literal compounds,
        // so the instance at the literal tuple `(w, union(a b), b)` –
        // the one the ground solver refutes through – can never emit
        // (measured: `unknown` on a goal z3 refutes).  With the mention
        // gate, the compounds carry their e-graph values, the mining
        // binds the literal tuple, and the ground conflict lands.
        {
            let mut mentioned: FxHashSet<TermId> = FxHashSet::default();
            for &assertion in &self.asserted.assertions {
                for sub in nixie_core::ast::traversal::collect_subterms(assertion, manager) {
                    mentioned.insert(sub);
                }
            }
            let table_goal = self.mbqi.goal_uses_constructor_tables(manager);
            let mut compound_reps: Vec<(TermId, TermId)> = Vec::new();
            let node_count = self.euf.node_count() as u32;
            for idx in 0..node_count {
                let Some(term) = self.euf.node_term(idx) else {
                    continue;
                };
                // The mention filter is the *mining channel's* gate (a
                // table goal must only ever bind the goal's own
                // compounds – instance-minted ones would re-mint the
                // compound chase the tables exist to kill).  The
                // non-table export takes every internalized term: the
                // pigeonhole universe needs the *instantiated* classes
                // too (`f(c0)` appears in no assertion literally – the
                // injectivity axiom mentions `f(x)` under a binder).
                if table_goal && !mentioned.contains(&term) {
                    continue;
                }
                let Some(node) = manager.get(term) else {
                    continue;
                };
                if !matches!(
                    manager.sorts.get(node.sort).map(|s| &s.kind),
                    Some(nixie_core::sort::SortKind::Uninterpreted(_)),
                ) {
                    continue;
                }
                let rep_node = self.euf.find_immutable(idx);
                let Some(rep_term) = self.euf.node_term(rep_node) else {
                    continue;
                };
                if model.get(term).is_some() {
                    continue; // a pinned value is strictly better
                }
                if table_goal {
                    // A table goal's structure owns its interpretation:
                    // an exported assignment would surface as a harvest
                    // *entry* - a "ground pin" the tables never override
                    // (measured on set16: `intersection(a,b) -> a` pins
                    // row(a) |= row(a) \cap row(b)`, the row search
                    // derails past every budget, `unknown`).  The pair
                    // goes to the falsifier mining's compound channel
                    // instead: the mining may bind the *literal* compound
                    // at its representative's value - the refutation
                    // side's literal-tuple instance - without the pair
                    // ever becoming a pin.
                    compound_reps.push((term, rep_term));
                    continue;
                }
                model.set(term, rep_term);
            }
            self.mbqi.note_compound_representations(compound_reps);
        }

        // Get bitvector values.  Which theory owns a BV variable's value depends
        // on how it was actually constrained (see `bv_solver_is_authoritative`):
        //
        //   * BV structure (arithmetic, bitwise, shifts, concat/extract), BV
        //     (dis)equalities and BV *comparisons* are all genuinely bit-blasted
        //     – with constant operands pinned to their concrete bits – so
        //     `BvSolver::get_value` is a real witness.
        //   * Unsigned BV comparisons are *additionally* relaxed into the linear
        //     `ArithSolver` as unbounded integers.  That relaxation carries no
        //     `0 <= x < 2^width` domain bound, so its value can fall outside the
        //     bit-vector's range; it is only consulted when the BV solver has
        //     nothing, and is wrapped into range below either way.
        //
        // Establishing a single owning theory per problem keeps the extracted
        // model self-consistent instead of reading a stale value from the wrong
        // solver.
        let bv_authoritative = self.bv_solver_is_authoritative(manager);
        for &term in &self.bv_route.bv_terms {
            // Don't overwrite if already set (shouldn't happen, but be safe)
            if model.get(term).is_some() {
                continue;
            }

            // Get the bitvector width from the term's sort
            let width = manager
                .get(term)
                .and_then(|t| manager.sorts.get(t.sort))
                .and_then(|s| s.bitvec_width())
                .unwrap_or(64);

            // `get_value_big` rather than `get_value`: the latter answers `None`
            // for every bit-vector wider than 64 bits, so a 96-bit witness fell
            // through to the arithmetic relaxation and finally to `0` – the
            // model printed `#x000…0` for a variable the search had pinned to a
            // huge constant.
            let bv_value = self.bv.get_value_big(term);
            let arith_value = self.arith.value(term);
            let defaulted = bv_value.is_none() && arith_value.is_none();

            let raw_value = if bv_authoritative {
                // BV theory owns the model: prefer its bit-blasted witness, then
                // fall back to any bounded-integer value, then a default of 0.
                if let Some(bv_value) = bv_value {
                    num_bigint::BigInt::from(bv_value)
                } else if let Some(arith_value) = arith_value {
                    arith_value.to_integer().into()
                } else {
                    num_bigint::BigInt::ZERO
                }
            } else {
                // No BV atom was bit-blasted (e.g. a BV variable that only ever
                // appears under an uninterpreted function): the ArithSolver's
                // relaxation is all we have.
                if let Some(arith_value) = arith_value {
                    arith_value.to_integer().into()
                } else if let Some(bv_value) = bv_value {
                    num_bigint::BigInt::from(bv_value)
                } else {
                    num_bigint::BigInt::ZERO
                }
            };
            // A bit-vector model value must be a well-formed literal of the
            // declared width.  The arithmetic relaxation has no domain bound, so
            // it can hand back a negative or oversized integer (`(bvult x #x00)`
            // used to yield `x = -1`, printed as the malformed `#x-1`).  Wrap
            // into `[0, 2^width)` – the two's-complement reading SMT-LIB
            // prescribes – before interning the constant.
            let value_term =
                manager.mk_bitvec(nixie_core::ast::bv_wrap_unsigned(&raw_value, width), width);
            if defaulted {
                model.set_default(term, value_term);
            } else {
                model.set(term, value_term);
            }
        }

        // String values.  No string theory participates in the CDCL(T) loop, so
        // `String`-sorted variables are still unassigned at this point; recover
        // them from the ground string decision procedure, which hands back only
        // assignments it has verified against every assertion.
        // Pull every fully determined blasted term from the checked snapshot,
        // including BV arguments reached only through UF applications. They
        // need not be in the assertion-time `bv_terms` registry.
        // Unified BV generation: pull every *fully determined* blasted term
        // into the model, not just the `bv_terms` leaves.  The dispatch's
        // model builder does the same via `model_bv_values`; without it a
        // compound like `(bvurem x #x7)` has no model entry and `get-value`
        // echoes the term instead of folding it (the adopted main-core
        // snapshot is the value source – see `BvSolver::read_model_bit`).
        if self.bv.has_circuits() {
            for (term, value) in self.bv.model_bv_values() {
                if model.get(term).is_some() {
                    continue;
                }
                let Some(width) = manager
                    .get(term)
                    .and_then(|t| manager.sorts.get(t.sort))
                    .and_then(|s| s.bitvec_width())
                else {
                    continue;
                };
                let value_term = manager.mk_bitvec(
                    nixie_core::ast::bv_wrap_unsigned(&num_bigint::BigInt::from(value), width),
                    width,
                );
                model.set(term, value_term);
            }
        }
        // Boolean leaves used only as conditions in the BV circuit need
        // publication just as in the pure-BV dispatch.
        for (term, value) in self.bv.model_bool_values() {
            if model.get(term).is_none() {
                model.set(term, manager.mk_bool(value));
            }
        }
        self.extract_string_model(&mut model, manager);

        // Datatype values.  Must run last: the reconstruction reads the tester
        // literals and the field values the passes above have already recorded.
        // Field hints for the datatype repair: when a committed-false
        // equality names two selectors of the SAME field (`(fst p)` vs
        // `(fst q)`), separating that field – not whichever the repair
        // happens to pick first – is what retires the collision (and each
        // blocked round otherwise re-picks a different field and the loop
        // never converges).
        let mut dt_field_hints: FxHashMap<TermId, Vec<String>> = FxHashMap::default();
        let mut dt_injectivity_pairs: Vec<(TermId, TermId)> = Vec::new();
        for (&_var, constraint) in &self.atoms.var_to_constraint {
            let super::types::Constraint::Eq(l, r) = constraint else {
                continue;
            };
            let (Some(nl), Some(nr)) = (manager.get(*l), manager.get(*r)) else {
                continue;
            };
            let (
                TermKind::DtSelector {
                    selector: sl,
                    arg: al,
                },
                TermKind::DtSelector {
                    selector: sr,
                    arg: ar,
                },
            ) = (&nl.kind, &nr.kind)
            else {
                continue;
            };
            if sl != sr {
                continue;
            }
            if self.sat.model_value(_var) != nixie_sat::LBool::False {
                continue;
            }
            let name = manager.resolve_str(*sl).to_string();
            for arg in [*al, *ar] {
                dt_field_hints.entry(arg).or_default().push(name.clone());
            }
            // Same committed constructor on both args?  Constructor
            // injectivity then turns the false selector equality into a
            // disequality of the ARGS themselves (distinct fields of one
            // constructor are distinct values).
            let ctor_of = |arg: TermId| -> Option<String> {
                self.atoms.term_to_var.iter().find_map(|(&atom, &v)| {
                    let n = manager.get(atom)?;
                    let TermKind::DtTester {
                        constructor,
                        arg: a,
                    } = &n.kind
                    else {
                        return None;
                    };
                    if *a != arg || self.sat.model_value(v) != nixie_sat::LBool::True {
                        return None;
                    }
                    Some(manager.resolve_str(*constructor).to_string())
                })
            };
            if let (Some(ca), Some(cb)) = (ctor_of(*al), ctor_of(*ar))
                && ca == cb
            {
                let (lo, hi) = if al < ar { (*al, *ar) } else { (*ar, *al) };
                if !dt_injectivity_pairs.contains(&(lo, hi)) {
                    dt_injectivity_pairs.push((lo, hi));
                }
            }
        }
        self.extract_datatype_model(&mut model, manager, &dt_field_hints, &dt_injectivity_pairs);
        // Scalar/array analogue of the datatype repair (see its doc); runs
        // for every model, not only datatype-bearing ones.
        self.separate_committed_disequalities(&mut model, manager);
        // Selector re-derivation: a `DtSelector` term's value IS the
        // corresponding field of its argument's constructor value, so after
        // the repairs above move any constructor-valued entry, every selector
        // entry over it (and over any term whose value is that constructor)
        // must follow.  Without this the recognisor/congruence selector terms
        // keep their pre-separation defaults and the committed-false
        // equalities between them still collide.
        self.rederive_selector_entries(&mut model, manager);
        self.rederive_size_measures(&mut model, manager);

        // Rounding-mode values.  Must run after the Boolean pass above, which
        // is what put the mode-equality atoms' truth values into scope.
        self.extract_rounding_mode_model(&mut model, manager);

        // Finite sets. Runs last: synthesis reads the element values the
        // passes above pinned (arithmetic, bit-vector, string, datatype)
        // and the Boolean atoms the first pass recorded, and it verifies
        // itself before publishing (see `set_model`).
        let before_sets = nixie_time::Instant::now();
        self.extract_set_model(&mut model, manager);
        if times {
            tracing::debug!(target: "nixie_solver::model",
                "[model time] sets: {:?} (total so far {:?})",
                before_sets.elapsed(),
                started.elapsed()
            );
        }

        // Finite bags, after the set pass: the values are fully
        // determined by the arithmetic counts, and installing them is
        // also what makes `bag.count` queries answer with numbers.
        self.extract_bag_model(&mut model, manager);

        // Registered theories contribute their own values through `ModelSink`
        // (ADR 0027, ADR 0030).
        for theory in self.registered_theories.iter() {
            theory.contribute_model(&mut model, manager);
        }

        self.publish_array_reads(&mut model, manager);
        dereference_array_aliases(&mut model, manager);
        self.outcome.model = Some(model);
        if times {
            tracing::debug!(target: "nixie_solver::model", "[model time] total: {:?}", started.elapsed());
        }
    }

    /// Read the value of every free `RoundingMode` constant out of the SAT
    /// assignment.
    ///
    /// This needs no search and no heuristic, because the solver has already
    /// decided it. `Context::declare_const` asserts a closure axiom
    /// `(or (= m RNE) (= m RNA) (= m RTP) (= m RTN) (= m RTZ))` for every
    /// declared rounding-mode constant, so *any* satisfying assignment sets at
    /// least one of those five equality atoms true – and the atom that is true
    /// names the mode the solve chose.  Reading it back is therefore exact and
    /// jointly consistent across several rounding-mode constants for free:
    /// the assignment came from one model, not from five independent guesses.
    ///
    /// Getting this right matters concretely. Without it a constant the model
    /// pinned would fall through to `Context::default_value`, which reports the
    /// sort's default `roundNearestTiesToEven` – so
    /// `(assert (not (= m RNE)))` would answer `sat` and then print a "model"
    /// that falsifies its own assertion.
    fn extract_rounding_mode_model(&self, model: &mut Model, manager: &mut TermManager) {
        // Nothing to extract, and – the reason this guard is first rather than
        // a mere optimization – nothing to *build*: `mk_rounding_mode` below
        // would otherwise set the manager's `rounding_mode_used` flag on every
        // solve, and `Context::check_sat_core` reads that flag to decide
        // whether the five-modes distinctness axiom is needed. A script with
        // no rounding mode in it would start asserting one extra axiom per
        // `check-sat`.
        if !manager.rounding_mode_used() {
            return;
        }
        let rm_sort = manager.sorts.rounding_mode_sort;
        let mode_terms: Vec<(nixie_core::ast::RoundingMode, TermId)> =
            nixie_core::ast::RoundingMode::ALL
                .into_iter()
                .map(|rm| (rm, manager.mk_rounding_mode(rm)))
                .collect();
        let mode_ids: FxHashSet<TermId> = mode_terms.iter().map(|&(_, t)| t).collect();

        // Every free rounding-mode variable reachable from the assertions.
        let mut targets: Vec<TermId> = Vec::new();
        let mut seen: FxHashSet<TermId> = FxHashSet::default();
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        let mut stack: Vec<TermId> = self.asserted.assertions.clone();
        while let Some(term) = stack.pop() {
            if !visited.insert(term) {
                continue;
            }
            let Some(td) = manager.get(term) else {
                continue;
            };
            if matches!(td.kind, TermKind::Var(_)) && td.sort == rm_sort {
                if !mode_ids.contains(&term) && seen.insert(term) {
                    targets.push(term);
                }
            }
            for child in nixie_core::ast::traversal::get_children(&td.kind) {
                stack.push(child);
            }
        }

        for target in targets {
            // Prefer the equality atom the SAT core assigned true; fall back
            // to `Undef` (leave the model without an entry) rather than
            // guessing.
            for (rm, mode_term) in &mode_terms {
                let eq = manager.mk_eq(target, *mode_term);
                if let Some(&var) = self.atoms.term_to_var.get(&eq)
                    && self.sat.model_value(var) == nixie_sat::LBool::True
                {
                    let value = manager.mk_rounding_mode(*rm);
                    model.set(target, value);
                    break;
                }
            }
        }
    }

    /// Reconstruct a concrete constructor value for every datatype-sorted term
    /// the assertions mention.
    ///
    /// Without this the model simply has no entry for a datatype constant and
    /// `(get-model)` completes it from the sort default – the datatype's first
    /// nullary constructor – so `((_ is cons) l) ∧ (= (head l) 7)` was answered
    /// `sat` (correctly) with the witness `l = nil`, which satisfies neither
    /// conjunct.  The verdict was sound; the witness was not.
    ///
    /// The value is read out of the assignment the search actually committed:
    /// the constructor from whichever tester literal the SAT core set true (the
    /// exhaustiveness / exclusivity axioms guarantee exactly one), and each
    /// field from the accessor term's own model value.
    ///
    /// # Soundness with respect to the model-verification gate
    ///
    /// [`Solver::model_refutes_assertions`] runs *after* `build_model` and
    /// downgrades a `Sat` whose model provably falsifies an assertion.  Every
    /// entry added here is datatype-sorted with a [`TermKind::DtConstructor`]
    /// value, and `Solver::parse_value_term` – the only way a model entry
    /// reaches that gate – recognises exactly `True`/`False`/`IntConst`/
    /// `RealConst`.  A datatype entry therefore always evaluates to `None`
    /// ("inconclusive"), never to `Some(Bool(false))`, so no reconstruction –
    /// complete, partial, or absent – can turn a correct `sat` into `unknown`.
    fn extract_datatype_model(
        &self,
        model: &mut Model,
        manager: &mut TermManager,
        dt_field_hints: &FxHashMap<TermId, Vec<String>>,
        injectivity_pairs: &[(TermId, TermId)],
    ) {
        // O(1) guard: datatype lemmas exist iff the assertion set mentions a
        // datatype term, so a datatype-free problem never pays for the walk.
        if self.dt.axioms.dt_axiom_instances.is_empty() {
            return;
        }
        let Some(scan) = self.datatype_scan(manager) else {
            return;
        };

        // Resolve the declaration of every datatype sort reachable through the
        // scanned sorts' *fields* as well, so the recursion below never needs
        // the manager immutably while it is interning value terms.
        let mut decls = scan.decls;
        let mut pending: Vec<SortId> = decls
            .values()
            .flat_map(|decl| decl.constructors.iter())
            .flat_map(|constructor| constructor.fields.iter())
            .filter(|field| field.is_datatype)
            .map(|field| field.sort)
            .collect();
        while let Some(sort) = pending.pop() {
            if decls.contains_key(&sort) {
                continue;
            }
            let Some(decl) = resolve_decl(sort, manager) else {
                continue;
            };
            pending.extend(
                decl.constructors
                    .iter()
                    .flat_map(|constructor| constructor.fields.iter())
                    .filter(|field| field.is_datatype)
                    .map(|field| field.sort),
            );
            decls.insert(sort, decl);
        }

        // `scan.members` is already ordered by sort id and then term id, so the
        // reconstruction is deterministic.  Constructor applications written out
        // in the formula go first: such a term *is* its own value, so it is the
        // most concrete witness in its equality class, and propagating it is
        // what makes `(assert (= p (mk-pair 1 2)))` report `p = (mk-pair 1 2)`
        // instead of rebuilding `p` from accessors whose numbers the arithmetic
        // model never had to separate.
        let (_, equal_adjacency) = self.decided_dt_equalities(model, manager);
        for literal_pass in [true, false] {
            for (sort, terms) in &scan.members {
                for &term in terms {
                    if model.get(term).is_some() {
                        continue;
                    }
                    let is_literal = manager
                        .get(term)
                        .is_some_and(|node| matches!(node.kind, TermKind::DtConstructor { .. }));
                    if is_literal != literal_pass {
                        continue;
                    }
                    let Some(value) =
                        self.reconstruct_dt_value(term, *sort, &decls, model, manager)
                    else {
                        continue;
                    };
                    model.set(term, value);
                    // Everything the search proved equal to `term` denotes the
                    // same value, so it reports the same witness.
                    for member in equality_class(term, &equal_adjacency) {
                        Self::record_dt_value(member, value, model);
                    }
                }
            }
        }

        self.refine_array_fields(&scan.members, &equal_adjacency, model, manager);

        self.separate_disequal_dt_values(&decls, dt_field_hints, injectivity_pairs, model, manager);
        for (sort, terms) in &scan.members {
            for &term in terms {
                if let Some(value) = model.get(term) {
                    self.record_array_fields(term, value, *sort, &decls, model, manager);
                }
            }
        }
        debug_verify_dt_model(&self.asserted.assertions, model, manager);
    }

    /// Re-derive every `dt.size!<id>` measure variable's model entry from
    /// the reconstructed value of the term it measures:
    /// `size(C(fields)) = 1 + Σ size(datatype fields)`.
    ///
    /// The measure is only ever *constrained* by the axioms (non-negative,
    /// `outer > inner`, congruence), never defined – so the model's entry is
    /// whatever the tableau defaulted it to, and a committed-false size
    /// equality reported by the collision gate could not be trusted OR
    /// repaired.  Deriving from the reconstruction satisfies every constraint
    /// (strictly greater than each datatype child, ≥ 0, equal for equal
    /// values) and makes equal derived sizes on a committed-false equality a
    /// genuine "the search must separate the trees" signal – which the
    /// blocking loop can act on.
    fn rederive_size_measures(&mut self, model: &mut Model, manager: &mut TermManager) {
        const DT_SIZE_PREFIX: &str = super::dt_axioms::DT_SIZE_MEASURE;
        // (measured term, size var) for every encoded measure variable.
        let mut pairs: Vec<(TermId, TermId)> = Vec::new();
        for &t in self.atoms.term_to_var.keys() {
            let Some(TermKind::Var(name)) = manager.get(t).map(|n| &n.kind) else {
                continue;
            };
            let name = manager.resolve_str(*name);
            let Some(id) = name.strip_prefix(DT_SIZE_PREFIX) else {
                continue;
            };
            let Ok(id) = id.parse::<u32>() else {
                continue;
            };
            pairs.push((TermId::new(id), t));
        }
        if pairs.is_empty() {
            return;
        }
        // Memoised size computation over the reconstructed values.  The
        // closure cannot call itself, so the recursion is expressed as a
        // two-phase worklist: expand each term's children first (memo
        // misses), then fold.  Values are finite trees; the phase bound is
        // belt-and-braces against a malformed cycle.
        const MAX_SIZE: i64 = 1 << 40;
        fn size_of(
            term: TermId,
            model: &Model,
            memo: &mut FxHashMap<TermId, Option<i64>>,
            manager: &TermManager,
        ) -> Option<i64> {
            let mut stack: Vec<TermId> = vec![term];
            while let Some(t) = stack.pop() {
                if memo.contains_key(&t) {
                    continue;
                }
                let Some(val) = model.get(t) else {
                    memo.insert(t, None);
                    continue;
                };
                let Some(node) = manager.get(val) else {
                    memo.insert(t, None);
                    continue;
                };
                let TermKind::DtConstructor { args, .. } = &node.kind else {
                    memo.insert(t, None);
                    continue;
                };
                let mut pending: Vec<TermId> = Vec::new();
                for &arg in args {
                    let is_dt = manager
                        .get(arg)
                        .is_some_and(|n| manager.sorts.is_datatype(n.sort));
                    if is_dt && !memo.contains_key(&arg) {
                        pending.push(arg);
                    }
                }
                if pending.is_empty() {
                    let mut total: i64 = 1;
                    for &arg in args {
                        let is_dt = manager
                            .get(arg)
                            .is_some_and(|n| manager.sorts.is_datatype(n.sort));
                        if !is_dt {
                            continue;
                        }
                        match memo.get(&arg).copied().flatten() {
                            Some(child) => {
                                total = total.saturating_add(child);
                                if total > MAX_SIZE {
                                    memo.insert(t, None);
                                    return size_from(memo, term);
                                }
                            }
                            None => {
                                memo.insert(t, None);
                                return size_from(memo, term);
                            }
                        }
                    }
                    memo.insert(t, Some(total));
                } else {
                    // Re-visit after the children; marker None prevents
                    // infinite re-push of the same node.
                    memo.insert(t, None);
                    stack.push(t);
                    stack.extend(pending);
                }
            }
            size_from(memo, term)
        }
        fn size_from(memo: &FxHashMap<TermId, Option<i64>>, term: TermId) -> Option<i64> {
            memo.get(&term).copied().flatten()
        }
        let mut memo: FxHashMap<TermId, Option<i64>> = FxHashMap::default();
        self.dt.dt_derived_size_vars.clear();
        for (measured, svar) in pairs.iter() {
            if let Some(n) = size_of(*measured, model, &mut memo, manager) {
                model.set(*svar, manager.mk_int(num_bigint::BigInt::from(n)));
                self.dt.dt_derived_size_vars.insert(*svar);
            }
        }

        // ======== Size-splitting repair ========
        // A committed-false size equality whose two sides derived EQUAL
        // canonical sizes is not necessarily a refutation: distinct values
        // may carry distinct sizes (the congruence axiom forces equal sizes
        // only for EQUAL terms), so the model is free to split them – which
        // is also what the search's committed atom asks for.  Override one
        // side by +1 and re-derive everything through the override: ancestor
        // sizes recompute with the bumped child, which re-establishes
        // `outer > inner` by construction (1 + Σ children > each child).
        //
        // Soundness guard: only bump a side whose measured term's
        // reconstructed VALUE is distinct from every other measured term's
        // value – a shared value means some committed-true term equality
        // may hold between the two sides' terms, and congruence would then
        // require the sizes to stay equal.
        if !self.config.knobs.no_size_split {
            let value_of = |t: TermId| model.get(t);
            let mut committed_false_size_pairs: Vec<(TermId, TermId)> = Vec::new();
            for (&var, constraint) in self.atoms.var_to_constraint.iter() {
                let super::types::Constraint::Eq(l, r) = constraint else {
                    continue;
                };
                let is_size = |t: TermId| {
                    self.dt.dt_derived_size_vars.contains(&t)
                        && manager
                            .get(t)
                            .is_some_and(|n| matches!(n.kind, TermKind::Var(_)))
                };
                if !is_size(*l) || !is_size(*r) {
                    continue;
                }
                if self.sat.model_value(var) != nixie_sat::LBool::False {
                    continue;
                }
                // equal entries => a collision to repair
                if model.get(*l) == model.get(*r) {
                    committed_false_size_pairs.push((*l, *r));
                }
            }
            if !committed_false_size_pairs.is_empty() {
                // measured term for each size var
                let mut var_to_measured: FxHashMap<TermId, TermId> = FxHashMap::default();
                for (measured, svar) in pairs.iter() {
                    var_to_measured.insert(*svar, *measured);
                }
                // all measured values (for the shared-value guard)
                let measured_values: Vec<Option<TermId>> =
                    pairs.iter().map(|(m, _)| value_of(*m)).collect();
                let mut overrides: FxHashMap<TermId, i64> = FxHashMap::default();
                for (sl, sr) in committed_false_size_pairs {
                    let Some(ml) = var_to_measured.get(&sl) else {
                        continue;
                    };
                    let Some(mr) = var_to_measured.get(&sr) else {
                        continue;
                    };
                    // prefer bumping the side whose value is unshared
                    let bump_side = |m: TermId| -> bool {
                        let Some(v) = value_of(m) else {
                            return false;
                        };
                        measured_values.iter().filter(|x| **x == Some(v)).count() == 1
                    };
                    let target = if bump_side(*ml) {
                        *ml
                    } else if bump_side(*mr) {
                        *mr
                    } else {
                        continue;
                    };
                    // canonical size + 1
                    if let Some(base) = size_of(target, model, &mut memo, manager) {
                        overrides.insert(target, base + 1);
                    }
                }
                if !overrides.is_empty() {
                    // re-derive with overrides: seed the memo so the folded
                    // parents see the bumped children.
                    let mut memo2: FxHashMap<TermId, Option<i64>> = FxHashMap::default();
                    for (t, v) in &overrides {
                        memo2.insert(*t, Some(*v));
                    }
                    // size_of must respect pre-seeded values: it already
                    // skips memo hits, so recompute every pair fresh.
                    for (measured, svar) in pairs.iter() {
                        if overrides.contains_key(measured) {
                            let v = overrides[measured];
                            model.set(*svar, manager.mk_int(num_bigint::BigInt::from(v)));
                            continue;
                        }
                        if let Some(n) = size_of(*measured, model, &mut memo2, manager) {
                            model.set(*svar, manager.mk_int(num_bigint::BigInt::from(n)));
                        }
                    }
                }
            }
        }
    }

    /// Re-derive every `DtSelector` term's model entry from its argument's
    /// current constructor value (`sel(C(a…)) = a_i`), iterating to a
    /// fixpoint so selector chains settle.  This is what makes a separated
    /// datatype value propagate to the whole derived selector graph – the
    /// missing piece that left recognisor/congruence selector terms colliding
    /// after `separate_disequal_dt_values` had already separated the
    /// constructors themselves.
    fn rederive_selector_entries(&self, model: &mut Model, manager: &TermManager) {
        // Selector terms to consider: every DtSelector term the encoding
        // knows (term_to_var keys) plus any DtSelector already in the model.
        let mut selector_terms: Vec<TermId> = self
            .atoms
            .term_to_var
            .keys()
            .copied()
            .filter(|t| {
                manager
                    .get(*t)
                    .is_some_and(|n| matches!(n.kind, TermKind::DtSelector { .. }))
            })
            .collect();
        // Selector terms that never got a variable of their own but appear as
        // the SIDES of encoded equality constraints (the recognisor/congruence
        // atoms name `(fst p)` etc. directly).
        for constraint in self.atoms.var_to_constraint.values() {
            if let super::types::Constraint::Eq(l, r) = constraint {
                for side in [*l, *r] {
                    if manager
                        .get(side)
                        .is_some_and(|n| matches!(n.kind, TermKind::DtSelector { .. }))
                        && !selector_terms.contains(&side)
                    {
                        selector_terms.push(side);
                    }
                }
            }
        }
        selector_terms.sort_unstable_by_key(|t| t.raw());
        selector_terms.dedup();
        // One fixpoint iteration: for each selector term, if its argument's
        // value is a constructor application, set the selector's entry to the
        // named field's arg.  Repeat while anything changes (chains).
        for _ in 0..8 {
            let mut changed = false;
            for &sel_term in &selector_terms {
                let Some(TermKind::DtSelector { selector, arg }) =
                    manager.get(sel_term).map(|n| n.kind.clone())
                else {
                    continue;
                };
                // Fold order: (1) the argument term is ITSELF a literal
                // constructor application – `sel(C(a…))` is `a_i`
                // syntactically, no model entry needed (the pure-equality
                // path never reconstructs axiom-internal constructor terms,
                // so their selectors have nothing else to read); (2) the
                // argument's model VALUE is a constructor – read the field
                // from it.
                let (constructor, args): (nixie_core::interner::Spur, Vec<TermId>) =
                    match manager.get(arg).map(|n| n.kind.clone()) {
                        Some(TermKind::DtConstructor { constructor, args }) => {
                            (constructor, args.to_vec())
                        }
                        _ => {
                            let Some(arg_val) = model.get(arg) else {
                                continue;
                            };
                            let Some(val_node) = manager.get(arg_val) else {
                                continue;
                            };
                            let TermKind::DtConstructor { constructor, args } = &val_node.kind
                            else {
                                continue;
                            };
                            (*constructor, args.iter().copied().collect())
                        }
                    };
                let arg_val_ctor_sort = match manager.get(arg).map(|n| n.kind.clone()) {
                    Some(TermKind::DtConstructor { .. }) => manager.get(arg).map(|n| n.sort),
                    _ => model.get(arg).and_then(|v| manager.get(v).map(|n| n.sort)),
                };
                // Field position by selector name via the declaration.
                let Some(sort) = arg_val_ctor_sort else {
                    continue;
                };
                let Some(decl) = super::dt_axioms::resolve_decl(sort, manager) else {
                    continue;
                };
                let ctor_name = manager.resolve_str(constructor).to_string();
                let Some(cinfo) = decl.constructors.iter().find(|c| c.name == ctor_name) else {
                    continue;
                };
                let sel_name = manager.resolve_str(selector).to_string();
                let Some(pos) = cinfo.fields.iter().position(|f| f.selector == sel_name) else {
                    continue;
                };
                let Some(field_val) = args.get(pos) else {
                    continue;
                };
                if model.get(sel_term) != Some(*field_val) {
                    model.set(sel_term, *field_val);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }

    /// Pull apart the model entries of any committed-false equality whose two
    /// sides rendered identically – the scalar/array analogue of
    /// [`Self::separate_disequal_dt_values`].
    ///
    /// Found while landing the gate's collision half (2026-08-28): a
    /// committed-false `(= (select a k) (select b k))` – the array
    /// extensionality witness – collided in the printed model because the
    /// reads' entries came from the unconstrained-array defaulting, and the
    /// numeric trichotomy could not help: the Select terms have no arithmetic
    /// presence, so a strict bound over them constrains nothing the model
    /// builder reads.  The honest repair is at the value level and only
    /// there: when the core committed `x != y` and the model prints them
    /// equal, re-value ONE side – provided that side is pinned by nothing
    /// (it occurs in no assertion subterm, and in no committed-TRUE equality
    /// atom whose partner would then disagree with it).  A side anything
    /// constrains is left alone and the pair is skipped; the gate's collision
    /// half then still reports the model honestly as refuted (`Unknown`),
    /// never wrongly as `Sat`.
    fn separate_committed_disequalities(&self, model: &mut Model, manager: &mut TermManager) {
        // Committed-true atoms' FULL SUBTERM CLOSURE: re-valuing any of them
        // would break a live equality – not only the atom's own sides, but
        // anything under them (a datatype recognisor commits
        // `p = mk-pair(fst p, snd p)`; its `fst p` subterm is as pinned as
        // the sides are, and bumping it would leave the model disagreeing
        // with a committed-true atom).
        let mut true_sides: FxHashSet<TermId> = FxHashSet::default();
        // The committed-false pairs to check.
        let mut false_pairs: Vec<(TermId, TermId)> = Vec::new();
        for (&atom, &var) in &self.atoms.term_to_var {
            let Some(TermKind::Eq(l, r)) = manager.get(atom).map(|t| &t.kind) else {
                continue;
            };
            let (l, r) = (*l, *r);
            match self.sat.model_value(var) {
                nixie_sat::LBool::True => {
                    for t in core::iter::once(atom)
                        .chain(nixie_core::ast::traversal::collect_subterms(atom, manager))
                    {
                        true_sides.insert(t);
                    }
                }
                nixie_sat::LBool::False => false_pairs.push((l, r)),
                _ => {}
            }
        }
        if false_pairs.is_empty() {
            return;
        }
        let pinned = assertion_subterms(&self.asserted.assertions, manager);
        // Committed-true atoms that MENTION any false pair's sides: after a
        // bump (+ rebuild propagation) each must still evaluate non-false
        // under the modified model, or the bump is reverted (below).
        let true_containers: Vec<TermId> = self
            .atoms
            .term_to_var
            .iter()
            .filter(|(_, v)| self.sat.model_value(**v) == nixie_sat::LBool::True)
            .map(|(a, _)| *a)
            .filter(|a| {
                let subs = nixie_core::ast::traversal::collect_subterms(*a, manager);
                false_pairs
                    .iter()
                    .any(|(l, r)| subs.contains(l) || subs.contains(r))
            })
            .collect();
        for (l, r) in false_pairs {
            // Datatype-sorted sides are the datatype repair's province: their
            // model entries form a derived value graph (constructor entries,
            // selector-of-constructor entries, recognisor chains) that a bare
            // bump desynchronises – the committed-true re-verification below
            // would revert it anyway.  Extending this pass to re-derive that
            // graph is the tracked next step (see the study).
            let dt_sorted = |t: TermId| {
                // A datatype-sorted side, or any selector application into
                // one (an Int-sorted `(fst p)` is as much part of the
                // datatype value graph as `p` itself): the recognisor
                // tautologies make those sides live under committed-true
                // atoms, and re-deriving the graph after a bump is the
                // tracked next step.
                manager.get(t).is_some_and(|n| {
                    manager.sorts.is_datatype(n.sort)
                        || matches!(n.kind, TermKind::DtSelector { .. })
                })
            };
            if dt_sorted(l) || dt_sorted(r) {
                continue;
            }
            let (Some(lv), Some(rv)) = (model.get(l), model.get(r)) else {
                continue;
            };
            if lv != rv {
                continue; // already separated
            }
            // Pick the side to re-value: one no ASSERTION pins.  The
            // committed-true atoms no longer block outright – the bump's
            // rebuild propagation keeps constructor-valued ones true, and the
            // post-bump re-verification below reverts anything that would
            // actually flip one to false.
            let free = |t: TermId| !pinned.contains(&t);
            let bump = if free(l) {
                Some(l)
            } else if free(r) {
                Some(r)
            } else {
                None
            };
            let Some(side) = bump else {
                continue;
            };
            let Some(node) = manager.get(if side == l { lv } else { rv }).cloned() else {
                continue;
            };
            let bumped = match node.kind {
                TermKind::IntConst(v) => {
                    // A +1 that lands ON the partner's value would trade one
                    // committed-false collision for another (the datatype
                    // repair may already have moved the partner); step past it.
                    let partner = model
                        .get(if side == l { r } else { l })
                        .and_then(|o| manager.get(o))
                        .map(|n| n.kind.clone());
                    let mut value = v + 1;
                    if let Some(TermKind::IntConst(w)) = partner
                        && w == value
                    {
                        value += 1;
                    }
                    manager.mk_int(value)
                }
                TermKind::RealConst(v) => {
                    let one = num_rational::BigRational::from_integer(1.into());
                    let partner = model
                        .get(if side == l { r } else { l })
                        .and_then(|o| manager.get(o))
                        .map(|n| n.kind.clone());
                    let mut value =
                        num_rational::BigRational::new((*v.numer()).into(), (*v.denom()).into())
                            + &one;
                    if let Some(TermKind::RealConst(w)) = partner
                        && num_rational::BigRational::new((*w.numer()).into(), (*w.denom()).into())
                            == value
                    {
                        value += one;
                    }
                    let numerator = manager.mk_int(value.numer().clone());
                    let denominator = manager.mk_int(value.denom().clone());
                    manager.mk_rdiv(numerator, denominator)
                }
                _ => continue, // non-numeric collisions are other theories' to repair
            };
            // Snapshot before any proposal or dependent constructor update.
            // Model::clone also preserves which assignments are defaults.
            let saved = model.clone();
            model.set(side, bumped);
            // Propagate through constructor entries: a model entry that is a
            // datatype constructor application SPITTING the bumped term as an
            // argument must be rebuilt with the new field, or every
            // committed-true recognisor/congruence atom over it flips false
            // (the skip-guard's `true_sides` exists precisely because of
            // them; rebuilding is what makes the bump safe instead).
            let entries: Vec<(TermId, TermId)> =
                model.assignments().iter().map(|(t, v)| (*t, *v)).collect();
            // (term, new value, old_arg -> new_arg per changed field)
            type Rebuilt = (TermId, TermId, Vec<(TermId, TermId)>);
            let mut rebuilt: Vec<Rebuilt> = Vec::new();
            for (t, v) in entries.iter().filter(|(t, _)| *t != side) {
                // Extract constructor info without holding a borrow across
                // the `mk_dt_constructor` call below.
                let ck = manager.get(*v).and_then(|n| {
                    if let TermKind::DtConstructor { constructor, args } = &n.kind {
                        let pos = args.iter().position(|a| *a == side);
                        Some((*constructor, args.clone(), pos))
                    } else {
                        None
                    }
                });
                let Some((constructor, args, pos_opt)) = ck else {
                    continue;
                };
                let Some(pos) = pos_opt else {
                    continue;
                };
                let mut new_args = args.clone();
                new_args[pos] = bumped;
                let Some(tnode) = manager.get(*t) else {
                    continue;
                };
                let sort = tnode.sort;
                let name = manager.resolve_str(constructor).to_string();
                rebuilt.push((
                    *t,
                    manager.mk_dt_constructor(&name, new_args, sort),
                    vec![(args[pos], bumped)],
                ));
            }
            for (t, v, _) in &rebuilt {
                model.set(*t, *v);
            }
            // Selector entries over a rebuilt constructor: their value IS the
            // field's arg, so a changed field's selector entry must move with
            // it (matched by the old value, which for these congruence shapes
            // is exactly the field).
            let mut selector_updates: Vec<(TermId, TermId)> = Vec::new();
            for (t, _) in entries.iter() {
                let Some(node) = manager.get(*t) else {
                    continue;
                };
                let TermKind::DtSelector { arg, .. } = &node.kind else {
                    continue;
                };
                let Some((_, _, arg_map)) = rebuilt.iter().find(|(rt, _, _)| rt == arg) else {
                    continue;
                };
                let Some(old_value) = model.assignments().get(t) else {
                    continue;
                };
                if let Some((_, n)) = arg_map.iter().find(|(o, _)| *o == *old_value) {
                    selector_updates.push((*t, *n));
                }
            }
            for (t, v) in selector_updates {
                model.set(t, v);
            }
            // Soundness re-verification: every committed-true atom that
            // mentions a bumped side must still evaluate non-false under the
            // modified model.  A definite `false` means the bump broke a
            // live equality; revert the bump (and its rebuilds) entirely.
            // Read the proposed interpretation, never the live theory state
            // that still describes the pre-proposal assignment.
            let broke = true_containers.iter().any(|atom| {
                matches!(
                    self.eval_under_interpretation(*atom, model, manager),
                    super::model_eval::EvalOutcome::Value(super::EvalVal::Bool(false))
                )
            });
            if broke {
                *model = saved;
            }
        }
    }

    /// Pull apart two datatype values that the search proved *distinct* but the
    /// reconstruction rendered identically.
    ///
    /// Distinctness of two applications of the *same* constructor lives entirely
    /// in their fields, and a field the theory never pinned has no witness of its
    /// own: `(assert (not (= p q)))` over `(mk-pair (fst Int) (snd Int))` leaves
    /// the linear solver free to report the same value for `(fst p)` and
    /// `(fst q)` (it discharges disequalities by case split, not by separating
    /// witnesses – the same effect `Solver::eval_in_model` documents for
    /// `distinct`), so both sides reconstructed to `(mk-pair 0 0)`.
    ///
    /// Source assertions, encoded ground roots, and constructor arguments pin
    /// fields. Bounded exact numeric offsets and datatype constructor alternatives
    /// move entire proven equality classes. Each proposal must reduce collisions
    /// without introducing a new known violation; the final model certification
    /// still checks the complete interpretation before publication.
    fn separate_disequal_dt_values(
        &self,
        decls: &FxHashMap<SortId, DeclInfo>,
        dt_field_hints: &FxHashMap<TermId, Vec<String>>,
        injectivity_pairs: &[(TermId, TermId)],
        model: &mut Model,
        manager: &mut TermManager,
    ) {
        self.separate_datatype_models(decls, dt_field_hints, injectivity_pairs, model, manager);
    }

    /// The datatype-sorted term pairs whose equality atom the search decided
    /// *false*, plus the adjacency of the ones it decided *true*.
    ///
    /// Read from the encoded `Eq` atoms rather than from `var_to_constraint`, so
    /// it sees every equality the Tseitin encoder internalised regardless of
    /// which theory ended up owning it – including the reconstruction axiom's
    /// own `t = Ci(sel(t)…)`, which relates every opaque datatype term to a
    /// constructor application.  Ordered by term id for determinism.
    fn decided_dt_equalities(&self, model: &Model, manager: &TermManager) -> DecidedEqualities {
        let mut disequal: Vec<(TermId, TermId)> = Vec::new();
        let mut adjacency: FxHashMap<TermId, Vec<TermId>> = FxHashMap::default();
        for &atom in self.atoms.term_to_var.keys() {
            let Some(TermKind::Eq(left, right)) = manager.get(atom).map(|node| &node.kind) else {
                continue;
            };
            let (left, right) = (*left, *right);
            if !manager
                .get(left)
                .is_some_and(|node| manager.sorts.is_datatype(node.sort))
            {
                continue;
            }
            // Two different sources of truth, one per direction (found by
            // rooting the wrong-datatype-witness bug to the bottom,
            // 2026-08-28):
            //
            // * DISEQUALITY comes from the SAT core's committed polarity –
            //   the core committing `(= a b)` to false IS the fact "the
            //   search decided these distinct", and it is knowable even
            //   when EUF never interned the terms (the first-round shape of
            //   the bug: the negative atom was committed but its theory
            //   processing had been backtracked, so EUF had no nodes and no
            //   disequality to read).
            // * EQUALITY comes from the EUF congruence closure ONLY.  The
            //   SAT-true polarity of an `Eq` atom is *not* an equality
            //   fact: the recognisor and constructor-congruence axioms are
            //   implications whose consequents are free Booleans, and a
            //   trajectory that sets one true under a false (or unproven)
            //   premise chained `p = C(…) = C'(…) = q` through the old
            //   adjacency and made the repair decline on a pair it had to
            //   separate.  An EUF merge, by contrast, is a proven,
            //   congruence-closed equality the model is then required to
            //   render identically.
            let sat_decided = self
                .atoms
                .term_to_var
                .get(&atom)
                .and_then(|&var| match self.sat.model_value(var) {
                    nixie_sat::LBool::True => Some(true),
                    nixie_sat::LBool::False => Some(false),
                    _ => None,
                })
                .or_else(|| model.get(atom).and_then(|value| bool_value(value, manager)));
            let euf_merged = match (self.euf.term_to_node(left), self.euf.term_to_node(right)) {
                (Some(na), Some(nb)) => self.euf.are_equal_immutable(na, nb),
                _ => false,
            };
            match (sat_decided, euf_merged) {
                (Some(false), _) => disequal.push((left.min(right), left.max(right))),
                (_, true) => {
                    adjacency.entry(left).or_default().push(right);
                    adjacency.entry(right).or_default().push(left);
                }
                _ => {}
            }
        }
        disequal.sort_unstable();
        disequal.dedup();
        for neighbours in adjacency.values_mut() {
            neighbours.sort_unstable();
            neighbours.dedup();
        }
        (disequal, adjacency)
    }

    /// Record `value` as the model entry for the datatype term `term`, unless it
    /// already has one.
    ///
    /// Restricted to *datatype-sorted* terms on purpose.  Recording a scalar
    /// field value here instead would put a number in front of
    /// [`Solver::model_refutes_assertions`] that no theory had committed to, and
    /// an unconstrained accessor such as `(head nil)` – which SMT-LIB leaves
    /// free – could then "falsify" `(= (head nil) 42)` and downgrade a correct
    /// `sat` to `unknown`.  A datatype value is inert for that gate (see
    /// [`Solver::extract_datatype_model`]), so memoising one is always safe.
    /// The second phase of the datatype values (issue #187): every
    /// array-sorted field – at any depth – read again from its class, now
    /// that every datatype value is built.
    ///
    /// The first phase builds the values one term at a time, and an array
    /// field's class may depend on values not built yet: the sequence
    /// encoding writes `(store (sf q1) (+ (so q1) (+ (sl q1) 1)) 5)`, whose
    /// index is only readable through `q1`'s value, while the search may have
    /// put that `store` in the class of `q0`'s field (`b = store(store(b, 1,
    /// 5), 2, 5)` for the shared base). The integer fields never depend on an
    /// array, so after the first phase every index reads; a round that
    /// changes a value may make another readable, so the rounds run to a
    /// fixpoint, bounded.
    fn refine_array_fields(
        &self,
        members: &[(SortId, Vec<TermId>)],
        equal_adjacency: &FxHashMap<TermId, Vec<TermId>>,
        model: &mut Model,
        manager: &mut TermManager,
    ) {
        const MAX_ROUNDS: usize = 4;
        let terms: Vec<(SortId, TermId)> = {
            let mut all: Vec<(SortId, TermId)> = members
                .iter()
                .flat_map(|(sort, terms)| terms.iter().map(move |t| (*sort, *t)))
                .collect();
            all.sort_unstable_by_key(|(_, t)| *t);
            all
        };
        for _ in 0..MAX_ROUNDS {
            let mut changed = false;
            for &(sort, term) in &terms {
                let Some(value) = model.get(term) else {
                    continue;
                };
                let refined = self.refine_value(value, term, sort, &*model, manager, 0);
                if refined == value {
                    continue;
                }
                changed = true;
                for member in equality_class(term, equal_adjacency) {
                    if model.get(member) == Some(value) {
                        model.set(member, refined);
                    }
                }
                if model.get(term) == Some(value) {
                    model.set(term, refined);
                }
            }
            if !changed {
                break;
            }
        }
    }

    /// `value`, the constructor application built for `source`, with each
    /// array field read again from the class of `source`'s field and each
    /// datatype field refined the same way – the field's source is the
    /// selector over `source`, folded when `source` is a constructor literal.
    fn refine_value(
        &self,
        value: TermId,
        source: TermId,
        sort: SortId,
        model: &Model,
        manager: &mut TermManager,
        depth: u32,
    ) -> TermId {
        nixie_core::stack_guard!(value);
        const MAX_DEPTH: u32 = 16;
        if depth > MAX_DEPTH {
            return value;
        }
        let Some(TermKind::DtConstructor { constructor, args }) =
            manager.get(value).map(|d| d.kind.clone())
        else {
            return value;
        };
        let name = manager.resolve_str(constructor).to_string();
        let Some(def) = manager
            .sorts
            .datatype_name(sort)
            .and_then(|dt| manager.sorts.get_datatype(dt))
        else {
            return value;
        };
        let Some(fields) = def
            .constructors
            .iter()
            .find(|c| manager.sorts.resolve_spur(c.name) == name)
            .map(|c| {
                c.selectors
                    .iter()
                    .map(|(sel, s)| (manager.sorts.resolve_spur(*sel).to_string(), *s))
                    .collect::<Vec<_>>()
            })
        else {
            return value;
        };
        if fields.len() != args.len() {
            return value;
        }
        let mut refined = args.to_vec();
        for (j, (selector, field_sort)) in fields.into_iter().enumerate() {
            let field_source = manager.mk_dt_selector(&selector, source, field_sort);
            if is_array_sorted_sort(manager, field_sort) {
                if let Some(array) =
                    self.array_field_value(field_source, field_sort, model, manager)
                {
                    refined[j] = array;
                }
            } else if manager.sorts.is_datatype(field_sort) {
                refined[j] =
                    self.refine_value(args[j], field_source, field_sort, model, manager, depth + 1);
            }
        }
        if refined == args.to_vec() {
            return value;
        }
        manager.mk_dt_constructor(&name, refined, sort)
    }

    /// Give each ARRAY-sorted field read of `term` – `(sf q)` – the array
    /// value `term`'s value holds in that field (issue #187).
    ///
    /// The read may carry an entry of its own already: the raw `store` term
    /// a committed equality `(sf q2) = (store (sf q1) i 5)` recorded, or an
    /// alias. The evaluator reads an entry and stops, so `(select (sf q2) 1)`
    /// was evaluated through that chain – over the other members' raw
    /// entries, which may alias in a cycle – and could answer an element
    /// the printed `q2` contradicts. The field value is the class's reading
    /// ([`Self::array_field_value`]), so the entry it replaces denotes the
    /// same array; this only makes the two readings one. Only where `term`'s
    /// value is `value` (the recording is first-wins), and only for a read
    /// that is a selector application – a constructor literal's selector
    /// folds to its argument, a term of the formula left as it is.
    fn record_array_fields(
        &self,
        term: TermId,
        value: TermId,
        sort: SortId,
        decls: &FxHashMap<SortId, DeclInfo>,
        model: &mut Model,
        manager: &mut TermManager,
    ) {
        if model.get(term) != Some(value) {
            return;
        }
        let Some(TermKind::DtConstructor { constructor, args }) =
            manager.get(value).map(|d| d.kind.clone())
        else {
            return;
        };
        let Some(decl) = decls.get(&sort) else {
            return;
        };
        let name = manager.resolve_str(constructor).to_string();
        let Some(ctor) = decl.constructors.iter().find(|c| c.name == name) else {
            return;
        };
        let fields: Vec<(String, SortId)> = ctor
            .fields
            .iter()
            .map(|f| (f.selector.clone(), f.sort))
            .collect();
        for ((selector, field_sort), arg) in fields.into_iter().zip(args.iter().copied()) {
            if !is_array_sorted_sort(manager, field_sort) || !is_array_model_value(arg, manager) {
                continue;
            }
            let read = manager.mk_dt_selector(&selector, term, field_sort);
            if manager
                .get(read)
                .is_some_and(|d| matches!(d.kind, TermKind::DtSelector { .. }))
            {
                model.set(read, arg);
            }
            // The read's named class members – a declared array (the shared
            // base a literal was built over) or another field read – are the
            // same array: they print and evaluate as this value, where the
            // class printer, which does not carry points across a cycle of
            // `store`s, would print another.
            for member in self.euf_class_terms(read) {
                if manager.get(member).is_some_and(|d| {
                    d.sort == field_sort
                        && matches!(d.kind, TermKind::Var(_) | TermKind::DtSelector { .. })
                }) {
                    model.set(member, arg);
                }
            }
        }
    }

    fn record_dt_value(term: TermId, value: TermId, model: &mut Model) {
        if model.get(term).is_none() {
            model.set(term, value);
        }
    }

    /// Build the constructor value of the datatype term `term`, or `None` when
    /// it cannot be determined (unknown sort, contradictory testers, or an
    /// ill-founded blind regress – see below).
    ///
    /// `None` is always safe: the term simply keeps no model entry and
    /// `(get-model)` falls back to the sort default, exactly as before this pass
    /// existed.
    ///
    /// # Iterative driver and termination
    ///
    /// The walk runs on an explicit heap stack of [`DtBuildFrame`]s, so a value
    /// of any depth the search actually committed to is reconstructed *in
    /// full*.  (A previous version cut the walk at a fixed depth and silently
    /// substituted sort defaults past the bound – a printed model that need not
    /// satisfy the constraints.)  Termination no longer relies on a depth cap;
    /// it is structural:
    ///
    /// * *Literal* steps descend into the arguments of an existing constructor
    ///   application – strictly smaller terms.
    /// * *Informed* steps (at least one tester literal of the term is decided,
    ///   or the term already has a memoised value) each consume a distinct
    ///   entry of the finite model, and the accessor terms along one path are
    ///   pairwise distinct, so a path holds finitely many of them.
    /// * *Blind* steps (no tester decided; the choice is the pure sort-default
    ///   fallback) are deterministic per sort.  Along a run of consecutive
    ///   blind steps that has left every *informative spine* (see
    ///   [`Solver::informative_spines`]), a repeated sort proves the
    ///   deterministic expansion would repeat forever – an ill-founded regress
    ///   with no ground value, reported honestly as `None`, never as a
    ///   fabricated value.  Off-spine blind runs are therefore bounded by the
    ///   number of distinct datatype sorts, and on-spine blind steps by the
    ///   total spine length.
    fn reconstruct_dt_value(
        &self,
        term: TermId,
        sort: SortId,
        decls: &FxHashMap<SortId, DeclInfo>,
        model: &mut Model,
        manager: &mut TermManager,
    ) -> Option<TermId> {
        let spines = self.informative_spines(model, manager);
        let mut frames: Vec<DtBuildFrame> = Vec::new();
        let mut step = DtStep::Enter {
            term,
            sort,
            blind: SmallVec::new(),
        };
        loop {
            step = match step {
                DtStep::Enter { term, sort, blind } => {
                    match self.open_dt_value(term, sort, blind, decls, &spines, model, manager) {
                        DtOpened::Done(value) => DtStep::Deliver(value),
                        DtOpened::Build(frame) => {
                            self.resume_build(frame, None, &mut frames, decls, model, manager)
                        }
                    }
                }
                DtStep::Deliver(value) => match frames.pop() {
                    None => return value,
                    Some(frame) => {
                        self.resume_build(frame, Some(value), &mut frames, decls, model, manager)
                    }
                },
            };
        }
    }

    /// Every term from which a chain of selector applications can still reach
    /// *informative* model data: a decided tester literal, or a datatype term
    /// with a memoised value.
    ///
    /// For each such target the whole selector spine (the target, its selector
    /// argument, that argument's argument, …) is included: a term is on a
    /// spine exactly when some selector chain from it reaches a target, and a
    /// selector child of an off-spine term is provably off-spine too.  The
    /// blind-regress detection in [`Solver::reconstruct_dt_value`] may
    /// therefore only fire off-spine, where no decided fact can ever be
    /// reached and the default expansion really is deterministic.
    fn informative_spines(&self, model: &Model, manager: &TermManager) -> FxHashSet<TermId> {
        let mut spines: FxHashSet<TermId> = FxHashSet::default();
        for (&key, &value) in model.assignments() {
            let Some(node) = manager.get(key) else {
                continue;
            };
            let root = match &node.kind {
                // A decided tester literal: informative about its argument.
                TermKind::DtTester { arg, .. } => *arg,
                // A datatype term with a memoised concrete value.
                _ if manager.sorts.is_datatype(node.sort) && is_value_term(value, manager) => key,
                _ => continue,
            };
            let mut cursor = root;
            loop {
                if !spines.insert(cursor) {
                    break;
                }
                match manager.get(cursor).map(|node| &node.kind) {
                    Some(TermKind::DtSelector { arg, .. }) => cursor = *arg,
                    _ => break,
                }
            }
        }
        spines
    }

    /// Open one datatype term of the reconstruction: either its value is
    /// already decided on the spot, or a constructor application must be
    /// assembled from its fields.
    fn open_dt_value(
        &self,
        term: TermId,
        sort: SortId,
        blind: SmallVec<[SortId; 4]>,
        decls: &FxHashMap<SortId, DeclInfo>,
        spines: &FxHashSet<TermId>,
        model: &mut Model,
        manager: &mut TermManager,
    ) -> DtOpened {
        // Memoised from an earlier reconstruction that walked through this term
        // as a field; also what makes `(get-value ((tail l)))` answer the same
        // sub-value `(get-model)` printed inside `l`.
        if let Some(value) = model.get(term)
            && is_value_term(value, manager)
        {
            return DtOpened::Done(Some(value));
        }
        let Some(decl) = decls.get(&sort) else {
            return DtOpened::Done(None);
        };

        // A literal constructor application is its own value – but its
        // arguments need not be (`(cons (head l) nil)`), so rebuild them.
        // Arguments are strictly smaller existing terms, so the blind-run
        // tracking restarts below them.
        if let Some(TermKind::DtConstructor { constructor, args }) =
            manager.get(term).map(|node| node.kind.clone())
        {
            let name = manager.resolve_str(constructor).to_string();
            let Some(index) = decl.constructors.iter().position(|c| c.name == name) else {
                return DtOpened::Done(None);
            };
            if decl.constructors[index].fields.len() != args.len() {
                // Built against a different declaration than the one in scope.
                return DtOpened::Done(None);
            }
            return DtOpened::Build(DtBuildFrame {
                sort,
                index,
                sources: args.to_vec(),
                position: 0,
                args: Vec::with_capacity(args.len()),
                child_blind: SmallVec::new(),
            });
        }

        let Some((index, informed)) = self.decided_constructor(term, decl, &*model, manager) else {
            return DtOpened::Done(None);
        };
        let child_blind = if informed || spines.contains(&term) {
            // A decided tester consumes a model entry, and a spine term makes
            // progress towards one; either way the run of pure-default steps
            // is broken, so the tracking restarts.
            SmallVec::new()
        } else {
            // Pure sort-default fallback with no reachable fact below: the
            // expansion of `sort` is deterministic, so a repeat proves an
            // infinite regress.  `None` is the honest answer – inventing a
            // value here is exactly what this reconstruction exists to avoid.
            if blind.contains(&sort) {
                return DtOpened::Done(None);
            }
            let mut extended = blind;
            extended.push(sort);
            extended
        };
        // The accessor terms are what the reconstruction axiom
        // `is_Ci(t) ⇒ t = Ci(sel_i1(t), …)` relates to `term`, so reading their
        // values reads the very fields the search committed to.
        let accessors: Vec<TermId> = decl.constructors[index]
            .fields
            .iter()
            .map(|field| (field.selector.clone(), field.sort))
            .collect::<Vec<_>>()
            .into_iter()
            .map(|(selector, field_sort)| manager.mk_dt_selector(&selector, term, field_sort))
            .collect();
        DtOpened::Build(DtBuildFrame {
            sort,
            index,
            sources: accessors,
            position: 0,
            args: Vec::new(),
            child_blind,
        })
    }

    /// Advance one pending constructor application: fold an incoming datatype
    /// field value (when resuming), fill scalar fields inline, and either
    /// request the next datatype field or deliver the finished value.
    ///
    /// Field semantics are identical to the recursive version: a field whose
    /// value cannot be determined falls back to [`ground_default_term`] – a
    /// legitimate witness for an unconstrained field – and only when that
    /// fails too does the whole application fail.
    fn resume_build(
        &self,
        mut frame: DtBuildFrame,
        incoming: Option<Option<TermId>>,
        frames: &mut Vec<DtBuildFrame>,
        decls: &FxHashMap<SortId, DeclInfo>,
        model: &mut Model,
        manager: &mut TermManager,
    ) -> DtStep {
        let Some(decl) = decls.get(&frame.sort) else {
            // The declaration was present when the frame was opened; treat a
            // vanished one as an honest failure rather than inventing a value.
            return DtStep::Deliver(None);
        };
        let fields: Vec<(SortId, bool)> = decl.constructors[frame.index]
            .fields
            .iter()
            .map(|field| (field.sort, field.is_datatype))
            .collect();

        if let Some(field_value) = incoming {
            // The datatype field at `frame.position` finished.
            let Some((field_sort, _)) = fields.get(frame.position).copied() else {
                return DtStep::Deliver(None);
            };
            let Some(&source) = frame.sources.get(frame.position) else {
                return DtStep::Deliver(None);
            };
            let value = match field_value {
                Some(value) => value,
                // A field the formula never constrains may take *any* value of
                // its sort: the sort default is a legitimate witness there,
                // not a guess.
                None => match ground_default_term(manager, field_sort) {
                    Some(value) => value,
                    None => return DtStep::Deliver(None),
                },
            };
            // The accessor now has a witness of its own; publish it so a
            // `(get-value ((tail l)))` sees the same sub-value that
            // `(get-model)` printed inside `l`.
            Self::record_dt_value(source, value, model);
            frame.args.push(value);
            frame.position += 1;
        }

        while let Some(&(field_sort, is_datatype)) = fields.get(frame.position) {
            let Some(&source) = frame.sources.get(frame.position) else {
                return DtStep::Deliver(None);
            };
            if is_datatype {
                let blind = frame.child_blind.clone();
                frames.push(frame);
                return DtStep::Enter {
                    term: source,
                    sort: field_sort,
                    blind,
                };
            }
            // An array-sorted field is resolved to an array *value* on its
            // own path: the generic reading returns a model entry unchecked,
            // and an array's entry may be an alias to a read of the very
            // datatype term being built – `(mk (sf q))` for `q = (mk b)`
            // with `b -> (sf q)` – a value that refers to itself and that no
            // reader can take a `select` through (issue #187).
            let resolved = if is_array_sorted_sort(manager, field_sort) {
                self.array_field_value(source, field_sort, &*model, manager)
            } else {
                self.scalar_value(source, field_sort, &*model, manager)
            };
            let value = match resolved {
                Some(value) => value,
                None => match ground_default_term(manager, field_sort) {
                    Some(value) => value,
                    None => return DtStep::Deliver(None),
                },
            };
            frame.args.push(value);
            frame.position += 1;
        }

        let name = decl.constructors[frame.index].name.clone();
        let value = manager.mk_dt_constructor(&name, frame.args, frame.sort);
        DtStep::Deliver(Some(value))
    }

    /// The constructor index the search decided for the opaque datatype term
    /// `term`, or a deterministic choice when it decided none, plus whether the
    /// decision was *informed* – whether any tester literal of `term` (true
    /// *or* false) was decided at all, as opposed to the pure sort-default
    /// fallback.
    ///
    /// Returns `None` only when every constructor is ruled out, which the
    /// exhaustiveness axiom makes impossible for an axiomatised term; refusing
    /// to invent a value there keeps a genuinely broken assignment out of the
    /// printed model.
    fn decided_constructor(
        &self,
        term: TermId,
        decl: &DeclInfo,
        model: &Model,
        manager: &mut TermManager,
    ) -> Option<(usize, bool)> {
        let names: Vec<String> = decl
            .constructors
            .iter()
            .map(|constructor| constructor.name.clone())
            .collect();
        let mut ruled_out = vec![false; names.len()];
        let mut informed = false;
        for (index, name) in names.iter().enumerate() {
            let tester = manager.mk_dt_tester(name, term);
            // Tester polarity comes from the SAT core's final assignment –
            // the trail – with the atom's model entry as a fallback, the same
            // source-of-truth rule `decided_dt_equalities` follows: whether
            // `build_model` happened to record a Boolean entry for the atom
            // is an artifact of the search trajectory (one the numeric
            // trichotomy riding on the encoder's `Eq` atom can change without
            // changing the commitment), while the committed assignment is
            // the fact the reconstruction is supposed to read.
            let decided = self
                .atoms
                .term_to_var
                .get(&tester)
                .and_then(|&var| match self.sat.model_value(var) {
                    nixie_sat::LBool::True => Some(true),
                    nixie_sat::LBool::False => Some(false),
                    _ => None,
                })
                .or_else(|| {
                    model
                        .get(tester)
                        .and_then(|value| bool_value(value, manager))
                });
            match decided {
                // Mutual exclusivity makes at most one tester true.
                Some(true) => return Some((index, true)),
                Some(false) => {
                    ruled_out[index] = true;
                    informed = true;
                }
                None => {}
            }
        }
        // No tester decided true: any constructor the search did not rule out
        // is a legitimate value.  Prefer one with no datatype-sorted field so
        // the reconstruction bottoms out immediately (`nil` over `cons`); this
        // is the same choice `ground_default_term` makes, so an unconstrained
        // datatype term reads the same whether it was axiomatised or not.
        base_constructor(decl, |index| !ruled_out[index])
            .or_else(|| (0..names.len()).find(|&index| !ruled_out[index]))
            .map(|index| (index, informed))
    }

    /// `term` with every datatype term it applies a selector to replaced by
    /// that term's value where the model already holds one (a constructor
    /// application), and the selectors folded over it; `None` when nothing
    /// was replaced.
    fn read_through_dt_values(
        term: TermId,
        model: &Model,
        manager: &mut TermManager,
    ) -> Option<TermId> {
        /// A field term is a term of the formula; past this many sub-terms it
        /// is not worth a walk.
        const BUDGET: usize = 4096;
        let mut seen: FxHashSet<TermId> = FxHashSet::default();
        let mut stack = vec![term];
        let mut children: Vec<TermId> = Vec::new();
        let mut subst: FxHashMap<TermId, TermId> = FxHashMap::default();
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            if seen.len() > BUDGET {
                return None;
            }
            let Some(node) = manager.get(t) else {
                continue;
            };
            if let TermKind::DtSelector { arg, .. } = node.kind
                && let Some(value) = model.get(arg)
                && value != arg
                && manager
                    .get(value)
                    .is_some_and(|d| matches!(d.kind, TermKind::DtConstructor { .. }))
            {
                subst.insert(arg, value);
                continue;
            }
            children.clear();
            super::term_walk::collect_structural_children(&node.kind, &mut children);
            stack.extend(children.iter().copied());
        }
        if subst.is_empty() {
            return None;
        }
        let replaced = manager.substitute(term, &subst);
        let folded = manager.fold_constructor_accessors(replaced);
        (folded != term).then_some(folded)
    }

    /// `term` with every arithmetic leaf replaced by its value: the model's
    /// entry when it has one, else the arithmetic solver's exact value; `None`
    /// when nothing was replaced.
    fn read_through_arith_leaves(
        &self,
        term: TermId,
        model: &Model,
        manager: &mut TermManager,
    ) -> Option<TermId> {
        const BUDGET: usize = 4096;
        let mut seen: FxHashSet<TermId> = FxHashSet::default();
        let mut stack = vec![term];
        let mut children: Vec<TermId> = Vec::new();
        let mut subst: FxHashMap<TermId, TermId> = FxHashMap::default();
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            if seen.len() > BUDGET {
                return None;
            }
            let Some(node) = manager.get(t) else {
                continue;
            };
            let numeric =
                node.sort == manager.sorts.int_sort || node.sort == manager.sorts.real_sort;
            let leaf = matches!(
                node.kind,
                TermKind::Var(_)
                    | TermKind::Apply { .. }
                    | TermKind::DtSelector { .. }
                    | TermKind::Select(..)
            );
            if numeric && leaf {
                // A leaf the model already values is read at that value: the
                // interpretation evaluator reads a field access `(f a)` only
                // through `a`'s datatype value, which may not be built yet, and
                // never through `(f a)`'s own entry – so `(+ (f a) 1)`, an
                // argument of a constructor literal rebuilt before `a`, read
                // nothing and its field fell to the sort default (issue #191).
                if let Some(value) = model.get(t)
                    && is_value_term(value, manager)
                    && manager.get(value).is_some_and(|v| v.sort == node.sort)
                {
                    if value != t {
                        subst.insert(t, value);
                    }
                } else if model.get(t).is_none()
                    && let Some(value) = self.arith.value_exact(t)
                {
                    let replacement = if node.sort == manager.sorts.int_sort {
                        if !value.is_integer() {
                            return None;
                        }
                        manager.mk_int(value.to_integer())
                    } else {
                        let n = manager.mk_int(value.numer().clone());
                        let d = manager.mk_int(value.denom().clone());
                        manager.mk_rdiv(n, d)
                    };
                    subst.insert(t, replacement);
                }
                continue;
            }
            children.clear();
            super::term_walk::collect_structural_children(&node.kind, &mut children);
            stack.extend(children.iter().copied());
        }
        if subst.is_empty() {
            return None;
        }
        Some(manager.substitute(term, &subst))
    }

    /// The value of an ARRAY-sorted constructor field: a closed array value
    /// – a `store` chain over a constant array, every index and element a
    /// value – or `None` when none can be read (the caller then takes the
    /// sort's default, as for any field the model leaves open).
    ///
    /// Issue #187: a sequence is the datatype `(off, len, fun)` with `fun` an
    /// array, and `q = (mk 0 0 b)` over a free array `b` committed the
    /// injectivity equality `b = (sf q)`, which the model records as the
    /// alias `b -> (sf q)`. The generic field reading returned that entry
    /// as it stood, so `q`'s value was `(mk 0 0 (sf q))`: a term about
    /// itself, which the printed-model check could not read back (the
    /// verdict became `unknown`) and the TLA+ trace decoder could not take a
    /// `select` through ("an integer the model did not decide"). z3 answers
    /// `sat` with a model at once.
    ///
    /// The field is read from its congruence class instead: a member's
    /// model entry that is already an array value (one
    /// `array_completion_certify` installed), or else the standard array
    /// model of the class – see [`Self::array_value_of_class`]. The datatype
    /// values are built one at a time, and a class's `store` indices may read
    /// values not built yet, so [`Self::refine_array_fields`] reads every
    /// array field again once all are built, and
    /// [`Self::record_array_fields`] then gives the class's named members
    /// the same value, so the printer and the evaluator read one array.
    fn array_field_value(
        &self,
        source: TermId,
        sort: SortId,
        model: &Model,
        manager: &mut TermManager,
    ) -> Option<TermId> {
        let mut visiting: FxHashSet<TermId> = FxHashSet::default();
        self.array_value_of(source, sort, model, manager, &mut visiting, 0)
    }

    fn array_value_of(
        &self,
        term: TermId,
        sort: SortId,
        model: &Model,
        manager: &mut TermManager,
        visiting: &mut FxHashSet<TermId>,
        depth: u32,
    ) -> Option<TermId> {
        nixie_core::stack_guard!(None);
        /// Arrays of arrays nest as deep as the declared sorts; past this the
        /// field is left to the caller's default.
        const MAX_DEPTH: u32 = 32;
        if depth > MAX_DEPTH {
            return None;
        }
        if is_array_model_value(term, manager) {
            return Some(term);
        }
        if !visiting.insert(term) {
            return None;
        }
        let found = self.array_value_of_class(term, sort, model, manager, visiting, depth);
        visiting.remove(&term);
        found
    }

    fn array_value_of_class(
        &self,
        term: TermId,
        sort: SortId,
        model: &Model,
        manager: &mut TermManager,
        visiting: &mut FxHashSet<TermId>,
        depth: u32,
    ) -> Option<TermId> {
        nixie_core::stack_guard!(None);
        /// Rounds of point propagation; each round moves at least one point
        /// or ends the loop, so this bounds a pathological component only.
        const MAX_ROUNDS: usize = 256;
        let key = |t: TermId| -> u64 {
            match self.euf_class_representative(t) {
                Some(rep) => (1u64 << 32) | u64::from(rep),
                None => u64::from(t.0),
            }
        };
        // (1) A member whose entry is already an array value – one
        // `array_completion_certify` installed after certifying it.
        let mut members = self.euf_class_terms(term);
        if !members.contains(&term) {
            members.push(term);
        }
        members.sort_unstable();
        for &m in &members {
            if let Some(value) = model.get(m)
                && is_array_model_value(value, manager)
                && manager.get(m).is_some_and(|d| d.sort == sort)
            {
                return Some(value);
            }
        }
        // (2) The standard array model: the classes `store` links to this
        // one, each with the points its `store`s write and its `select`s
        // read, and every point carried across `C = store(X, i, v)` at every
        // index but `i`, both ways, to a fixpoint. A committed cycle –
        // `b = store(store(b, 1, 5), 2, 5)`, which the search may decide for
        // a sequence's shared base – is then `b[1] = 5 /\ b[2] = 5`, not a
        // value read off one member.
        let (domain, range) = array_domain_range(manager, sort)?;
        let interned = self.euf_interned_terms();
        let mut stores: Vec<(u64, u64, TermId, TermId)> = Vec::new();
        let mut selects: Vec<(TermId, TermId, TermId)> = Vec::new();
        for &t in &interned {
            match manager.get(t).map(|d| (d.sort, d.kind.clone())) {
                Some((s, TermKind::Store(base, index, element))) if s == sort => {
                    stores.push((key(t), key(base), index, element));
                }
                Some((_, TermKind::Select(array, index)))
                    if manager.get(array).is_some_and(|d| d.sort == sort) =>
                {
                    selects.push((t, array, index));
                }
                _ => {}
            }
        }
        let mut component: FxHashSet<u64> = FxHashSet::default();
        component.insert(key(term));
        loop {
            let before = component.len();
            for &(written, base, _, _) in &stores {
                if component.contains(&written) || component.contains(&base) {
                    component.insert(written);
                    component.insert(base);
                }
            }
            if component.len() == before {
                break;
            }
        }
        let mut points: FxHashMap<u64, Vec<(TermId, TermId)>> = FxHashMap::default();
        let add = |points: &mut FxHashMap<u64, Vec<(TermId, TermId)>>,
                   class: u64,
                   index: TermId,
                   value: TermId|
         -> Option<bool> {
            let list = points.entry(class).or_default();
            match list.iter().find(|(i, _)| *i == index) {
                // One class, one index, two elements: not one array.
                Some((_, v)) if *v != value => None,
                Some(_) => Some(false),
                None => {
                    list.push((index, value));
                    Some(true)
                }
            }
        };
        let mut edges: Vec<(u64, u64, TermId)> = Vec::new();
        for &(written, base, index, element) in &stores {
            if !component.contains(&written) {
                continue;
            }
            // A `store` whose index or element has no value yet contributes
            // nothing: a point the chain then lacks is a model the
            // publication check refuses (`unknown`), never a wrong `sat`,
            // while failing the whole field would leave the datatype term
            // with no value at all.
            let Some(index) = self.element_value(index, domain, model, manager, visiting, depth)
            else {
                continue;
            };
            let Some(element) = self.element_value(element, range, model, manager, visiting, depth)
            else {
                continue;
            };
            add(&mut points, written, index, element)?;
            edges.push((written, base, index));
        }
        for &(read, array, index) in &selects {
            let class = key(array);
            if !component.contains(&class) {
                continue;
            }
            let Some(index) = self.element_value(index, domain, model, manager, visiting, depth)
            else {
                continue;
            };
            let Some(element) = self.element_value(read, range, model, manager, visiting, depth)
            else {
                continue;
            };
            add(&mut points, class, index, element)?;
        }
        for _ in 0..MAX_ROUNDS {
            let mut moved = false;
            for &(written, base, at) in &edges {
                for (from, to) in [(base, written), (written, base)] {
                    let carried: Vec<(TermId, TermId)> = points
                        .get(&from)
                        .map(|list| list.iter().copied().filter(|(i, _)| *i != at).collect())
                        .unwrap_or_default();
                    for (index, value) in carried {
                        moved |= add(&mut points, to, index, value)?;
                    }
                }
            }
            if !moved {
                break;
            }
        }
        let default = ground_default_term(manager, range)?;
        let mut chain = super::array_completion_certify::const_array(sort, default, manager);
        let mut own = points.remove(&key(term)).unwrap_or_default();
        own.sort_unstable();
        for (index, value) in own {
            chain = manager.mk_store(chain, index, value);
        }
        Some(chain)
    }

    /// An index or an element of an array value: a value term as it stands,
    /// an array by [`Self::array_value_of`], anything else by the field
    /// reading every scalar field takes – and only when that is a value.
    fn element_value(
        &self,
        term: TermId,
        sort: SortId,
        model: &Model,
        manager: &mut TermManager,
        visiting: &mut FxHashSet<TermId>,
        depth: u32,
    ) -> Option<TermId> {
        nixie_core::stack_guard!(None);
        if is_closed_value(term, manager) {
            return Some(term);
        }
        if is_array_sorted_sort(manager, sort) {
            return self.array_value_of(term, sort, model, manager, visiting, depth + 1);
        }
        let value = self
            .scalar_value(term, sort, model, manager)
            .or_else(|| model.get(term))?;
        is_closed_value(value, manager).then_some(value)
    }

    /// The model value of a non-datatype field, taken from the same theory that
    /// owns it in [`Solver::build_model`], or `None` when nothing constrains it.
    /// The model value of a non-datatype field, taken from the same theory that
    /// owns it in [`Solver::build_model`], or `None` when nothing constrains it.
    fn scalar_value(
        &self,
        term: TermId,
        sort: SortId,
        model: &Model,
        manager: &mut TermManager,
    ) -> Option<TermId> {
        // A literal argument of a constructor application written out in the
        // formula (`(cons 1 nil)`) is already its own value; nothing else may
        // override it.
        if is_value_term(term, manager) {
            return Some(term);
        }
        // Compound fields have no tableau column of their own. Recompute
        // from candidate leaves before considering a cached compound entry;
        // this also keeps wide Real/BV values exact and typed.
        if let Some(value) = self.model_value_in(term, model, manager)
            && manager.get(value).is_some_and(|node| node.sort == sort)
        {
            return Some(value);
        }
        // A field term that reads a datatype term whose value is already
        // built is read through that value (issue #187): `(+ (sl q0) 1)`, an
        // argument of the literal `q1` is equal to, where `q0 = (mk 0 0 b)` was
        // rebuilt first. The accessor `(sl q0)` need not have a model entry of
        // its own, and without one the field fell to the sort default – a
        // value the assertion `q1 = (mk … (+ (sl q0) 1) …)` reads false.
        if let Some(read) = Self::read_through_dt_values(term, model, manager)
            && let Some(value) = self.model_value_in(read, model, manager)
            && manager.get(value).is_some_and(|node| node.sort == sort)
        {
            return Some(value);
        }
        // ...and a compound arithmetic term whose leaves the arithmetic
        // solver values but the model does not record yet – `(sl q0)` before
        // `q0` is rebuilt – is read with those leaves, so a value does not
        // depend on the order the datatype terms are rebuilt in (issue #187:
        // the index of a `store` in a sequence's array class).
        if (sort == manager.sorts.int_sort || sort == manager.sorts.real_sort)
            && let Some(read) = self.read_through_arith_leaves(term, model, manager)
            && let Some(value) = self.model_value_in(read, model, manager)
            && manager.get(value).is_some_and(|node| node.sort == sort)
        {
            return Some(value);
        }
        // A direct entry already went through the theory-ownership rules above
        // (Boolean atoms from the SAT assignment, arithmetic from the tableau,
        // bit-vectors from the bit-blaster, strings from the ground solver).
        if let Some(value) = model.get(term)
            && is_value_term(value, manager)
        {
            if manager.get(value).is_some_and(|node| node.sort == sort) {
                return Some(value);
            }
            if sort == manager.sorts.int_sort || sort == manager.sorts.real_sort {
                let number = super::array_completion_certify::evaluate_closed_value_pure(
                    self, value, manager,
                )?
                .to_big()?;
                if sort == manager.sorts.int_sort {
                    return number
                        .is_integer()
                        .then(|| manager.mk_int(number.to_integer()));
                }
                let numerator = manager.mk_int(number.numer().clone());
                let denominator = manager.mk_int(number.denom().clone());
                return Some(manager.mk_rdiv(numerator, denominator));
            }
            return None;
        }
        // An accessor introduced by the reconstruction axiom may carry a theory
        // value without ever having been registered for model extraction.
        if sort == manager.sorts.int_sort {
            let value = self.arith.value_exact(term)?;
            return value
                .is_integer()
                .then(|| manager.mk_int(value.to_integer()));
        }
        if sort == manager.sorts.real_sort {
            let value = self.arith.value_exact(term)?;
            let numerator = manager.mk_int(value.numer().clone());
            let denominator = manager.mk_int(value.denom().clone());
            return Some(manager.mk_rdiv(numerator, denominator));
        }
        let width = manager
            .sorts
            .get(sort)
            .and_then(nixie_core::sort::Sort::bitvec_width);
        if let Some(width) = width {
            // Full-width witness: `get_value` is `None` above 64 bits, which
            // would report the field as unconstrained and let the datatype
            // reconstruction fill it with a sort default instead.
            let value = self.bv.get_value_big(term)?;
            let wrapped =
                nixie_core::ast::bv_wrap_unsigned(&num_bigint::BigInt::from(value), width);
            return Some(manager.mk_bitvec(wrapped, width));
        }
        None
    }

    /// Decide whether the `BvSolver`'s bit-blasted model is authoritative for
    /// BV terms in the current problem.
    ///
    /// It is authoritative when the problem contains genuine BV *structure* –
    /// any BV arithmetic/bitwise/shift/concat/extract operation – or any BV
    /// (dis)equality or comparison constraint.  All of those paths bit-blast
    /// their operands with constant bits pinned to concrete values, so
    /// `BvSolver::get_value` is a faithful witness.
    ///
    /// Comparisons count because `TheoryManager::process_constraint` now
    /// bit-blasts their operands through `encode_bv_term_recursive` (pinning
    /// `BitVecConst` bits) instead of allocating free bits via `new_bv`.  While
    /// they were unpinned the BV model was arbitrary for a comparison-only
    /// problem and the linear relaxation had to be trusted instead – but that
    /// relaxation carries no `0 <= x < 2^width` bound and, for signed
    /// comparisons, is deliberately never populated at all, so it produced
    /// values that violate the very atom that made the query SAT (`x = 0` for
    /// `(bvsle x #b10000000)`).
    fn bv_solver_is_authoritative(&self, manager: &TermManager) -> bool {
        // Any structural BV operation implies real bit-blasting.
        for &term in &self.bv_route.bv_terms {
            if let Some(t) = manager.get(term)
                && Self::is_structural_bv_op(&t.kind)
            {
                return true;
            }
        }

        // Any BV (dis)equality or comparison also bit-blasts both operands with
        // pinned constants.  A disequality `a != b` is stored as an `Eq` atom
        // whose SAT variable is assigned false, so both cases surface as `Eq`;
        // `bvult`/`bvule`/`bvslt`/`bvsle` surface as `Lt`/`Le`.
        let is_bv = |tid: TermId| -> bool {
            manager
                .get(tid)
                .and_then(|t| manager.sorts.get(t.sort))
                .is_some_and(|s| s.is_bitvec())
        };
        for constraint in self.atoms.var_to_constraint.values() {
            let operands = match constraint {
                Constraint::Eq(lhs, rhs)
                | Constraint::Lt(lhs, rhs)
                | Constraint::Le(lhs, rhs)
                | Constraint::Gt(lhs, rhs)
                | Constraint::Ge(lhs, rhs) => (*lhs, *rhs),
                _ => continue,
            };
            if is_bv(operands.0) || is_bv(operands.1) {
                return true;
            }
        }

        false
    }

    /// Whether a `TermKind` is a structural BV operation (arithmetic, bitwise,
    /// shift, concat, or extract) – as opposed to a comparison, constant, or
    /// variable.  Structural ops are the ones the BV solver genuinely
    /// bit-blasts, making its model authoritative.
    fn is_structural_bv_op(kind: &TermKind) -> bool {
        matches!(
            kind,
            TermKind::BvNot(_)
                | TermKind::BvAnd(_, _)
                | TermKind::BvOr(_, _)
                | TermKind::BvXor(_, _)
                | TermKind::BvAdd(_, _)
                | TermKind::BvSub(_, _)
                | TermKind::BvMul(_, _)
                | TermKind::BvUdiv(_, _)
                | TermKind::BvSdiv(_, _)
                | TermKind::BvUrem(_, _)
                | TermKind::BvSrem(_, _)
                | TermKind::BvShl(_, _)
                | TermKind::BvLshr(_, _)
                | TermKind::BvAshr(_, _)
                | TermKind::BvConcat(_, _)
                | TermKind::BvExtract { .. }
        )
    }

    /// Canonical EUF congruence-class representative node for `term`.
    ///
    /// Returns `None` when the term was never interned into the congruence
    /// closure (it took part in no (dis)equality), so distinct such terms are
    /// treated as distinct.  Model output uses this to give uninterpreted-sort
    /// constants proven equal a *shared* abstract witness while keeping
    /// distinct constants distinct.
    pub(crate) fn euf_class_representative(&self, term: TermId) -> Option<u32> {
        let euf = self.model_euf();
        let node = euf.term_to_node(term)?;
        Some(euf.find_immutable(node))
    }

    /// Build unsat core for trivial conflicts (assertion of false)
    pub(super) fn build_unsat_core_trivial_false(&mut self) {
        if !self.outcome.produce_unsat_cores {
            self.outcome.unsat_core = None;
            return;
        }

        // Find all assertions that are trivially false
        let mut core = UnsatCore::new();

        for (i, &term) in self.asserted.assertions.iter().enumerate() {
            if term == TermId::new(1) {
                // This is a false assertion
                core.indices.push(i as u32);

                // Find the name if there is one
                if let Some(named) = self
                    .asserted
                    .named_assertions
                    .iter()
                    .find(|na| na.index == i as u32)
                    && let Some(ref name) = named.name
                {
                    core.names.push(name.clone());
                }
            }
        }

        if core.indices.is_empty() {
            // Preprocessing can derive false while the source assertion stays
            // quantified or compound. The empty set is not a core of that
            // source. Start from all original identities and let the existing
            // query-time minimizer replay source subsets.
            self.build_unsat_core();
            return;
        }
        self.outcome.unsat_core = Some(core);
    }

    /// Build the initial (conservative) unsat core after `check()` returned
    /// `Unsat`.
    ///
    /// This records every tracked assertion – a *valid* unsatisfiable set (a
    /// superset of any minimal core is still unsatisfiable), but not minimal on
    /// its own.  Minimization is deliberately left to query time: the SMT-LIB
    /// `(get-unsat-core)` path drives greedy deletion-based minimization via
    /// [`Solver::minimize_unsat_core`], which needs the `TermManager` to
    /// re-solve subsets (unavailable here).  Doing it eagerly for every `Unsat`
    /// solve – including the many that never issue `(get-unsat-core)` – would
    /// pay the re-solve cost unconditionally, so the split is intentional.
    ///
    /// True assumption-literal-based extraction (one selector per assertion,
    /// reading the SAT layer's failed-assumption set) would make this minimal
    /// without re-solving, but requires the encoder to gate each assertion
    /// behind a fresh selector variable – a larger change than this method.
    pub(super) fn build_unsat_core(&mut self) {
        if !self.outcome.produce_unsat_cores {
            self.outcome.unsat_core = None;
            return;
        }

        let mut core = UnsatCore::new();
        for na in &self.asserted.named_assertions {
            core.indices.push(na.index);
            if let Some(ref name) = na.name {
                core.names.push(name.clone());
            }
        }

        self.outcome.unsat_core = Some(core);
    }
}

/// One step of the iterative datatype reconstruction driver.
enum DtStep {
    /// Produce the value of the datatype term `term` of sort `sort`.  `blind`
    /// is the set of sorts expanded by consecutive off-spine pure-default
    /// steps on the current path (see [`Solver::reconstruct_dt_value`]).
    Enter {
        term: TermId,
        sort: SortId,
        blind: SmallVec<[SortId; 4]>,
    },
    /// A term finished with this value (`None` = honestly undeterminable);
    /// hand it to the innermost pending constructor application.
    Deliver(Option<TermId>),
}

/// What opening one datatype term produced: a decided value, or a constructor
/// application whose fields must be filled in first.
enum DtOpened {
    Done(Option<TermId>),
    Build(DtBuildFrame),
}

/// A pending constructor application of the iterative datatype
/// reconstruction: constructor `index` of the declaration of `sort`, applied
/// to the values of `sources` (the constructor's own arguments, or the
/// accessor terms standing for them).
struct DtBuildFrame {
    /// Sort of the value being built (also the key of its declaration).
    sort: SortId,
    /// Constructor index within that declaration.
    index: usize,
    /// Source terms the field values are read from.
    sources: Vec<TermId>,
    /// The field currently being produced (fields before it are in `args`).
    position: usize,
    /// Finished field values, in field order.
    args: Vec<TermId>,
    /// Blind-run sorts to hand to each datatype field.
    child_blind: SmallVec<[SortId; 4]>,
}

/// Whether `term` is a ground *value* term – something that can stand as a
/// model assignment on its own rather than an expression still to be evaluated.
fn is_value_term(term: TermId, manager: &TermManager) -> bool {
    manager.get(term).is_some_and(|node| {
        matches!(
            node.kind,
            TermKind::True
                | TermKind::False
                | TermKind::IntConst(_)
                | TermKind::RealConst(_)
                | TermKind::BitVecConst { .. }
                | TermKind::StringLit(_)
                | TermKind::FpLit { .. }
                | TermKind::FpPlusInfinity { .. }
                | TermKind::FpMinusInfinity { .. }
                | TermKind::FpPlusZero { .. }
                | TermKind::FpMinusZero { .. }
                | TermKind::FpNaN { .. }
                | TermKind::DtConstructor { .. }
        )
    })
}

/// Every sub-term occurring in `assertions`, quantifier bodies included.
///
/// Used as the "is this term pinned by the formula?" test: a term that occurs
/// nowhere in the assertions carries no user constraint, so a model completion
/// is free to give it any value of its sort.
fn assertion_subterms(assertions: &[TermId], manager: &TermManager) -> FxHashSet<TermId> {
    let mut seen: FxHashSet<TermId> = FxHashSet::default();
    let mut stack: Vec<TermId> = assertions.to_vec();
    let mut children: Vec<TermId> = Vec::new();
    while let Some(term) = stack.pop() {
        if !seen.insert(term) {
            continue;
        }
        let Some(node) = manager.get(term) else {
            continue;
        };
        children.clear();
        super::term_walk::collect_structural_children(&node.kind, &mut children);
        stack.extend(children.iter().copied());
    }
    seen
}

/// Every term reachable from `term` through decided-true equalities, `term`
/// included, in ascending term-id order.
fn equality_class(term: TermId, adjacency: &FxHashMap<TermId, Vec<TermId>>) -> Vec<TermId> {
    let mut seen: FxHashSet<TermId> = FxHashSet::default();
    let mut stack = vec![term];
    while let Some(next) = stack.pop() {
        if !seen.insert(next) {
            continue;
        }
        if let Some(neighbours) = adjacency.get(&next) {
            stack.extend(neighbours.iter().copied());
        }
    }
    let mut class: Vec<TermId> = seen.into_iter().collect();
    class.sort_unstable();
    class
}

/// The Boolean a model entry stands for, or `None` when the entry is not a
/// Boolean literal.
fn bool_value(term: TermId, manager: &TermManager) -> Option<bool> {
    match manager.get(term)?.kind {
        TermKind::True => Some(true),
        TermKind::False => Some(false),
        _ => None,
    }
}

/// Release build: the datatype model-validity net compiles away entirely.
#[cfg(not(debug_assertions))]
#[inline]
fn debug_verify_dt_model(_assertions: &[TermId], _model: &Model, _manager: &TermManager) {}

/// Debug-only model-validity net for the datatype reconstruction.
///
/// Substitutes the reconstructed values back into the original assertions and
/// evaluates their *datatype fragment* – testers and datatype equalities, under
/// the Boolean structure that connects them.  An assertion that comes out
/// definitively `false` means the printed model does not satisfy the formula,
/// which is precisely the defect this pass exists to remove: before it,
/// `((_ is cons) l) ∧ (= (head l) 7)` was answered `sat` with the witness
/// `l = nil`, and the tester evaluates to `false` under exactly that witness.
///
/// Deliberately three-valued and tolerant.  Anything outside the datatype
/// fragment – arithmetic, bit-vectors, uninterpreted applications, a term with
/// no reconstructed value – is *inconclusive*, and inconclusive poisons every
/// enclosing connective, so only a violation the reconstruction is genuinely
/// responsible for can fire.  A datatype equality follows the same asymmetry
/// [`Solver::eval_in_model`] uses for numbers: two *different* values falsify
/// it, but two identical values are not evidence that it holds, because the
/// theories below do not always separate the witnesses of terms they merely
/// proved distinct.  Compiles to nothing in release builds.
#[cfg(debug_assertions)]
fn debug_verify_dt_model(assertions: &[TermId], model: &Model, manager: &TermManager) {
    for &assertion in assertions {
        debug_assert!(
            dt_fragment_value(assertion, model, manager) != Some(false),
            "reconstructed datatype model falsifies an assertion: {}",
            nixie_core::smtlib::Printer::new(manager).print_term(assertion)
        );
    }
}

/// Three-valued evaluation of `term`'s datatype fragment under `model`;
/// `None` means inconclusive.  See [`debug_verify_dt_model`].
///
/// Iterative (explicit frame stack), so the net keeps working – instead of
/// overflowing the stack or silently going inconclusive past a depth cap – on
/// arbitrarily deep Boolean structure.  Short-circuiting matches the
/// recursive original: `and` stops at the first definite `false`, `or` at the
/// first definite `true`, while an inconclusive operand only taints the
/// result; `=>` evaluates both sides.
#[cfg(debug_assertions)]
fn dt_fragment_value(term: TermId, model: &Model, manager: &TermManager) -> Option<bool> {
    /// One pending connective of the three-valued walk.
    enum FragFrame {
        Not,
        And {
            args: SmallVec<[TermId; 4]>,
            next: usize,
            all_true: bool,
        },
        Or {
            args: SmallVec<[TermId; 4]>,
            next: usize,
            all_false: bool,
        },
        ImpliesLhs {
            rhs: TermId,
        },
        ImpliesRhs {
            lhs: Option<bool>,
        },
    }

    let mut frames: Vec<FragFrame> = Vec::new();
    let mut current = term;
    'open: loop {
        // Evaluate leaves; descend through connectives.
        let mut value: Option<bool> = loop {
            let Some(node) = manager.get(current) else {
                break None;
            };
            match &node.kind {
                TermKind::True => break Some(true),
                TermKind::False => break Some(false),
                TermKind::Not(arg) => {
                    frames.push(FragFrame::Not);
                    current = *arg;
                }
                TermKind::And(args) => match args.first() {
                    Some(&first) => {
                        frames.push(FragFrame::And {
                            args: args.clone(),
                            next: 1,
                            all_true: true,
                        });
                        current = first;
                    }
                    None => break Some(true),
                },
                TermKind::Or(args) => match args.first() {
                    Some(&first) => {
                        frames.push(FragFrame::Or {
                            args: args.clone(),
                            next: 1,
                            all_false: true,
                        });
                        current = first;
                    }
                    None => break Some(false),
                },
                TermKind::Implies(a, b) => {
                    frames.push(FragFrame::ImpliesLhs { rhs: *b });
                    current = *a;
                }
                // `is_C(t)` is decided by the constructor of `t`'s
                // reconstructed value.
                TermKind::DtTester { constructor, arg } => {
                    let expected = *constructor;
                    let arg = *arg;
                    break model
                        .get(arg)
                        .and_then(|value| match &manager.get(value)?.kind {
                            TermKind::DtConstructor {
                                constructor: actual,
                                ..
                            } => Some(*actual == expected),
                            _ => None,
                        });
                }
                // Datatype values are hash-consed ground trees, so structural
                // equality is term-id equality.  Only the *negative* direction
                // is evidence.
                TermKind::Eq(left, right)
                    if manager
                        .get(*left)
                        .is_some_and(|node| manager.sorts.is_datatype(node.sort)) =>
                {
                    let (left, right) = (*left, *right);
                    // Only when the datatype is *pure* – every constructor
                    // field itself datatype-sorted. A tuple over Int/Bool
                    // (the `(_ Tuple ...)` sort) has components this
                    // fragment does not own: its entries are constructor
                    // terms whose equality turns on arithmetic values, and
                    // comparing the entry terms directly reports a
                    // violation the arithmetic model does not have (found
                    // while landing relations: `(= (tuple x y) (tuple 3 4))`
                    // with `x = 3 ∧ y = 4` tripped this check).
                    let pure_datatype = manager
                        .get(left)
                        .and_then(|node| {
                            manager
                                .sorts
                                .datatype_name(node.sort)
                                .map(|n| n.to_string())
                        })
                        .and_then(|name| manager.sorts.get_datatype(&name))
                        .is_some_and(|def| {
                            def.constructors.iter().all(|ctor| {
                                ctor.selectors
                                    .iter()
                                    .all(|&(_, fs)| manager.sorts.is_datatype(fs))
                            })
                        });
                    if !pure_datatype {
                        break None;
                    }
                    break match (model.get(left), model.get(right)) {
                        (Some(left_value), Some(right_value)) => {
                            (left_value != right_value).then_some(false)
                        }
                        _ => None,
                    };
                }
                _ => break None,
            }
        };

        // Fold the finished operand into the pending connectives.
        loop {
            let Some(frame) = frames.pop() else {
                return value;
            };
            match frame {
                FragFrame::Not => value = value.map(|v| !v),
                FragFrame::And {
                    args,
                    next,
                    mut all_true,
                } => {
                    match value {
                        // Definite `false` decides the conjunction; the
                        // remaining operands are not evaluated.
                        Some(false) => {
                            value = Some(false);
                            continue;
                        }
                        Some(true) => {}
                        None => all_true = false,
                    }
                    if let Some(&child) = args.get(next) {
                        frames.push(FragFrame::And {
                            args,
                            next: next + 1,
                            all_true,
                        });
                        current = child;
                        continue 'open;
                    }
                    value = all_true.then_some(true);
                }
                FragFrame::Or {
                    args,
                    next,
                    mut all_false,
                } => {
                    match value {
                        Some(true) => {
                            value = Some(true);
                            continue;
                        }
                        Some(false) => {}
                        None => all_false = false,
                    }
                    if let Some(&child) = args.get(next) {
                        frames.push(FragFrame::Or {
                            args,
                            next: next + 1,
                            all_false,
                        });
                        current = child;
                        continue 'open;
                    }
                    value = all_false.then_some(false);
                }
                FragFrame::ImpliesLhs { rhs } => {
                    frames.push(FragFrame::ImpliesRhs { lhs: value });
                    current = rhs;
                    continue 'open;
                }
                FragFrame::ImpliesRhs { lhs } => {
                    value = match (lhs, value) {
                        (Some(false), _) | (_, Some(true)) => Some(true),
                        (Some(true), Some(false)) => Some(false),
                        _ => None,
                    };
                }
            }
        }
    }
}

/// The index of the constructor a *ground default* value of a datatype uses:
/// the first one, among those `allowed`, with no datatype-sorted field.
///
/// Preferring a field-free ("base") constructor is what makes a default
/// construction bottom out immediately – `nil` rather than `cons`, matching
/// what Z3 prints for an unconstrained list.  Shared between the solver's
/// reconstruction and `Context`'s sort defaults so both agree on which
/// constructor an underdetermined datatype value uses.
pub(super) fn base_constructor(
    decl: &super::dt_axioms::DeclInfo,
    allowed: impl Fn(usize) -> bool,
) -> Option<usize> {
    decl.constructors
        .iter()
        .enumerate()
        .position(|(index, c)| allowed(index) && !c.fields.iter().any(|field| field.is_datatype))
}

/// The index of the constructor a ground default value of the datatype `def`
/// uses, expressed directly over a [`nixie_core::sort::DataTypeDef`].
///
/// The same policy as [`base_constructor`] – first constructor with no
/// datatype-sorted field, else the first constructor – for callers that hold a
/// raw declaration rather than the solver's resolved [`DeclInfo`].  Keeping the
/// choice in one place is what lets `(get-model)` and `(get-value ..)` report
/// the same value for a datatype constant nothing constrains.
pub(crate) fn default_constructor_index(
    def: &nixie_core::sort::DataTypeDef,
    sorts: &nixie_core::sort::SortManager,
) -> Option<usize> {
    if def.constructors.is_empty() {
        return None;
    }
    def.constructors
        .iter()
        .position(|constructor| {
            !constructor
                .selectors
                .iter()
                .any(|&(_, field_sort)| sorts.is_datatype(field_sort))
        })
        .or(Some(0))
}

/// A ground value term of `sort`, or `None` for a sort with no constructible
/// ground witness (arrays, uninterpreted sorts, sort parameters, and datatypes
/// whose declaration is missing or not well-founded).
///
/// This is the single source of sort defaults for model completion: the
/// solver's datatype reconstruction uses it for an unconstrained field, and
/// [`crate::Context`]'s `default_value_term` delegates to it so a `(get-value
/// ..)` completion and a reconstructed field never disagree about what "the
/// default of this sort" is.
///
/// Runs on an explicit heap stack, so a deeply nested (but well-founded)
/// datatype family is built in full instead of being cut at an arbitrary
/// depth.  Termination is structural: the default expansion of a sort is a
/// pure function of the sort, so a sort recurring on the current expansion
/// path proves an ill-founded declaration (`(declare-datatype T ((c (f
/// T))))`) whose regress would never bottom out – reported honestly as
/// `None`.  A per-call memo keyed on the sort both bounds the work on
/// DAG-shaped declarations and reuses the (deterministic) result.
pub(crate) fn ground_default_term(manager: &mut TermManager, sort: SortId) -> Option<TermId> {
    /// A pending datatype default: constructor `index`'s remaining field
    /// sorts, with finished field values in `args`.
    struct DefaultFrame {
        sort: SortId,
        ctor_name: String,
        field_sorts: Vec<SortId>,
        position: usize,
        args: Vec<TermId>,
    }

    let mut memo: FxHashMap<SortId, Option<TermId>> = FxHashMap::default();
    // Sorts of the datatype defaults currently being assembled (the frames'
    // sorts, innermost last) – the cycle-detection path.
    let mut path: Vec<SortId> = Vec::new();
    let mut frames: Vec<DefaultFrame> = Vec::new();
    let mut current = sort;

    'open: loop {
        // Produce the default of `current`, or descend into a datatype.
        let mut value: Option<TermId> = loop {
            if let Some(&hit) = memo.get(&current) {
                break hit;
            }
            if path.contains(&current) {
                // The deterministic expansion of this sort re-expands itself:
                // an ill-founded declaration with no ground value at all.
                break None;
            }
            if current == manager.sorts.bool_sort {
                break Some(manager.mk_false());
            }
            if current == manager.sorts.int_sort {
                break Some(manager.mk_int(0));
            }
            if current == manager.sorts.real_sort {
                break Some(manager.mk_real(num_rational::Rational64::new(0, 1)));
            }
            let Some(kind) = manager.sorts.get(current).map(|s| s.kind.clone()) else {
                break None;
            };
            match kind {
                SortKind::Seq(_) => {
                    break manager
                        .mk_sequence(nixie_core::ast::sequence::SeqOp::Empty(current), &[])
                        .ok();
                }
                SortKind::String => break Some(manager.mk_string_lit("")),
                SortKind::BitVec(width) => {
                    break Some(manager.mk_bitvec(num_bigint::BigInt::from(0), width));
                }
                SortKind::FloatingPoint { eb, sb } => {
                    break Some(manager.mk_fp_plus_zero(eb, sb));
                }
                // The reserved five-element `RoundingMode` sort: its default
                // is IEEE 754's own default mode.  Unlike an uninterpreted
                // sort (which falls through to `None` below because no ground
                // witness can be minted) this one has five ground terms, so
                // `(get-value (m))` over an unconstrained rounding mode
                // completes to a real mode instead of echoing the constant.
                SortKind::RoundingMode => {
                    break Some(manager.mk_rounding_mode(nixie_core::ast::RoundingMode::RNE));
                }
                SortKind::Datatype(_) => {
                    let opened = (|| {
                        let name = manager.sorts.datatype_name(current)?.to_string();
                        let def = manager.sorts.get_datatype(&name)?;
                        let index = default_constructor_index(def, &manager.sorts)?;
                        let constructor = def.constructors.get(index)?;
                        let ctor_name = manager.sorts.resolve_spur(constructor.name).to_string();
                        let field_sorts: Vec<SortId> = constructor
                            .selectors
                            .iter()
                            .map(|&(_, field_sort)| field_sort)
                            .collect();
                        Some((ctor_name, field_sorts))
                    })();
                    let Some((ctor_name, field_sorts)) = opened else {
                        break None;
                    };
                    match field_sorts.first().copied() {
                        Some(first) => {
                            path.push(current);
                            frames.push(DefaultFrame {
                                sort: current,
                                ctor_name,
                                field_sorts,
                                position: 1,
                                args: Vec::new(),
                            });
                            current = first;
                        }
                        None => {
                            // Field-free constructor: the default is immediate.
                            break Some(manager.mk_dt_constructor(&ctor_name, Vec::new(), current));
                        }
                    }
                }
                _ => break None,
            }
        };

        // Fold the finished (or failed) field into the pending frames.
        loop {
            let Some(mut frame) = frames.pop() else {
                memo.insert(sort, value);
                return value;
            };
            let Some(field_value) = value else {
                // A field with no ground default: the whole constructor –
                // and with it this sort – has none either.
                path.pop();
                memo.insert(frame.sort, None);
                value = None;
                continue;
            };
            frame.args.push(field_value);
            if let Some(&next) = frame.field_sorts.get(frame.position) {
                frame.position += 1;
                frames.push(frame);
                current = next;
                continue 'open;
            }
            path.pop();
            let built = manager.mk_dt_constructor(&frame.ctor_name, frame.args, frame.sort);
            memo.insert(frame.sort, Some(built));
            value = Some(built);
        }
    }
}

/// Whether a term has an array sort.
fn is_array_sorted_sort(manager: &TermManager, sort: SortId) -> bool {
    matches!(
        manager.sorts.get(sort).map(|s| &s.kind),
        Some(nixie_core::SortKind::Array { .. })
    )
}

fn array_domain_range(manager: &TermManager, sort: SortId) -> Option<(SortId, SortId)> {
    match manager.sorts.get(sort).map(|s| &s.kind) {
        Some(nixie_core::SortKind::Array { domain, range }) => Some((*domain, *range)),
        _ => None,
    }
}

/// Whether `term` is a closed array value: a constant array over a value, or
/// a `store` chain over one whose every index and element is a value – an
/// element may itself be an array value, or any value term
/// ([`is_value_term`]: strings and constructor applications included, which
/// `array_completion_certify::is_array_value`'s scalar literals are not).
///
/// The wider of the two predicates: the model builder installs such a value
/// for a datatype field's named class members
/// ([`Solver::record_array_fields`]), and `(get-model)`/`(get-value)` in the
/// context print an installed entry by it
/// (`Context::is_installed_array_value`).
pub(crate) fn is_array_model_value(term: TermId, manager: &TermManager) -> bool {
    nixie_core::stack_guard!(false);
    let mut current = term;
    loop {
        let Some(data) = manager.get(current) else {
            return false;
        };
        match &data.kind {
            TermKind::Store(inner, index, element) => {
                if !is_closed_value(*index, manager) || !is_closed_value(*element, manager) {
                    return false;
                }
                current = *inner;
            }
            _ => {
                return super::array_axioms::const_array_default(current, manager)
                    .is_some_and(|default| is_closed_value(default, manager));
            }
        }
    }
}

/// Whether `term` is a value with nothing left to evaluate: a literal, an
/// array value, or a constructor application whose every argument is one.
/// [`is_value_term`] accepts any constructor application – the
/// reconstruction's frames rebuild the arguments of a literal it starts from
/// – but an array element `(rec (sel x))` would leave a reader of its field
/// with a term, not a value ("a string the model did not decide").
fn is_closed_value(term: TermId, manager: &TermManager) -> bool {
    nixie_core::stack_guard!(false);
    /// Values nest as deep as the declared sorts.
    const MAX_DEPTH: usize = 64;
    let mut stack = vec![(term, 0usize)];
    while let Some((t, depth)) = stack.pop() {
        if depth > MAX_DEPTH {
            return false;
        }
        let Some(data) = manager.get(t) else {
            return false;
        };
        match &data.kind {
            TermKind::DtConstructor { args, .. } => {
                stack.extend(args.iter().map(|a| (*a, depth + 1)));
            }
            TermKind::Store(..) | TermKind::Apply { .. } => {
                if !is_array_model_value(t, manager) {
                    return false;
                }
            }
            _ => {
                if !is_value_term(t, manager) {
                    return false;
                }
            }
        }
    }
    true
}

fn is_array_sorted(manager: &TermManager, t: TermId) -> bool {
    manager.get(t).is_some_and(|d| {
        matches!(
            manager.sorts.get(d.sort).map(|s| &s.kind),
            Some(nixie_core::SortKind::Array { .. })
        )
    })
}

/// Whether `needle` appears in the array structure of `haystack`.
///
/// Belt and braces. `Model::eval` reads an assignment and stops – it does not
/// descend into it – so a self-referential value cannot make it recurse, and
/// `select_in`'s walk is bounded anyway. This refuses to record one regardless,
/// because a model entry that says a term is built from itself is not a value.
///
/// Resolve array-sorted entries whose value is a plain name with an entry of
/// its own, so an alias `f -> g` prints as `g`'s ultimate value instead of a
/// bare name.
///
/// The alias-recording arm of the equality loop can only record what it sees
/// at the time: if `f = g` is visited before `g = (store …)`, `f` gets the raw
/// name `g`, and a consumer that prints the entry verbatim (`get-model`,
/// `get-value`) shows `f = ?` while `g` shows its chain – two different values
/// for names one committed-true equality pins as the same array. One bounded
/// fixpoint over the table resolves every such entry to the first non-name
/// value on its path (a cycle – a malformed model, since recording refuses
/// self-occurrence – leaves the entry untouched rather than spinning).
///
/// Scoped to ARRAY-sorted keys and values deliberately: uninterpreted-sort
/// entries map terms to class representatives whose *names* are the intended
/// value (`@uc` witnesses), and re-valuing those would rename witnesses for
/// no gain.
fn dereference_array_aliases(model: &mut Model, manager: &TermManager) {
    /// A malformed alias cycle longer than this is not a walk to follow.
    const MAX_HOPS: usize = 1_000_000;
    let array_sorted = |t: TermId| {
        manager.get(t).is_some_and(|d| {
            matches!(
                manager.sorts.get(d.sort).map(|s| &s.kind),
                Some(SortKind::Array { .. })
            )
        })
    };
    let entries: Vec<(TermId, TermId)> =
        model.assignments().iter().map(|(k, v)| (*k, *v)).collect();
    for (term, mut value) in entries {
        if !array_sorted(term) {
            continue;
        }
        for _ in 0..MAX_HOPS {
            let is_name = manager
                .get(value)
                .is_some_and(|d| matches!(d.kind, TermKind::Var(_)));
            if !is_name || !array_sorted(value) {
                break;
            }
            let Some(next) = model.get(value) else {
                break;
            };
            if next == value {
                break;
            }
            value = next;
        }
        if let Some(current) = model.get(term)
            && current != value
            // The dereferenced value may mention the entry's own key (the
            // self-referential alias shape): installing it would recreate
            // exactly the self-mention the recording pass declined, so the
            // raw name entry stands (its point readings still resolve –
            // `select_in` follows it one hop).
            && !occurs_in(manager, term, value)
        {
            model.set(term, value);
        }
    }
}

/// Walks only the ways an array term is formed, which is all that can be on
/// the right of an array equality; anything else is a leaf.
fn occurs_in(manager: &TermManager, needle: TermId, haystack: TermId) -> bool {
    /// Past this, assume it might occur. Declining to assign is always safe:
    /// the name keeps the value it had, which is none.
    const BUDGET: usize = 100_000;
    let mut seen: FxHashSet<TermId> = FxHashSet::default();
    let mut stack = vec![haystack];
    let mut budget = BUDGET;
    while let Some(t) = stack.pop() {
        if t == needle {
            return true;
        }
        match budget.checked_sub(1) {
            Some(b) => budget = b,
            None => return true,
        }
        if !seen.insert(t) {
            continue;
        }
        match manager.get(t).map(|d| d.kind.clone()) {
            Some(TermKind::Store(a, i, v)) => stack.extend([a, i, v]),
            Some(TermKind::Select(a, i)) => stack.extend([a, i]),
            Some(TermKind::Ite(c, a, b)) => stack.extend([c, a, b]),
            _ => {}
        }
    }
    false
}

#[cfg(test)]
mod publication_field_regressions;

#[cfg(test)]
mod compound_field_regressions;

#[cfg(test)]
mod malformed_core_regression;

#[cfg(test)]
mod upstream034_repair_rollback;
