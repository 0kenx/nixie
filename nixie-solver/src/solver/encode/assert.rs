//! `Solver`: the assert half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

/// Flatten a root conjunction into one flat `And` node once, iteratively and
/// with DAG deduplication.
///
/// `TermManager::mk_and` keeps nested `And` operands as children so chained
/// `let` bindings stay linear during parsing; flattening once at assertion
/// time gives every downstream preprocessing and encoding pass a single flat
/// conjunction in O(n) time and space.
fn flatten_root_conjunction(term: TermId, manager: &mut TermManager) -> TermId {
    let Some(args) = manager.get(term).and_then(|t| match &t.kind {
        TermKind::And(args) => Some(args),
        _ => None,
    }) else {
        return term;
    };
    let has_nested = args.iter().any(|&c| {
        manager
            .get(c)
            .is_some_and(|t| matches!(t.kind, TermKind::And(_) | TermKind::True | TermKind::False))
    });
    if !has_nested {
        return term;
    }
    let flat = manager.flatten_connective_args(term, true);
    manager.mk_and(flat)
}

impl Solver {
    pub(crate) fn get_or_create_var(&mut self, term: TermId) -> Var {
        if let Some(&var) = self.atoms.term_to_var.get(&term) {
            return var;
        }

        let var = self.sat.new_var();
        self.atoms.term_to_var.insert(term, var);
        self.scopes.trail.push(TrailOp::VarCreated { term });

        while self.atoms.var_to_term.len() <= var.index() {
            self.atoms.var_to_term.push(TermId::new(0));
        }
        self.atoms.var_to_term[var.index()] = term;
        var
    }

    /// Remember that assertion `index` was `term`, under `name` if the caller
    /// gave one.
    ///
    /// # Why this is unconditional
    ///
    /// It used to be gated on `produce_unsat_cores`, which made unsat-core
    /// production silently order-dependent: a session that asserted first and
    /// set `:produce-unsat-cores` afterwards got `unsat` and an *empty* core,
    /// because the names were never written down – and nothing along the way
    /// reported that the option had arrived too late to be honoured.
    ///
    /// The gate belongs on *producing* a core, where it still is
    /// (`Solver::build_unsat_core`, `Solver::build_unsat_core_trivial_false`
    /// and `Solver::minimize_unsat_core` all check the flag), not on
    /// remembering what the caller asserted.  What it saved
    /// was one `Vec` push and one trail entry per assertion – the SAT-level work
    /// of core tracking was never behind this branch – so nothing is paid for
    /// the sessions that never ask for a core beyond the assertion names they
    /// themselves supplied.
    ///
    /// `named_assertions` is only ever searched by `index` (never assumed dense
    /// or aligned with `assertions`), so filling it in for every assertion
    /// changes no lookup.
    pub(crate) fn record_assertion_identity(
        &mut self,
        _term: TermId,
        name: Option<String>,
        index: usize,
    ) {
        let na_index = self.asserted.named_assertions.len();
        self.asserted.named_assertions.push(NamedAssertion {
            name,
            index: index as u32,
        });
        self.scopes
            .trail
            .push(TrailOp::NamedAssertionAdded { index: na_index });
    }

    /// Record `term`'s Tseitin encoding in [`Solver::encoded_terms`], journalling
    /// the write so [`Solver::pop`] can take back exactly the entries whose
    /// defining clauses the matching `sat.pop()` retracts.
    ///
    /// The journal entry carries the displaced value, which is what makes the
    /// retraction *precise* rather than destructive: an entry widened from
    /// `Positive` to `Both` inside a scope has only the extra implication
    /// direction retracted with that scope, so `pop` must put the narrower
    /// pre-scope coverage back rather than forget the term altogether.
    ///
    /// A write that changes nothing is not journalled – re-encoding a term at
    /// the coverage it already has emits duplicate clauses but no new memo
    /// state, and a trail entry for it would only make `pop` do redundant work.
    pub(crate) fn memoize_encoding(&mut self, term: TermId, lit: Lit, polarity: Polarity) {
        let previous = self.atoms.encoded_terms.insert(term, (lit, polarity));
        if previous == Some((lit, polarity)) {
            return;
        }
        self.scopes
            .trail
            .push(TrailOp::EncodedTermAdded { term, previous });
    }

    /// Attach a theory constraint to `var`, journalling the write only when
    /// this scope is the one that introduced it.
    ///
    /// The encoder is re-entrant across assertion scopes: a term first encoded
    /// at an outer level keeps its SAT variable (`get_or_create_var` hits the
    /// cache), so asserting it again inside a `push` re-runs this code for a
    /// variable the outer scope already owns.  Journalling that repeat write
    /// would make the matching `pop` delete a constraint that is still active,
    /// leaving the atom without any theory meaning – the solver then loses the
    /// refutation that depends on it (`(or (= x 1) (= x 2)) ∧ (= x 5)` stopped
    /// being provably `unsat` after such a scope).  Recording only the first
    /// write keeps the trail entry paired with the scope that owns the fact.
    pub(crate) fn record_constraint(&mut self, var: Var, constraint: Constraint) {
        if self
            .atoms
            .var_to_constraint
            .insert(var, constraint.clone())
            .is_none()
        {
            self.scopes.trail.push(TrailOp::ConstraintAdded { var });
            // Journal for the unified sweep cursor (see
            // `collect_unified_constraint_atoms`): first registration only –
            // a repeat write keeps the original entry and needs no re-sweep.
            self.atoms.constraint_sweep_pending.push((var, constraint));
        }
    }

    /// Assert a term
    ///
    /// Strengthening the assertion stack invalidates the last verdict: a model
    /// found before this call need not satisfy `term`, so serving it afterwards
    /// would report a "model" of a formula it falsifies.  See
    /// `Solver::invalidate_results` (private) for the rule and for why the unsat
    /// core goes with it.
    pub fn assert(&mut self, term: TermId, manager: &mut TermManager) {
        // Detect field-valued applications and fields inside container sorts
        // before any early dispatch or preprocessing can hide their presence.
        if !self.ff.ff_terms_unconstrained
            && nixie_theories::ff_theory::presence::contains(&[term], manager)
        {
            self.ff.ff_terms_unconstrained = true;
        }
        // A new assertion changes the parity-lemma basis; the derivation
        // re-runs at the next check (see `derive_parity_lemmas`).
        self.parity.bump_generation();
        // Keep the caller's exact assertion outside the preprocessing path.
        // Certified mode must not trust rewrites, purification, or auxiliary
        // definitions when checking a candidate result.
        let certificate_term = term;
        if super::super::sequence::contains(&[term], manager) {
            let index = self.asserted.assertions.len();
            self.asserted.assertions.push(term);
            self.asserted.certificate_assertions.push(term);
            self.scopes.trail.push(TrailOp::AssertionAdded { index });
            self.invalidate_fp_cache();
            self.invalidate_results();
            self.record_assertion_identity(term, None, index);
            return;
        }

        // Let-expansion FIRST.  The parser materialises every `(let ...)` as a
        // `TermKind::Let` node wrapping its body, so a staged-`let` script
        // (industrial translated benchmarks: a thousand-plus sequential
        // bindings, each value a dozen nodes deep) asserts a term that is
        // *syntactically* one Let node deep per binding even though its
        // content – what remains once the bindings are substituted away – is
        // shallow.  Depth-guarding before expansion measured the wrapper
        // chain and diverted every such script to `Unknown` (or, before the
        // parser fix, rejected it at parse).  `expand_lets` is explicit-stack
        // and its substitution is iterative, so it is itself stack-safe on
        // arbitrarily deep input.
        //
        // This MUST also run before any theory encoder or model evaluator
        // sees the assertion: those passes treat a `let`-bound name as an
        // opaque free variable, so a `let`-bound bit-vector (e.g. `?v_0`
        // bound to `(extract 255 64 a)`) loses its link to its definition and
        // an unsatisfiable formula reads as satisfiable.  See `expand_lets`.
        let mut term = self.expand_lets(term, manager);
        term = flatten_root_conjunction(term, manager);
        // The assertion fold pass (flag-gated): value-level rewriting of
        // the let-expanded assertion – the nec-smt deep ite/`=` spines
        // fold to a constant here, before the depth guard below measures
        // them.  Equivalence-only rules; the exact user term is already
        // captured as `certificate_term` above.
        if self.config.knobs.assert_fold
            && self.subtree_has_ite(term, manager)
            // Deep spines are the depth-guard ladder's territory below
            // (`ctx_walk` recurses natively – see `assert_fold::fold`'s
            // depth contract; the ladder's rungs are explicit-stack and
            // adopt shallow results where the alternative is refusal).
            && !self.term_exceeds_encode_depth(term, manager)
        {
            // REFUTE-ONLY adoption – the campaign's measured verdict: the
            // always-rewrite variant regressed the mid-band of the standing
            // table's LIA slice (median wall 37->305 ms: the fold's residual
            // encodes worse than the original ite structure), while adopting
            // ONLY the decided constants keeps every win (the nec-smt flips,
            // prp-3-18's 47x cell) at zero cost to non-refuting cells – the
            // original encoding is kept verbatim, so the search trajectory
            // is bit-identical up to unused interning.
            let folded = super::super::assert_fold::fold(term, manager);
            let decided = manager
                .get(folded)
                .is_some_and(|d| matches!(d.kind, TermKind::False | TermKind::True));
            if decided {
                term = folded;
            }
        }
        // A bit-vector assertion decided before the blast (issues #171,
        // #178): one the ask refutes is `false` and one it proves a
        // tautology is `true`, before the unified link installs either's
        // circuits.  The refutation is one the check-time cascade would
        // find anyway; here it is found before the hundred thousand
        // variables it no longer needs.  Decide-only, like the fold above:
        // where nothing is decided the original encoding is kept, term for
        // term.
        if self.config.knobs.bv_assert_ask
            && let Some(decided) = self.bv_assert_decided(term, manager)
        {
            term = if decided {
                manager.mk_true()
            } else {
                manager.mk_false()
            };
        }
        // Finite sets: give every membership atom its defining axioms before
        // anything else looks at the assertion. The axioms are *valid* – each
        // is a consequence of the theory of finite sets – so conjoining them
        // changes neither satisfiability nor unsatisfiability, and it is done
        // by conjunction rather than by a recursive `assert` so the reduction
        // cannot re-enter itself on the atoms it just created.
        // See `super::super::set_theory`.
        // Set/bag eager survey: only when such a term exists anywhere.
        // With no set- or bag-sorted subterm in any root, both reductions
        // return empty results (and no honesty gates can trigger), so the
        // block is a provable no-op – while costing a full walk of the
        // assertion stack per `assert` (quadratic in assertions; pure
        // Boolean workloads like graph models paid it on every clause).
        // The current assertion is scanned first because its terms are
        // encoded (and the flag set) only later, below.
        if !self.sets.has_set_or_bag_terms && self.subtree_has_set_or_bag_sort(term, manager) {
            self.sets.has_set_or_bag_terms = true;
        }
        if self.sets.has_set_or_bag_terms {
            // Surveyed over **every** assertion, not just this one: an element
            // introduced here must meet an equality asserted earlier, and vice
            // versa. Doing it per-assertion answers `Sat` to `a = b /\ x \in a
            // /\ x \notin b`, because nothing ever relates `x` to the equality.
            // The axioms are conjoined onto *this* assertion, so a `pop` that
            // removes it removes them too and the state stays scope-consistent.
            let mut roots = self.asserted.assertions.clone();
            roots.push(term);
            // `nixie_solver::sets=debug`: the wall-clock time of each
            // reduction – the survey walks the whole assertion stack, so
            // this is the quadratic term of a deep unrolling.
            let started = tracing::enabled!(target: "nixie_solver::sets", tracing::Level::DEBUG)
                .then(nixie_time::Instant::now);
            let reduction = if self.sets.set_axiom_budget_fired {
                nixie_theories::set::reduction::Reduction {
                    axioms: Vec::new(),
                    incomplete: true,
                    axiom_budget: true,
                    prefer_equal: Vec::new(),
                }
            } else {
                let caps = self.set_caps();
                nixie_theories::set::reduction::reduce(&roots, manager, &caps)
            };
            if let Some(t) = started {
                tracing::debug!(target: "nixie_solver::sets",
                    "[set-reduction time] {:?} over {} assertions, {} axioms",
                    t.elapsed(),
                    roots.len(),
                    reduction.axioms.len()
                );
            }
            if reduction.incomplete {
                // `set.card` is not reduced here; keep the honesty gate up so
                // a `Sat` resting on it degrades to `Unknown`.
                self.sets.set_terms_unconstrained = true;
            }
            if reduction.axiom_budget {
                self.sets.set_axiom_budget_fired = true;
            }
            self.sets
                .prefer_equal_set_eq_atoms
                .extend(reduction.prefer_equal.iter().copied());
            // Recorded as asserted: a lazy witness minted at a candidate
            // re-runs the reduction over the enlarged element list and
            // asserts only what is absent (`Solver::refine_set_disequalities`).
            // Journaled, so the pop that removes this assertion's axioms
            // removes their record too.
            if !reduction.axioms.is_empty() {
                self.scopes
                    .trail
                    .push(super::super::trail::TrailOp::SetAxiomsLen {
                        len: self.sets.asserted_set_axioms.len(),
                    });
                self.sets
                    .asserted_set_axiom_set
                    .extend(reduction.axioms.iter().copied());
                self.sets
                    .asserted_set_axioms
                    .extend(reduction.axioms.iter().copied());
            }
            let mut parts = Vec::with_capacity(reduction.axioms.len() + 1);
            parts.push(term);
            parts.extend(reduction.axioms);
            // Bags reduce in the same eager pass: every constraint becomes
            // arithmetic over `bag.count` terms, conjoined onto this
            // assertion under the same honesty contract.
            //
            // `bag_user_eq_atoms` tells the reduction which bag equalities
            // the *user* wrote (this term plus every earlier certificate
            // assertion): those keep their extensionality witnesses. The
            // equality atoms the reduction itself mints (pair congruence,
            // choose emptiness) must NOT spawn witnesses on the next
            // assert's re-survey – the conjoined axioms are re-walked, and
            // a witness per minted atom ballooned the element list until
            // three-assert fuzz shapes went from instant to unfinishable.
            let bag_user_eq_atoms = self.bag_user_eq_atoms(term, manager);
            let bag_fun_defs = self.sets.bag_fun_defs.clone();
            let bag_reduction = nixie_theories::bag::reduce(
                &roots,
                &bag_user_eq_atoms,
                &mut self.sets.bag_minted_eq_atoms,
                &bag_fun_defs,
                nixie_theories::bag::BagCaps {
                    elements: self.config.knobs.bag_elements,
                    pairs: self.config.knobs.bag_pairs,
                },
                manager,
                &self.config.theory_knobs,
            );
            if bag_reduction.incomplete {
                self.sets.set_terms_unconstrained = true;
            }
            for (fold, reason) in bag_reduction.declined_folds {
                self.sets.bag_declined_folds.insert(fold, reason);
            }
            parts.extend(bag_reduction.axioms);
            if parts.len() > 1 {
                term = manager.mk_and(parts);
            }
        }
        // Depth guard, on the *expanded* term: the recursive pre-processing
        // passes below (`fold_unit_eq_reps` / `flatten_eq_ite_tables` /
        // `purify_arith` / …) walk the assertion term and would overflow the
        // native call stack on a deeply-nested input *before* the later
        // encode-depth check (which only protects the Tseitin encoder) ever
        // runs.  `term_exceeds_encode_depth` is an explicit-stack scan, so
        // probing here is itself stack-safe; on a too-deep term we flag the
        // incomplete encoding, record the assertion, and return without
        // recursing, so `check` answers `Unknown` instead of crashing the
        // process.
        //
        // Foldable-deep rescue: before refusing, run the iterative,
        // memoized ground-constant fold (`fold_ground`: explicit stack,
        // linear in unique DAG nodes, one capture-avoiding `substitute`
        // rebuild) and re-measure.  A trivially-foldable term – e.g. a
        // 600-deep right-nested constant `+` chain, or deep exact
        // div/mod compositions – collapses to a constant and proceeds
        // through the normal pipeline instead of being measured (and
        // refused) at its unfolded structural depth.  Only genuinely deep
        // *after* folding still routes to `Unknown`.

        if self.term_exceeds_encode_depth(term, manager) {
            if let Some(rescued) = self.deep_fold_rescue(term, manager) {
                term = rescued;
            } else {
                self.asserted.encode_depth_exceeded = true;
                let index = self.asserted.assertions.len();
                self.asserted.assertions.push(term);
                self.asserted.certificate_assertions.push(certificate_term);
                self.scopes.trail.push(TrailOp::AssertionAdded { index });
                self.invalidate_fp_cache();
                self.invalidate_results();
                self.record_assertion_identity(term, None, index);
                return;
            }
        }
        // Replace inlined nullary define-fun bodies with their named consts
        // (parser expands bindings at parse time).  Prevents re-flattening
        // Discord/EM/R on every later assert that mentions them.
        // Relevant-term pool for MBQI: every ground sub-term of a
        // quantifier-FREE assertion is a candidate value for the bound
        // variables of quantifiers elsewhere in the problem (the z3-style
        // relevant-ground-term pool).  Collecting only from quantifier
        // *patterns* left sort pools empty whenever the pattern has no
        // ground sub-term of that sort – measured: an `ABV` problem whose
        // ground part mentions `#xb` but whose auto-trigger `(select a i)`
        // contains no BV constant gave the BV4 sort an empty pool, MBQI
        // found no counterexample in any round, and a refutable goal
        // answered `unknown` (z3: `unsat`).  Cost: one linear sub-term walk
        // per assertion.  Quantified assertions are skipped here – their
        // registration path collects from patterns, and a naive walk of the
        // whole term would also reach under the binders.
        if !crate::solver::encode::finite_expand::contains_quantifier(term, manager) {
            self.mbqi.collect_ground_terms(term, manager);
        }
        let term = self.fold_unit_eq_reps(term, manager);
        // Alias before rewrite: nullary define-fun `(= name body)` must link the
        // pre-inline `body` TermId (which later asserts re-use via parser
        // bindings) to `name` for domain splits.
        self.note_unit_eq_alias(term, manager);
        // Collapse long `(ite (= x c_i) e_i …)` lookup spines into one result
        // var + flat implications before generic ite elimination (avoids O(n)
        // chained mux vars on tool-generated finite maps).
        let term = self.flatten_eq_ite_tables(term, manager);
        // Collapse 0/1 Discord/Fan nests to arithmetic before mux expansion.
        let term = self.fold_zero_one_nests(term, manager);
        // Eliminate non-Bool `ite` (mux) subterms into fresh constants plus
        // conditional side-conditions, so EUF sees the selected-branch equality
        // in every position (direct equality operand, nested in an app arg, …).
        let set_ites_before = self.ite.set_ites_eliminated;
        let mut term = self.eliminate_nonbool_ite(term, manager);
        // A set-sorted `ite` became a variable with two conditional
        // equalities, `(=> c (= v t))` and `(=> (not c) (= v e))` – atoms
        // the set reduction never saw, since it ran before this pass. EUF
        // decides them, but `set.member` is no congruence-closed symbol, so
        // nothing tied them to the memberships: with `c` true, `(= v {1})`
        // was forced and `(= v ∅)` stayed free; the model builder read both
        // as committed class merges and declined the sort (`unknown` on
        // `f @@ g`'s domain, the shape the TLA+ encoder writes for every
        // function update). The reduction is re-run on the muxed assertion
        // so the two new equalities get their membership agreement.
        if self.ite.set_ites_eliminated != set_ites_before
            && self.sets.has_set_or_bag_terms
            && !self.sets.set_axiom_budget_fired
        {
            let mut roots = self.asserted.assertions.clone();
            roots.push(term);
            let caps = self.set_caps();
            let reduction = nixie_theories::set::reduction::reduce(&roots, manager, &caps);
            if reduction.incomplete {
                self.sets.set_terms_unconstrained = true;
            }
            if reduction.axiom_budget {
                self.sets.set_axiom_budget_fired = true;
            }
            self.sets
                .prefer_equal_set_eq_atoms
                .extend(reduction.prefer_equal.iter().copied());
            if !reduction.axioms.is_empty() {
                self.scopes
                    .trail
                    .push(super::super::trail::TrailOp::SetAxiomsLen {
                        len: self.sets.asserted_set_axioms.len(),
                    });
                self.sets
                    .asserted_set_axiom_set
                    .extend(reduction.axioms.iter().copied());
                self.sets
                    .asserted_set_axioms
                    .extend(reduction.axioms.iter().copied());
                let mut parts = Vec::with_capacity(reduction.axioms.len() + 1);
                parts.push(term);
                parts.extend(reduction.axioms);
                term = manager.mk_and(parts);
            }
        }
        // Abstract compound Bool subterms used as UF arguments into fresh Bool
        // vars + defining equalities, so Bool completion can merge equal-valued
        // arguments and congruence over the application can fire.
        let term = self.abstract_compound_bool_args(term, manager);
        // Purify numeric (Int/Real) UF-application arguments into fresh shared
        // variables (QF_UFLIA/QF_UFIDL): `f(3)` -> `f(v)` + `v = 3` so an
        // arithmetic-derived equality reaches EUF and congruence fires.
        // Polynomial purification normally owns these arguments for
        // nonlinear logics. For integer arrays the linear encoding keeps
        // direct reads and constant-index pins. The NIA dispatcher builds
        // its own polynomial view of the complete goal if needed.
        //
        // Purification of a quantifier-relevant function's numeric arguments
        // turns a clean ground pin like `g(0) = 10` into `g(v) = 10 ∧ v = 0`,
        // which `mbqi::model_certify` cannot certify. That case is handled
        // PER-FUNCTION inside `purify_numeric_uf_args` (it skips any function
        // recorded in `quantifier_uf_funcs`), so an *unrelated* quantifier over
        // `g` does not suppress `f`'s purification (pr30).
        let skip_uf_purify = self
            .asserted
            .logic
            .as_deref()
            .and_then(|l| crate::solver::logic_contract::lookup(l).ok().flatten())
            .is_some_and(|spec| spec.arith && spec.nonlinear && !spec.defer_array_purification());
        let term = if skip_uf_purify {
            term
        } else {
            self.purify_numeric_uf_args(term, manager)
        };
        // Grammar-driven arithmetic purification (QF_ANIA): under +,-,*,div,mod
        // and arith comparisons, replace non-arith numeric subterms (select,
        // compound, …) with fresh constants + interface equalities, so NIA sees
        // pure polynomials.  Gated to NIA/NRA/NIRA/`ALL` – it rewrites foreign
        // numeric subterms (notably `str.len`/`str.indexof` in QF_S) into fresh
        // vars the string theory cannot consume.
        let purify = skip_uf_purify || matches!(self.asserted.logic.as_deref(), None | Some("ALL"));
        let purified = if purify {
            super::super::purify_arith::purify_assertion(
                term,
                manager,
                &mut self.arith_enc.arith_purify,
            )
        } else {
            super::super::purify_arith::PurifyResult { term }
        };
        let term = purified.term;

        let index = self.asserted.assertions.len();
        self.asserted.assertions.push(term);
        self.asserted.certificate_assertions.push(certificate_term);
        self.scopes.trail.push(TrailOp::AssertionAdded { index });
        self.invalidate_fp_cache();
        self.invalidate_results();

        // Check if this is a boolean constant first
        if let Some(t) = manager.get(term) {
            match t.kind {
                TermKind::False => {
                    // Mark that we have a false assertion
                    if !self.asserted.has_false_assertion {
                        self.asserted.has_false_assertion = true;
                        self.scopes.trail.push(TrailOp::FalseAssertionSet);
                    }
                    self.record_assertion_identity(term, None, index);
                    return;
                }
                TermKind::True => {
                    // True is always satisfied, no need to encode
                    self.record_assertion_identity(term, None, index);
                    return;
                }
                _ => {}
            }
        }

        // Overflow guard (soundness): a term nested far deeper than the encoder
        // can safely handle would overflow the native call stack in one of the
        // recursive passes below (simplification, polarity collection, or the
        // Tseitin encoder).  Detect excessive depth with an explicit-stack scan
        // and, when exceeded, skip every deep recursive pass for this assertion
        // and flag the incomplete encoding so `check` answers `Unknown` rather
        // than crashing the process.
        if self.term_exceeds_encode_depth(term, manager) {
            self.asserted.encode_depth_exceeded = true;
            self.record_assertion_identity(term, None, index);
            return;
        }

        // Apply simplification if enabled
        let simplified = if self.config.simplify {
            self.simplifier.simplify(term, manager)
        } else {
            term
        };

        // Replace bounded-integer quantifiers by their exactly equivalent
        // ground expansion so the ground solver decides them directly.
        let expanded = self
            .finite_expand_assertion(simplified, manager)
            .unwrap_or(simplified);

        // Replace the existentials this assertion states unconditionally by
        // their Skolemization, so the ground solver *searches* for a witness
        // instead of MBQI guessing one.
        let term_to_encode = self.skolemize_input_existentials(expanded, manager);
        let term_to_encode = self.reduce_skolem_memberships(expanded, term_to_encode, manager);
        let row_lemma = self.binder_row_lemma(term_to_encode, manager);
        let (term_to_encode, mut obligations) =
            self.guard_conditional_quantifiers(term_to_encode, manager);
        obligations.extend(row_lemma);
        self.assert_quantifier_obligations(obligations, manager);

        // Check again if simplification produced a constant
        if let Some(t) = manager.get(term_to_encode) {
            match t.kind {
                TermKind::False => {
                    if !self.asserted.has_false_assertion {
                        self.asserted.has_false_assertion = true;
                        self.scopes.trail.push(TrailOp::FalseAssertionSet);
                    }
                    return;
                }
                TermKind::True => {
                    // Simplified to true, no need to encode
                    return;
                }
                _ => {}
            }
        }

        // Check for datatype constructor mutual exclusivity
        // If we see (= var Constructor), track it and check for conflicts
        if let Some(t) = manager.get(term_to_encode).cloned() {
            if let TermKind::Eq(lhs, rhs) = &t.kind {
                if let Some((var_term, constructor)) =
                    self.extract_dt_var_constructor(*lhs, *rhs, manager)
                {
                    if let Some(&existing_con) = self.dt.dt_var_constructors.get(&var_term) {
                        if existing_con != constructor {
                            // Variable constrained to two different constructors - UNSAT
                            if !self.asserted.has_false_assertion {
                                self.asserted.has_false_assertion = true;
                                self.scopes.trail.push(TrailOp::FalseAssertionSet);
                            }
                            return;
                        }
                    } else {
                        self.dt.dt_var_constructors.insert(var_term, constructor);
                        self.scopes
                            .trail
                            .push(TrailOp::DtVarConstructorAdded { term: var_term });
                    }
                }
            }
        }

        // Collect polarity information if polarity-aware encoding is enabled
        if self.atoms.polarity_aware {
            self.collect_polarities(term_to_encode, Polarity::Positive, manager);
        }

        // Hand MBQI only the quantifiers this assertion actually entails.
        self.register_asserted_quantifiers(term_to_encode, manager);

        // Track the eager dispatch's fragment candidacy *before* encoding:
        // the order-distinct handoff and the unified window both read the
        // flag during `emit_assertion_clauses` (the per-assertion walk is
        // monotone in the flag, so an early check is exact).
        if !super::super::dispatch_pure_bv::assertion_in_bv_fragment(self, term_to_encode, manager)
        {
            self.bv_route.all_assertions_bv_fragment = false;
        }
        // Unified-path blast deferral (`NIXIE_BV_DEFER_BLAST=1`): pure-BV
        // fragment assertions on the unified route postpone BOTH the clause
        // emission and the circuit linking to the next `check`, where the
        // preprocessor has already collapsed define-equations / ring
        // identities – the search then sees one (rewritten, folded,
        // shareable) circuit set instead of raw parse-inlined meganodes
        // *plus* the rewrites alongside.  Any window breaker (non-fragment
        // assert, push, generation end) flushes the deferral with the raw
        // emission, restoring exactly the assert-time behavior.
        if self.bv_route.deferred_flush_pending {
            self.bv_route.deferred_flush_pending = false;
            self.flush_deferred_bv_asserts_raw(manager);
        }
        if self.bv_defer_blast_enabled()
            && self.bv_route.all_assertions_bv_fragment
            && self.bv_dispatch_unified()
            && !self.bv_route.has_bv_wide_mul
            && self.bv_unify_enabled()
            && self.scopes.context_stack.is_empty()
            && !self.quant.has_quantifiers
            && !self.arrays.has_array_ops
            && self.arrays.array_select_terms.is_empty()
            && self.arrays.array_store_terms.is_empty()
            && self.proof.is_none()
            && self.config.certification_mode == crate::solver::CertificationMode::Uncertified
            && !self.bv_route.has_bv_uf_interface
        {
            // Bookkeeping that must not defer: the theory-variable interning
            // (routing gates and model extraction read `bv_terms`) and the
            // unit-eq alias note (reads the *raw* term, exactly like the
            // assert-time path).  Only the clause emission and circuit
            // linking defer.
            self.track_theory_vars(term_to_encode, manager);
            self.note_unit_eq_alias(term_to_encode, manager);
            self.bv_route.deferred_bv_asserts.push(term_to_encode);
            self.record_assertion_identity(term, None, index);
            return;
        }
        if !self.bv_route.deferred_bv_asserts.is_empty() {
            // The window just broke (this assert is outside the fragment or
            // the routing changed): emit every deferred assertion raw, in
            // order, before this one – the assert-time semantics they would
            // have had.
            let deferred = core::mem::take(&mut self.bv_route.deferred_bv_asserts);
            for d in deferred {
                self.emit_assertion_clauses(d, manager);
                self.link_or_blast_bv_circuits(d, manager);
            }
        }
        // Encode the assertion immediately – *structurally*: the top-level
        // Boolean skeleton of the assertion (conjunctions, negations,
        // disjunctions under a negation) is flattened into clauses directly,
        // without minting an auxiliary Tseitin variable per and/or node.
        // `emit_assertion_clauses` explains why that matters for search
        // quality; anything that is not plain skeleton falls back to the full
        // memoised Tseitin encoder, so semantics are unchanged.
        self.emit_assertion_clauses(term_to_encode, manager);
        self.link_or_blast_bv_circuits(term_to_encode, manager);

        // Track unit `(= name body)` from nullary define-fun so table indices
        // that are inlined bodies inherit bounds on `name`.
        self.note_unit_eq_alias(term_to_encode, manager);

        // For Not(Eq(a,b)) assertions on arithmetic terms, add the arithmetic
        // disequality split (a<b OR a>b) so that ArithSolver assigns distinct
        // values from the very first SAT solve iteration – at once, unless a
        // side is passive and the goal defers its split to a final check
        // (`add_assertion_diseq_splits`).
        self.add_assertion_diseq_splits(term_to_encode, manager);

        self.record_assertion_identity(term, None, index);
    }

    /// Eliminate every `TermKind::Let` node in `term` by substituting its
    /// bindings into its body, repeating to a fixpoint so nested `let`s are
    /// fully removed.
    ///
    /// # Why this lives in `assert`
    ///
    /// The Tseitin encoder (`encode_depth`) and every theory encoder /
    /// model evaluator downstream hold only an immutable `&TermManager`,
    /// whereas capture-avoiding substitution needs `&mut`.  More importantly,
    /// those passes treat a `let`-bound *name* as an opaque free variable:
    /// `encode_depth`'s `Let` arm encodes the body directly and discards the
    /// bindings, and the bit-vector encoder bit-blasts a `let`-bound
    /// bit-vector as a fresh unconstrained `BvVar`.  A `let`-bound
    /// bit-vector such as `?v_0` (bound to `(extract 255 64 a)`) therefore
    /// loses its link to its definition, so a formula whose only `let`-free
    /// reading is UNSAT reads as SAT – e.g. `bench_679.smt2` and
    /// `ext_con_064_002_0512.smt2` (both `:status unsat`) were answered
    /// `sat`.
    ///
    /// Expanding `let` here – before the assertion is stored and before any
    /// encoder runs – guarantees no downstream pass ever observes a `Let`
    /// node, so each `let`-bound name is replaced by its definition
    /// everywhere it is used.
    ///
    /// # Algorithm
    ///
    /// Fixpoint: each iteration finds one `Let` node (explicit-stack DFS,
    /// stack-safe), substitutes its bindings into its body with the
    /// capture-avoiding `TermManager::substitute`, then replaces that `Let`
    /// node with the expanded body.  An outer `let` whose body contains an
    /// inner `let` takes two iterations: the first removes the outer node
    /// (applying the outer bindings, which preserves the inner `let` as a
    /// rebuilt node), the second removes the inner one.  The number of
    /// iterations is bounded by the `let`-nesting depth, which is itself
    /// bounded by `ENCODE_DEPTH_LIMIT` (the depth guard in `assert` already
    /// diverted deeper assertions), so the loop always terminates.
    pub(crate) fn expand_lets(&mut self, term: TermId, manager: &mut TermManager) -> TermId {
        let mut current = term;
        loop {
            // Find the first `Let` node reachable from `current` (DFS,
            // explicit stack, cycle-safe via `visited`).
            let mut stack: Vec<TermId> = vec![current];
            let mut visited: FxHashSet<TermId> = FxHashSet::default();
            let mut found: Option<TermId> = None;
            while let Some(tid) = stack.pop() {
                if !visited.insert(tid) {
                    continue;
                }
                let Some(node) = manager.get(tid) else {
                    continue;
                };
                if matches!(node.kind, TermKind::Let { .. }) {
                    found = Some(tid);
                    break;
                }
                for child in get_children(&node.kind) {
                    stack.push(child);
                }
            }
            let Some(let_term) = found else {
                break; // no `Let` remains
            };
            // Build the binding substitution: `Var(name)` (at the binding
            // value's sort) -> value.  SMT-LIB `let` bindings are parallel
            // (binding values are evaluated in the *enclosing* scope), so a
            // single `substitute` call applying all of them at once is
            // correct; `substitute` is capture-avoiding and drops an entry
            // when it descends into a nested binder that re-binds the name.
            let node = manager.get(let_term).expect("checked above");
            let TermKind::Let { bindings, body } = &node.kind else {
                break;
            };
            // Clone the binding data out of the immutable borrow of `manager`
            // before the mutable `intern_term` / `substitute` calls below.
            let bindings = bindings.clone();
            let body = *body;
            let mut subst: FxHashMap<TermId, TermId> = FxHashMap::default();
            for (name, value) in bindings {
                let Some(value_term) = manager.get(value) else {
                    continue;
                };
                let sort = value_term.sort;
                let var = manager.intern_term(TermKind::Var(name), sort);
                subst.insert(var, value);
            }
            let expanded = manager.substitute(body, &subst);
            // Replace this `Let` node with its expansion throughout `current`.
            let mut rewrite: FxHashMap<TermId, TermId> = FxHashMap::default();
            rewrite.insert(let_term, expanded);
            current = manager.substitute(current, &rewrite);
        }
        current
    }

    /// Assert a term and associate it with an SMT-LIB assertion name.
    pub fn assert_named(&mut self, term: TermId, name: &str, manager: &mut TermManager) {
        // See `assert`: the parity-lemma basis changed.
        self.parity.bump_generation();
        let index = self.asserted.assertions.len();
        self.asserted.assertions.push(term);
        self.asserted.certificate_assertions.push(term);
        self.scopes.trail.push(TrailOp::AssertionAdded { index });
        self.invalidate_fp_cache();
        self.invalidate_results();

        if super::super::sequence::contains(&[term], manager) {
            self.record_assertion_identity(term, Some(name.to_string()), index);
            return;
        }

        // Check if this is a boolean constant first
        if let Some(t) = manager.get(term) {
            match t.kind {
                TermKind::False => {
                    // Mark that we have a false assertion
                    if !self.asserted.has_false_assertion {
                        self.asserted.has_false_assertion = true;
                        self.scopes.trail.push(TrailOp::FalseAssertionSet);
                    }
                    self.record_assertion_identity(term, Some(name.to_string()), index);
                    return;
                }
                TermKind::True => {
                    // True is always satisfied, no need to encode
                    self.record_assertion_identity(term, Some(name.to_string()), index);
                    return;
                }
                _ => {}
            }
        }

        // Let-expansion FIRST, then the depth guard on the expanded content –
        // same order and same reasons as `assert` (a staged-`let` script
        // asserts a thousand-deep chain of `TermKind::Let` wrappers around
        // shallow content; guarding before expansion measured the wrappers).
        // This also closes a soundness gap unique to the named path: without
        // it, a named assertion's `Let` nodes reached `emit_assertion_clauses`
        // intact, and the Tseitin encoder's `Let` arm encodes the body while
        // discarding the bindings – the exact `?v_0 = (extract ...)` false-SAT
        // shape `expand_lets` exists to prevent (see its doc comment).
        let mut term = self.expand_lets(term, manager);
        term = flatten_root_conjunction(term, manager);
        // The assertion fold pass (flag-gated), same placement as `assert`:
        // after let-expansion, before the depth guard.  The ORIGINAL term
        // is already recorded in `assertions`/`certificate_assertions`
        // above, so the name-to-index core mapping and certified mode are
        // untouched by the fold.
        if self.config.knobs.assert_fold
            && self.subtree_has_ite(term, manager)
            // Deep spines are the depth-guard ladder's territory below
            // (`ctx_walk` recurses natively – see `assert_fold::fold`'s
            // depth contract; the ladder's rungs are explicit-stack and
            // adopt shallow results where the alternative is refusal).
            && !self.term_exceeds_encode_depth(term, manager)
        {
            // REFUTE-ONLY adoption – the campaign's measured verdict: the
            // always-rewrite variant regressed the mid-band of the standing
            // table's LIA slice (median wall 37->305 ms: the fold's residual
            // encodes worse than the original ite structure), while adopting
            // ONLY the decided constants keeps every win (the nec-smt flips,
            // prp-3-18's 47x cell) at zero cost to non-refuting cells – the
            // original encoding is kept verbatim, so the search trajectory
            // is bit-identical up to unused interning.
            let folded = super::super::assert_fold::fold(term, manager);
            let decided = manager
                .get(folded)
                .is_some_and(|d| matches!(d.kind, TermKind::False | TermKind::True));
            if decided {
                term = folded;
            }
        }
        // A bit-vector assertion decided before the blast, same placement
        // as `assert` (issues #171, #178).
        if self.config.knobs.bv_assert_ask
            && let Some(decided) = self.bv_assert_decided(term, manager)
        {
            term = if decided {
                manager.mk_true()
            } else {
                manager.mk_false()
            };
        }
        // Overflow guard (soundness): see `assert`.  Skip all deep recursive
        // passes for a pathologically deep term and flag the incomplete
        // encoding so `check` answers `Unknown` instead of overflowing.
        // Foldable-deep rescue, identical to `assert`: an iterative
        // ground-constant fold runs first so trivially-foldable named
        // assertions proceed instead of being refused at unfolded depth.
        if self.term_exceeds_encode_depth(term, manager) {
            if let Some(rescued) = self.deep_fold_rescue(term, manager) {
                term = rescued;
            } else {
                self.asserted.encode_depth_exceeded = true;
                self.record_assertion_identity(term, Some(name.to_string()), index);
                return;
            }
        }

        // Replace bounded-integer quantifiers by their exactly equivalent
        // ground expansion so the ground solver decides them directly.
        let expanded = self.finite_expand_assertion(term, manager).unwrap_or(term);

        // Replace the existentials this assertion states unconditionally by
        // their Skolemization (see `assert`).
        let term_to_encode = self.skolemize_input_existentials(expanded, manager);
        let term_to_encode = self.reduce_skolem_memberships(expanded, term_to_encode, manager);
        let row_lemma = self.binder_row_lemma(term_to_encode, manager);
        let (term_to_encode, mut obligations) =
            self.guard_conditional_quantifiers(term_to_encode, manager);
        obligations.extend(row_lemma);
        self.assert_quantifier_obligations(obligations, manager);

        // Collect polarity information if polarity-aware encoding is enabled
        if self.atoms.polarity_aware {
            self.collect_polarities(term_to_encode, Polarity::Positive, manager);
        }

        // Hand MBQI only the quantifiers this assertion actually entails.
        self.register_asserted_quantifiers(term_to_encode, manager);

        // Encode the assertion immediately – structurally, exactly like the
        // unnamed `assert` path above (see `emit_assertion_clauses`).
        self.emit_assertion_clauses(term_to_encode, manager);
        self.link_or_blast_bv_circuits(term_to_encode, manager);

        // The named assertion's disequality splits, as above.
        self.add_assertion_diseq_splits(term_to_encode, manager);

        self.record_assertion_identity(term, Some(name.to_string()), index);
    }

    /// Get the unsat core (after check() returned Unsat)
    #[must_use]
    pub fn get_unsat_core(&self) -> Option<&UnsatCore> {
        self.outcome.unsat_core.as_ref()
    }

    /// Rewrite every bounded-integer quantifier of `term` into its exactly
    /// equivalent finite conjunction / disjunction, or `None` when nothing in
    /// `term` qualifies.
    ///
    /// The rewrite is an equivalence, not a strengthening (see
    /// [`finite_expand`]): the whole substituted body – guard included – is
    /// emitted for every point of the interval, and the interval provably
    /// contains the entire region where the guard (`forall`) or the body
    /// (`exists`) can be true.  So the expanded assertion is interchangeable
    /// with the original at any polarity, and the quantifier disappears
    /// altogether instead of being handed to MBQI.  That is exactly what lets
    /// the *ground* array / arithmetic solver decide it, which is how an
    /// `(exists ((i Int)) (and (<= 0 i) (<= i 9) (= (select a i) v)))` over a
    /// pinned array finds its witness.
    ///
    /// A quantifier that does not fit the fragment is left untouched and keeps
    /// its normal MBQI path, so declining costs completeness only.
    /// Replace the existentials `term` asserts unconditionally by their
    /// Skolemization, returning `term` unchanged when it has none.
    ///
    /// See [`exists_skolem`] for why the rewrite is an equisatisfiability
    /// (never a strengthening) and why it is confined to the positive
    /// top-level conjunct spine.
    /// The set reduction over an assertion its Skolemization changed (issue
    /// #184).
    ///
    /// Every reduction of [`Self::assert`] runs before the existentials are
    /// Skolemized, and the survey reads a bound name as a free one: `(not
    /// (forall ((q Int)) (or (not (set.member q t)) (= q 0))))` gave `q` its
    /// axioms, and the Skolemized `(set.member sk!0 t)` – the atom the ground
    /// solver actually decides – none. With `t = {}` asserted, nothing said
    /// `sk!0` is not a member of `t`: the search answered `sat`, the model
    /// check refused it, and `t = {} /\ ~(t \subseteq {0})` was `unknown`
    /// where it is `unsat`. The reduction is re-run on the Skolemized term
    /// with every assertion so far, as it is after a set-sorted `ite` is
    /// eliminated; its axioms are valid, so conjoining them changes nothing
    /// but what the ground solver can see.
    ///
    /// An existential asserted *before* the set facts it meets is not
    /// revisited by their reductions (the stored assertion is the
    /// un-Skolemized one): that order stays incomplete – `unknown`, never a
    /// wrong answer.
    pub(crate) fn reduce_skolem_memberships(
        &mut self,
        before: TermId,
        skolemized: TermId,
        manager: &mut TermManager,
    ) -> TermId {
        if before == skolemized
            || !self.sets.has_set_or_bag_terms
            || self.sets.set_axiom_budget_fired
        {
            return skolemized;
        }
        let mut roots = self.asserted.assertions.clone();
        roots.push(skolemized);
        let caps = self.set_caps();
        let reduction = nixie_theories::set::reduction::reduce(&roots, manager, &caps);
        if reduction.incomplete {
            self.sets.set_terms_unconstrained = true;
        }
        if reduction.axiom_budget {
            self.sets.set_axiom_budget_fired = true;
        }
        if reduction.axioms.is_empty() {
            return skolemized;
        }
        let mut parts = Vec::with_capacity(reduction.axioms.len() + 1);
        parts.push(skolemized);
        parts.extend(reduction.axioms);
        manager.mk_and(parts)
    }

    pub(crate) fn skolemize_asserted_existentials(
        &mut self,
        term: TermId,
        manager: &mut TermManager,
    ) -> TermId {
        self.skolemize_existentials(term, false, manager)
    }

    /// [`Self::skolemize_asserted_existentials`] for an assertion of the
    /// input, where an existential behind a disjunction is Skolemized too
    /// (`exists_skolem`'s `existential_at_definite_polarity`). A quantifier
    /// instance keeps the narrower rule: its existential is the instance's
    /// own premise, and a fresh constant per instance multiplied the ground
    /// terms the search sees (a 0.4 s set family took 30 s).
    fn skolemize_input_existentials(&mut self, term: TermId, manager: &mut TermManager) -> TermId {
        self.skolemize_existentials(term, true, manager)
    }

    fn skolemize_existentials(
        &mut self,
        term: TermId,
        disjunctive: bool,
        manager: &mut TermManager,
    ) -> TermId {
        let mut next_id = self.quant.next_skolem_id;
        let rewritten = exists_skolem::skolemize_asserted_existentials(
            term,
            manager,
            &mut next_id,
            disjunctive,
        );
        self.quant.next_skolem_id = next_id;
        rewritten.unwrap_or(term)
    }

    pub(crate) fn finite_expand_assertion(
        &mut self,
        term: TermId,
        manager: &mut TermManager,
    ) -> Option<TermId> {
        let budget = self.config.finite_expansion_budget;
        if budget == 0 || !finite_expand::contains_quantifier(term, manager) {
            return None;
        }
        self.refresh_entailed_int_constants(manager);
        let entailed = core::mem::take(&mut self.arith_enc.entailed_int_consts);
        let expanded = finite_expand::expand_finite_quantifiers(term, manager, budget, &entailed);
        self.arith_enc.entailed_int_consts = entailed;
        if let Some(expanded) = expanded {
            // The applications the expansion minted are the assert-time
            // walk's blind spot; see `pin_instance_constants`.
            let asserted: FxHashSet<TermId> = collect_subterms(term, manager).into_iter().collect();
            self.pin_constants_except(expanded, &asserted, manager);
        }
        expanded
    }

    /// Register with MBQI and the E-matching engine every quantifier that the
    /// assertion `term` asserts **unconditionally**.
    ///
    /// MBQI turns a registered universal into ground instances that it adds to
    /// the SAT core as hard unit clauses – and, when an instance evaluates to
    /// `false`, as the empty clause – so a quantifier the assertion set does not
    /// entail must never be registered. `(not (forall ((x Int)) (P x)))` is
    /// `∃x. ¬P(x)`, not a universal fact; registering it refuted the satisfiable
    /// `(not (forall ((x Int)) (P x))) ∧ (not (P 5))`. The same held for a
    /// quantifier inside a disjunct, an implication, an `ite` branch, or a
    /// Bool-sorted equality's operand.
    ///
    /// [`Solver::encode`] cannot make this call: it is the Tseitin transform and
    /// visits every sub-term at every polarity. So the decision is made here, on
    /// the asserted spine, with [`super::super::term_walk::asserted_children`] – the
    /// shared definition of "unconditionally asserted" also used by the
    /// `check_*.rs` definite-conflict collectors.
    ///
    /// Skipping a non-entailed quantifier costs only completeness: `check`
    /// still sees `has_quantifiers`, so it answers `Unknown` rather than
    /// guessing.
    pub(crate) fn register_asserted_quantifiers(
        &mut self,
        term: TermId,
        manager: &mut TermManager,
    ) {
        // The Skolem symbols this assertion's rewrites minted (a spine
        // `(exists a. ...)` conjunct becomes `... sk!0 ...`, the nested
        // `forall x. exists y. ...` becomes `... skf!0(x) ...`) are prime
        // instantiation candidates: the witness constant often IS the
        // refuting instance for a sibling quantifier (the jain/Ultimate
        // `not (exists v. 2v+1 = y)` class).  Collecting here covers every
        // rewrite, not just the nested shape.
        //
        // Quantifier-free assertion: the walk below can only register or
        // notice quantifiers, of which there are none – at most the
        // Skolem-candidate collection above still matters (candidates can
        // sit in a quantifier-free term that references an earlier
        // rewrite's witnesses).  Both halves are skipped when they are
        // provably empty: no quantifier in the term (the memoized
        // `contains_quantifier` – completed negative traversals cache
        // every visited subterm, with per-node subtree skips – makes this
        // a lookup after the first assertion over a shared meganode
        // prefix), and no Skolem symbol has ever been minted (every
        // minting path seeds from `next_skolem_id`; 0 ⇒ no sk!-named term
        // exists anywhere, and users cannot write the reserved
        // `\nixie.` prefix).  Without these gates a quantifier-free
        // workload paid two full DAG walks per assertion (the minigzip
        // profile showed ~3% of the run here finding nothing).
        let may_have_skolems = self.quant.next_skolem_id > 0;
        if !manager.contains_quantifier(term) {
            if may_have_skolems {
                self.collect_skolem_candidates(term, manager);
            }
            return;
        }
        // Three-valued visit purpose: quantifiers reachable down the
        // unconditionally-asserted spine get *registered* (or rewritten away
        // before this walk ever sees them); quantifiers anywhere else are
        // merely *noticed* – no engine owns them, and the `sat` honesty gates
        // must refuse to certify a model without an independent check.
        enum Visit {
            Register(TermId, bool),
            Notice(TermId),
        }
        let mut stack: Vec<Visit> = vec![Visit::Register(term, true)];
        let mut visited: FxHashSet<(TermId, bool)> = FxHashSet::default();
        let mut noticed: FxHashSet<TermId> = FxHashSet::default();
        // Quantifiers found outside the asserted spine.  A candidate is only
        // *provably* unowned once the walk is complete: the same interned term
        // can sit on the spine (registered) in one occurrence and behind a
        // boundary in another, and visit order must not decide ownership.
        let mut unowned_candidates: FxHashSet<TermId> = FxHashSet::default();

        while let Some(visit) = stack.pop() {
            match visit {
                Visit::Register(current, positive) => {
                    if !visited.insert((current, positive)) {
                        continue;
                    }
                    let Some(kind) = manager.get(current).map(|t| t.kind.clone()) else {
                        continue;
                    };
                    if positive {
                        match &kind {
                            TermKind::Forall { patterns, body, .. } => {
                                let triggers: Vec<TermId> =
                                    patterns.iter().flat_map(|p| p.iter().copied()).collect();
                                self.collect_quantifier_funcs(*body, manager);
                                self.register_asserted_forall(current, *body, triggers, manager);
                            }
                            TermKind::Exists { patterns, body, .. } => {
                                let triggers: Vec<TermId> =
                                    patterns.iter().flat_map(|p| p.iter().copied()).collect();
                                self.collect_quantifier_funcs(*body, manager);
                                self.mbqi.add_quantifier(current, manager);
                                for trigger in triggers {
                                    self.mbqi.collect_ground_terms(trigger, manager);
                                }
                            }
                            _ => {}
                        }
                    } else if matches!(kind, TermKind::Forall { .. } | TermKind::Exists { .. }) {
                        // A quantifier on the spine but under a negation.
                        // `skolemize_asserted_existentials` rewrites exactly the
                        // `(not <quantifier>)`-headed conjuncts away before this
                        // walk runs, so reaching here means a shape it does not
                        // own.  A `Forall` still gets the guarded registration
                        // (its instances are valid under its own meaning); an
                        // `Exists` stays unowned and gates `sat`.
                        unowned_candidates.insert(current);
                        if matches!(kind, TermKind::Forall { .. }) {
                            let var = self.get_or_create_var(current);
                            self.mbqi.add_guarded_quantifier(
                                current,
                                nixie_sat::Lit::pos(var),
                                manager,
                            );
                        } else {
                            unowned_candidates.insert(current);
                        }
                    }
                    for child in super::super::term_walk::asserted_children(&kind, positive) {
                        stack.push(Visit::Register(child.0, child.1));
                    }
                    // Polarity boundaries: `or` at positive polarity, `and`
                    // under a negation, `=`/`implies`/`xor`/`ite` at either –
                    // nothing below is entailed, so nothing below may be
                    // registered.  Descend only to *notice* quantifiers.
                    for child in super::super::term_walk::boundary_children(&kind, positive) {
                        stack.push(Visit::Notice(child));
                    }
                }
                Visit::Notice(current) => {
                    if !noticed.insert(current) {
                        continue;
                    }
                    let Some(kind) = manager.get(current).map(|t| t.kind.clone()) else {
                        continue;
                    };
                    match kind {
                        TermKind::Forall { .. } => {
                            unowned_candidates.insert(current);
                            // A boundary *universal* is still instantiable
                            // soundly: for `q = forall x. phi` the clause
                            // `(!q | phi[t])` is valid in every model, so it
                            // is registered with its propositional guard and
                            // its instances activate only when the branch `q`
                            // is committed.  It is not `unowned`.
                            let var = self.get_or_create_var(current);
                            self.mbqi.add_guarded_quantifier(
                                current,
                                nixie_sat::Lit::pos(var),
                                manager,
                            );
                        }
                        TermKind::Exists { vars, body, .. } => {
                            // A boundary existential still has a sound
                            // *refutation* direction: `not (exists x. D)`
                            // is `forall x. not D`, so the derived universal
                            // is registered with guard `!q_e` (the clause
                            // `q_e | not D[t]` is valid in every model).  The
                            // existential *witness* direction stays unowned
                            // and gates `sat`.
                            let var = self.get_or_create_var(current);
                            let var_names: Vec<(String, nixie_core::sort::SortId)> = vars
                                .iter()
                                .map(|(name, sort)| (manager.resolve_str(*name).to_string(), *sort))
                                .collect();
                            let neg_body = manager.mk_not(body);
                            let derived = manager.mk_forall(
                                var_names.iter().map(|(n, s)| (n.as_str(), *s)),
                                neg_body,
                            );
                            self.mbqi.add_guarded_quantifier(
                                derived,
                                nixie_sat::Lit::neg(var),
                                manager,
                            );
                            unowned_candidates.insert(current);
                        }
                        _ => {
                            for child in nixie_core::ast::get_children(&kind) {
                                stack.push(Visit::Notice(child));
                            }
                        }
                    }
                }
            }
        }

        // Ownership verdict, after the walk: a candidate that was also
        // registered from the asserted spine (present in `visited` at positive
        // polarity) is owned; anything else has no engine.
        if unowned_candidates
            .iter()
            .any(|t| !visited.contains(&(*t, true)))
        {
            self.quant.unowned_quantifier_seen = true;
        }
    }

    /// Record every uninterpreted-function symbol (`Apply.func`) appearing in a
    /// quantifier body, so `purify_numeric_uf_args` can skip abstracting those
    /// functions' numeric arguments (the per-function gate that protects
    /// MBQI/model-certification without suppressing an unrelated function's
    /// purification).
    pub(crate) fn collect_quantifier_funcs(&mut self, body: TermId, manager: &TermManager) {
        for st in nixie_core::ast::collect_subterms(body, manager) {
            if let Some(t) = manager.get(st) {
                if let TermKind::Apply { func, .. } = &t.kind {
                    self.quant.quantifier_uf_funcs.insert(*func);
                }
            }
        }
    }

    /// Register one unconditionally asserted universal, Skolemizing a nested
    /// existential body (`∀x. ∃y. φ(x,y)` → `∀x. φ(x, sk(x))`) first so that
    /// MBQI sees a plain universal.
    pub(crate) fn register_asserted_forall(
        &mut self,
        term: TermId,
        body: TermId,
        triggers: Vec<TermId>,
        manager: &mut TermManager,
    ) {
        let body_is_exists = manager
            .get(body)
            .is_some_and(|t| matches!(t.kind, TermKind::Exists { .. }));

        if body_is_exists {
            #[cfg(feature = "std")]
            {
                // Seeded from the solver-wide counter: a fresh context always
                // starts at `sk!0` / `skf!0`, so two Skolemized quantifiers
                // would otherwise share one witness symbol – a strengthening
                // that can turn `sat` into `unsat`.
                let mut sk_ctx = crate::skolemization::SkolemizationContext::with_first_id(
                    self.quant.next_skolem_id,
                );
                let skolem_result = sk_ctx.skolemize(manager, term);
                self.quant.next_skolem_id = sk_ctx.skolem_count();
                if let Ok(skolemized) = skolem_result {
                    self.mbqi.add_quantifier(skolemized, manager);
                    let _ = self.ematch_engine.register_quantifier(skolemized, manager);

                    // Also collect Skolem function application terms from the
                    // Skolemized body as MBQI candidates.  These terms (e.g.
                    // sk(x)) must appear in the candidate pool so that other
                    // universal quantifiers can be instantiated with them.
                    self.collect_skolem_candidates(skolemized, manager);
                } else {
                    // Skolemization failed – fall back to original
                    self.mbqi.add_quantifier(term, manager);
                    let _ = self.ematch_engine.register_quantifier(term, manager);
                }
            }
            #[cfg(not(feature = "std"))]
            {
                self.mbqi.add_quantifier(term, manager);
                let _ = self.ematch_engine.register_quantifier(term, manager);
            }
        } else {
            self.mbqi.add_quantifier(term, manager);
            // Register with E-matching engine for trigger-based instantiation
            let _ = self.ematch_engine.register_quantifier(term, manager);
        }

        // Collect ground terms from patterns as candidates
        for trigger in triggers {
            self.mbqi.collect_ground_terms(trigger, manager);
        }
    }

    pub(crate) fn emit_assertion_clauses(&mut self, term: TermId, manager: &mut TermManager) {
        self.register_ground_instance_root(term, manager);
        /// Mark the assertion set inconsistent (mirrors the pre-encode
        /// `False` handling at the top of `assert`).
        fn note_false(solver: &mut Solver) {
            if !solver.asserted.has_false_assertion {
                solver.asserted.has_false_assertion = true;
                solver.scopes.trail.push(TrailOp::FalseAssertionSet);
            }
        }

        let mut stack: Vec<(TermId, bool)> = vec![(term, true)];
        while let Some((t, pol)) = stack.pop() {
            let Some(td) = manager.get(t).cloned() else {
                let lit = self.encode(t, manager);
                self.sat.add_clause([if pol { lit } else { lit.negate() }]);
                continue;
            };
            // Order-encoding handoff (Option A stage 2, `bv_unified`): a
            // `distinct` over same-width bit-vectors, asserted as a *fact*
            // at arity above the pairwise threshold, defers to the bitonic
            // sorting-network encoding instead of minting C(n,2) equality
            // atoms here.  Only fact positions are eligible: the network
            // defines the term via free pad wires, which is sound exactly
            // where the assertion pins the term true (see `order.rs`'s
            // module docs).  The unit below is that pin; the spec is built
            // by the unified link pass or falls back to pairwise at
            // `check` entry.
            if pol
                && matches!(td.kind, TermKind::Distinct(_))
                && self.order_distinct_eligible(&td.kind, manager)
            {
                let lit = self.encode_order_distinct_fact(t, &td.kind, manager);
                self.sat.add_clause([lit]);
                continue;
            }
            match td.kind {
                TermKind::True if pol => continue,
                TermKind::False if pol => note_false(self),
                TermKind::True if !pol => note_false(self),
                TermKind::False if !pol => continue,
                TermKind::Not(arg) => stack.push((arg, !pol)),
                TermKind::And(args) if pol => {
                    for &a in args.iter().rev() {
                        stack.push((a, true));
                    }
                }
                TermKind::Or(args) if !pol => {
                    for &a in args.iter().rev() {
                        stack.push((a, false));
                    }
                }
                TermKind::Implies(lhs, rhs) if pol => {
                    // ¬lhs ∨ rhs, as one clause.
                    let mut lits: Vec<Lit> = Vec::with_capacity(2);
                    self.collect_clause_args(lhs, false, manager, &mut lits);
                    self.collect_clause_args(rhs, true, manager, &mut lits);
                    self.sat.add_clause(lits);
                }
                TermKind::Implies(lhs, rhs) if !pol => {
                    // lhs ∧ ¬rhs.
                    stack.push((lhs, true));
                    stack.push((rhs, false));
                }
                TermKind::Or(_) if pol => {
                    // One wide clause over the (flattened) disjuncts.
                    let mut lits: Vec<Lit> = Vec::new();
                    self.collect_clause_args(t, true, manager, &mut lits);
                    self.sat.add_clause(lits);
                }
                TermKind::And(_) if !pol => {
                    // ¬A ∨ ¬B ∨ … over the (flattened) conjuncts.
                    let mut lits: Vec<Lit> = Vec::new();
                    self.collect_clause_args(t, false, manager, &mut lits);
                    self.sat.add_clause(lits);
                }
                _ => {
                    let lit = self.encode(t, manager);
                    self.sat.add_clause([if pol { lit } else { lit.negate() }]);
                }
            }
        }
    }

    /// Collect the literals of the clause for `term` at polarity `pol`,
    /// flattening nested same-polarity `or` (for `pol == true`) / `and` (for
    /// `pol == false`) nodes into the same clause. Leaves go through the full
    /// memoised Tseitin encoder, so shared atoms keep their variables.
    ///
    /// Explicit worklist: the flattening walk must not use native recursion
    /// over user-controlled structure.
    pub(crate) fn collect_clause_args(
        &mut self,
        term: TermId,
        pol: bool,
        manager: &mut TermManager,
        out: &mut Vec<Lit>,
    ) {
        let mut work: Vec<(TermId, bool)> = vec![(term, pol)];
        while let Some((t, p)) = work.pop() {
            let flatten = manager.get(t).and_then(|td| {
                Some(match (&td.kind, p) {
                    (TermKind::Or(args), true) => args.clone(),
                    (TermKind::And(args), false) => args.clone(),
                    _ => return None,
                })
            });
            match flatten {
                Some(args) => {
                    for &a in args.iter().rev() {
                        work.push((a, p));
                    }
                }
                None => {
                    let lit = self.encode(t, manager);
                    out.push(if p { lit } else { lit.negate() });
                }
            }
        }
    }
}
