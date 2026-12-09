//! Lazy array-theory axiom instantiation for the CDCL(T) loop.
//!
//! The syntactic pre-checks in [`super::check_array`] recognise a fixed set of
//! definite array conflicts, but they cannot decide the general case – e.g. a
//! read-over-write at a *provably different* index (`i != j` forcing
//! `select(store(a,i,v),j) = select(a,j)`), or extensionality on a disequality
//! between two array variables.  Left to the raw SAT core those atoms are free
//! Booleans, which risks a spurious `Sat`.
//!
//! This module supplies the missing decision power as a *lazy* refinement loop
//! driven from [`super::Solver::check`]: whenever the CDCL(T) core proposes a
//! candidate model, [`Solver::instantiate_array_axioms`] inspects the array
//! terms in that model and asserts every axiom instance the candidate needs,
//! then asks the core to re-solve.  The families and – crucially – *when each
//! fires* (mirroring Z3's `theory_array` / `theory_array_full`):
//!
//!   * **Read-over-write** – for every observed `select(store(b,i,v), j)`
//!     (directly or through an asserted `B = store(b,i,v)` alias):
//!     `select(store(b,i,v),j) = ite(i = j, v, select(b,j))`, flat-encoded.
//!     Observed reads are instantiated eagerly (bounded by the input);
//!     synthetic reads of the upward closure below are model-filtered.
//!   * **Upward read-over-write** (Z3 `set_prop_upward` + `instantiate_axiom2b`)
//!     – for a *connected* store chain (one an input array equality compares),
//!     every index read anywhere below a link is lifted one level at a time
//!     through the whole chain, as unguarded facts where the alias is a
//!     level-0 unit.  This is what refutes the `storeinv` family: the asserted
//!     chain equality must agree with the base reads pointwise.
//!   * **Extensionality** – a witness index `k` (fresh but *deterministic* per
//!     unordered pair) with `a = b ∨ select(a,k) != select(b,k)`, minted ONLY
//!     for a *separated* pair (Z3 `new_diseq_eh`): an input-asserted array
//!     disequality, a pair the finished search proved disequal in EUF, or a
//!     pair whose equality atom the candidate model assigned false.  A pair
//!     nothing separates is free to be equal in the model. Bool and bit-vector
//!     domains with at most eight values instead use the disjunction over every
//!     concrete index. Minting a witness for an unseparated pair used to unfold whole store chains per chain link per
//!     round (the deep `swap` / `storecomm` timeouts).
//!   * **Interface equality atoms** (Z3 `mk_interface_eqs`) – for arrays that
//!     appear in a cross-theory position (arguments of uninterpreted
//!     applications like `g(a)` / `sk(a1,a2)`, or `select` indices), the pair's
//!     equality atom is encoded so CDCL must decide the arrangement; a false
//!     decision lands the pair in the separation set above next round.  This
//!     is how a disequality derived through congruence (`g(a) != g(b)` forcing
//!     `a != b` with no equality atom in the input) reaches its witness – the
//!     Stump-Barrett-Dill-Levitt `array_incompleteness1` case.
//!   * **Select congruence / write-index congruence** – `a = b ⇒
//!     select(a,j) = select(b,j)` for INPUT equality atoms only: lemmas this
//!     module asserts re-contain the same `Eq` atoms, and re-firing off those
//!     copies multiplies reads without bound.  EUF congruence closure already
//!     carries the consequence for every asserted equality whose select terms
//!     exist; these clauses exist to materialise the reads that do not.
//!
//! Every asserted instance is a theorem of the (extensional) array theory, so
//! adding it never changes satisfiability – it only removes models that violate
//! array semantics.  Instances are deduplicated by their interned lemma term
//! id and each family's candidate set is finite, so the refinement loop in
//! `check` terminates: each round either asserts/encodes something new or
//! reports that the candidate model is a genuine array model (recorded as
//! [`Solver::array_axioms_saturated`] for the Context-level honesty gate).
//!
//! Reference: Z3's `src/smt/theory_array.cpp`, `theory_array_full.cpp`, and
//! `theory_array_base.cpp` (`mk_interface_eqs`, `new_diseq_eh`,
//! `set_prop_upward`).

use crate::prelude::*;
use nixie_core::SortKind;
use nixie_core::ast::{TermId, TermKind, TermManager, get_children};
use nixie_core::sort::SortId;
use nixie_sat::LBool;

use super::{EvalVal, Solver};
use nixie_theories::array::provably_distinct_indices;

mod finite_domains;
use finite_domains::{build_cardinality_refutations, enumerable_index_values};
mod store_pairs;
use store_pairs::build_store_congruence;

/// Safety valve on the number of distinct array-axiom instances asserted across
/// a single `check`.  Deduplication is the real termination mechanism; this cap
/// only guards against pathological growth (deeply nested store chains crossed
/// with many array pairs) so a malformed input cannot make the refinement loop
/// consume unbounded memory.  Realistic array benchmarks add a handful of
/// instances.
const MAX_ARRAY_AXIOM_INSTANCES: usize = 20_000;

/// Per-`check` budget on demanded extensionality pairs. One obligation per
/// unordered pair is sufficient: a deterministic witness for larger domains,
/// or the complete finite-index disjunction for small ones. This bounds how
/// many DISTINCT pairs can demand a new obligation within a single check.  A pair that is genuinely separated but
/// witnessless because the budget tripped leaves the candidate model
/// unable to justify its `a != b` through a differing read – the round
/// then must NOT count as saturated, so exhaustion forces
/// [`Solver::array_axioms_saturated`] to `false` and the Context-level
/// honesty gate answers `Unknown` instead of printing a model whose array
/// disequality has no witness.  (The measured `memory`-alias cascade
/// needs ~2 witnesses per round; 256 covers every real input the fuzzer
/// and the standing corpora produce, and the bound exists for the
/// adversarial closure, not the realistic ones.)
pub(super) const MAX_ARRAY_WITNESS_PAIRS: usize = 256;

/// Witness-mint bookkeeping for one `check` (see
/// [`MAX_ARRAY_WITNESS_PAIRS`]).
#[derive(Debug, Default)]
pub(super) struct WitnessBudget {
    /// Distinct extensionality obligations charged in this check (across rounds).
    pub(super) used: usize,
    /// Set when a mint was REFUSED by the cap: the caller must treat the
    /// refinement as unsaturated.
    pub(super) exhausted: bool,
}

impl Solver {
    /// Discover arrays below every ground operator, including opaque UF and BV
    /// applications. The encoder's Boolean spine does not visit their operands.
    /// Use the same binder boundary as the axiom collector: bound reads only
    /// acquire ground semantics when their instances are encoded.
    pub(super) fn mark_array_ops(&mut self, root: TermId, manager: &TermManager) {
        if self.arrays.has_array_ops {
            return;
        }
        // Proven-free subtree skipping (see `array_free_memo`): a node
        // whose completed walk found no array op makes its whole subtree
        // skippable, so the first assertion over a shared meganode prefix
        // pays the walk and its siblings look it up.
        let proven = self.arrays.array_free_memo.borrow();
        let mut stack = vec![root];
        let mut seen = FxHashSet::default();
        while let Some(term) = stack.pop() {
            if proven.contains(&term) {
                continue;
            }
            if !seen.insert(term) {
                continue;
            }
            let Some(data) = manager.get(term) else {
                continue;
            };
            if matches!(data.kind, TermKind::Select(..) | TermKind::Store(..))
                || is_array_sorted(term, manager)
            {
                // Restored from the push snapshot together with the roots.
                self.arrays.has_array_ops = true;
                return;
            }
            if !matches!(data.kind, TermKind::Forall { .. } | TermKind::Exists { .. }) {
                stack.extend(get_children(&data.kind));
            }
        }
        // Completed without finding: every visited node is proven free by
        // this walk's exact semantics (quantifier-blocked children never
        // descend, so a cached node certifies only what the walk checked –
        // skipping it later is identical to re-walking it).
        drop(proven);
        self.arrays
            .array_free_memo
            .borrow_mut()
            .extend(seen.iter().copied());
    }

    /// One round of lazy array-axiom instantiation against the current candidate
    /// model.  Returns `true` when at least one new ground array lemma was
    /// asserted to the SAT core – in which case the caller must re-solve – and
    /// `false` when the candidate model already satisfies every applicable
    /// axiom instance (so the reported `Sat` is trustworthy for the array
    /// atoms).
    pub(super) fn instantiate_array_axioms(&mut self, manager: &mut TermManager) -> bool {
        if self.arrays.array_axiom_instances.len() >= MAX_ARRAY_AXIOM_INSTANCES {
            // Budget exhausted: NOT a fixpoint.  The caller must not mark the
            // refinement saturated (`array_axioms_saturated` stays `false` so
            // the Context honesty gate keeps guarding a `Sat` verdict).
            self.arrays.array_witness_budget_exhausted = true;
            return false;
        }

        // ======== Phase 1: collect array structure ========
        // Walk both the user assertions and every axiom instance asserted so
        // far, so selects introduced by earlier read-over-write / extensionality
        // lemmas seed further instantiation (saturation).
        let mut collected = ArrayStructure::default();
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        for &root in &self.asserted.assertions {
            collect_array_structure(root, true, manager, &mut visited, &mut collected);
        }
        for &root in self.arrays.array_axiom_instances.iter() {
            collect_array_structure(root, false, manager, &mut visited, &mut collected);
        }

        // Quantifier instances are conditional on their owning quantifier.
        // Discover their terms, but never promote a conditional equality or
        // disequality to an asserted fact. Sort roots for deterministic emission.
        let mut instance_roots: Vec<_> = self.quant.ground_instance_roots.iter().copied().collect();
        instance_roots.sort_unstable();
        for root in instance_roots {
            collect_array_structure_with_asserted(
                root,
                false,
                false,
                manager,
                &mut visited,
                &mut collected,
            );
        }

        // A class read-over-write guard (Phase 2.45) is not an equality the
        // formula asks about; see `ArrayState::class_row_guards`.
        if !self.arrays.class_row_guards.is_empty() {
            let guards = &self.arrays.class_row_guards;
            let input = &collected.input_eq_pairs;
            collected.eq_pairs.retain(|&(a, b)| {
                let key = unordered_pair(a, b);
                input.contains(&key) || !guards.contains(&key)
            });
        }

        // A `store` alone still has its self-read `select(store(a, i, v), i) =
        // v` to give: two stores that meet only through another theory –
        // `b = (mk (store X 1 "x"))` and `b = (mk (store X 1 "y"))`, whose
        // arrays the datatype theory's injectivity merges – contradict only
        // through it, and with no read, no array equality and no array
        // disequality in the formula the family was never reached: the search
        // answered `sat` (issue #191). Z3 asserts the axiom for every `store`
        // it internalizes.
        if collected.selects.is_empty()
            && collected.eq_pairs.is_empty()
            && collected.distinct_atoms.is_empty()
            && collected.interface_arrays.len() < 2
            && collected.store_apps.is_empty()
        {
            return false;
        }

        // ======== Phase 1.2: aliases another theory derived ========
        // A read `select(a, i)` whose array is neither a syntactic store nor
        // an *asserted* alias may still be one store in the live equality
        // state: the datatype theory merges a record's field selector with
        // the constructor's array when the record is equated with a
        // constructor term (`r = (@r (@f (store (store b 1 7) 2 8)))`), and
        // nothing in the formula states `(@f r) = store(...)`. Reading at the
        // inner store's index then went `unknown`: one level of read-over-
        // write is decided by the syntactic check, the chain never is. The
        // merge is recorded as an alias – a *guarded* one, never an asserted
        // fact, since a merge in the current branch need not survive the
        // search – and the alias path below unfolds the chain under its guard.
        {
            let selects: Vec<(TermId, TermId, TermId)> = collected.selects.clone();
            for (_, array, _) in selects {
                if as_store(array, manager).is_some() || collected.aliases.contains_key(&array) {
                    continue;
                }
                let Some(na) = self.euf.term_to_node(array) else {
                    continue;
                };
                for &store in &collected.store_apps {
                    if store == array {
                        continue;
                    }
                    if let Some(nb) = self.euf.term_to_node(store)
                        && self.euf.are_equal_immutable(na, nb)
                    {
                        collected.aliases.entry(array).or_default().push(store);
                        break;
                    }
                }
            }
        }

        // ======== Phase 1.5: array-pair separation (the Z3 `new_diseq_eh`
        // analogue) ========
        // A pair of arrays needs an extensionality witness exactly when they
        // are *separated* – asserted disequal by the input, proven disequal in
        // the live EUF state of the search that just finished, or assigned a
        // `false` equality atom by the candidate model.  This MUST be computed
        // before any `encode` / `add_clause` below: asserting clauses
        // backtracks the SAT core to root, which invalidates the saved model
        // the query reads.
        //
        // The separation universe is the `Eq` atoms seen anywhere (input or
        // lemma – a lemma-borne atom the model falsified still names a pair
        // the search cares about) PLUS the interface pairs.  Base `(array,
        // store-of-that-array)` pairs are deliberately NOT queried: the
        // select-congruence clauses over those pairs re-contain their `Eq`
        // atom, SAT satisfies the implication by deciding the atom false, and
        // reading that free decision back as a *demanded* separation mints
        // witnesses for every chain link of every store chain – the cascade
        // this rework exists to kill.
        let mut interface_pairs: Vec<(TermId, TermId)> = Vec::new();
        {
            let mut interface_arrays = collected.interface_arrays.clone();
            interface_arrays.sort_by_key(|t| t.raw());
            interface_arrays.dedup();
            let mut i = 0;
            while i < interface_arrays.len() {
                let mut j = i + 1;
                while j < interface_arrays.len() {
                    let (a, b) = (interface_arrays[i], interface_arrays[j]);
                    j += 1;
                    if let (Some(da), Some(db)) = (manager.get(a), manager.get(b))
                        && da.sort == db.sort
                    {
                        interface_pairs.push((a, b));
                    }
                }
                i += 1;
            }
        }
        // The pairs a separation can be *demanded* for: an equality atom
        // the input states, an interface pair, or the base of a store a
        // variable is asserted equal to. An equality atom that only a lemma
        // carries – the `(= S1 S2)` of a store-congruence instance between two
        // links of two store chains – is not one: the search may assign it
        // false in the branch that just finished, and a witness minted for
        // every such pair unfolds both chains at a fresh index, per pair of
        // links, per round – the n^2 witnesses and n^3 reads that made two
        // twelve-store chains over one base a minute of search (z3: 17 ms).
        // Such an atom is either forced true by its lemma (then no witness is
        // wanted) or free (then the input constrains nothing through it, and
        // the input's own pairs carry every consequence). Z3's `new_diseq_eh`
        // fires on the atoms the core asserts and on `mk_interface_eqs`
        // pairs, on nothing else.
        let aliased_stores: FxHashSet<TermId> =
            collected.aliases.values().flatten().copied().collect();
        let mut demanded: FxHashSet<(TermId, TermId)> = collected.input_eq_pairs.clone();
        demanded.extend(interface_pairs.iter().map(|&(a, b)| unordered_pair(a, b)));
        for &(base, result) in &collected.store_base_pairs {
            if aliased_stores.contains(&result) {
                demanded.insert(unordered_pair(base, result));
            }
        }
        let mut separated_pairs: FxHashSet<(TermId, TermId)> =
            collected.asserted_diseq_pairs.clone();
        // Demand filters the pairs the refinement collected; it adds none.
        // Walking the demand set itself minted a witness for every store a
        // bounded unrolling offers against its base – each step's
        // `x' = store(x, i, v)` disjunct is an alias – and a five-step
        // token ring spent the whole instance budget on them (issue #191).
        for &(a, b) in collected.eq_pairs.iter().chain(interface_pairs.iter()) {
            let key = unordered_pair(a, b);
            if separated_pairs.contains(&key) || !demanded.contains(&key) {
                continue;
            }
            if self.array_pair_separation(a, b, manager) != PairSeparation::None {
                separated_pairs.insert(key);
            }
        }

        // ======== Phase 2: build candidate ground axiom instances ========
        // Build extensionality first so its *complete* finite-disjunction
        // clauses can tell `build_read_over_write` which arrays need no eager
        // chain unfolding (the lever for deep `storecomm` chains).
        let mut candidates: Vec<TermId> = Vec::new();
        let mut reverse_demands: Vec<ReverseDemand> = Vec::new();
        // The array equalities the candidate of this round decides TRUE: the
        // only ones whose reverse clause is built at all.
        let decided_true: FxHashSet<TermId> = self
            .atoms
            .term_to_var
            .iter()
            .filter(|(_, var)| self.sat.model_value(**var) == LBool::True)
            .map(|(&term, _)| term)
            .collect();
        let mut cross_pairs: Vec<(TermId, TermId)> = Vec::new();
        build_cardinality_refutations(manager, &collected, &mut candidates);
        let mut budget = WitnessBudget {
            used: self.arrays.array_witness_mints,
            exhausted: false,
        };
        // Derived equality atoms need read consequences only when the
        // candidate actually equates their operands. Expanding false
        // antecedents feeds synthetic store/base pairs back into the witness
        // vocabulary and causes unbounded-looking refinement cascades. Every
        // emitted consequence remains guarded; a later candidate that makes
        // another equality true is checked on the next round.
        let mut congruence_pairs = collected.input_eq_pairs.clone();
        for &(a, b) in &collected.eq_pairs {
            if let (Some(na), Some(nb)) = (self.euf.term_to_node(a), self.euf.term_to_node(b))
                && self.euf.are_equal_immutable(na, nb)
            {
                congruence_pairs.insert(unordered_pair(a, b));
            }
        }
        let no_eager = build_extensionality_and_congruence(
            manager,
            &collected,
            &separated_pairs,
            &interface_pairs,
            ReadCongruence {
                pairs: &congruence_pairs,
                euf: Some(&self.euf),
            },
            &self.arrays.array_axiom_instances,
            &mut candidates,
            &mut budget,
            &mut reverse_demands,
            &decided_true,
        );
        // Built only for the equalities the candidate decided TRUE (the
        // merge is on the table, and the clause either refutes it or carries
        // its cell agreements); asserted here.
        for demand in reverse_demands {
            candidates.extend(demand.clauses);
            cross_pairs.extend(demand.cross_pairs);
        }
        self.arrays.array_witness_mints = budget.used;
        if budget.exhausted {
            self.arrays.array_witness_budget_exhausted = true;
        }
        let mut ssc_premise_pairs: Vec<(TermId, TermId)> = Vec::new();
        build_store_congruence(manager, &collected, &mut candidates, &mut ssc_premise_pairs);
        // Trichotomy for the premise pairs (lazy A1 for lemma-borne atoms:
        // the assertion walk structurally cannot see them): the congruence
        // premises, and the index pairs a finite-disjunction reverse clause
        // compares across the two chains.
        for (l, r) in &ssc_premise_pairs {
            self.emit_collision_trichotomy(*l, *r, manager);
        }
        for (l, r) in &cross_pairs {
            self.emit_collision_trichotomy(*l, *r, manager);
        }
        // The upward closure runs FIRST: it defines synthetic reads one
        // chain level at a time, and the reads it defines must not also pay a
        // full flat chain-unfold in `build_read_over_write` (that duplication
        // is what made deep `storeinv` sat goals re-solve a formula several
        // times the size of the input).  Its candidates are a SEPARATE list:
        // they are model-filtered in Phase 3 (see the note there), unlike the
        // observed-read families.
        let mut upward_candidates: Vec<TermId> = Vec::new();
        let upward_defined =
            build_connected_upward_read_over_write(manager, &collected, &mut upward_candidates);
        let mut witness_row_candidates: Vec<TermId> = Vec::new();
        build_read_over_write(
            manager,
            &collected,
            &no_eager,
            &upward_defined,
            &mut candidates,
            &mut witness_row_candidates,
        );
        // Witness-borne read-over-write joins the upward list in the
        // model-filtered assertion path (see the routing note in
        // `build_read_over_write`).
        upward_candidates.extend(witness_row_candidates);
        // Array-congruence at store-chain write indices: for an inline array
        // equality `(= A B)` whose store chain exposes write indices, assert
        // the theorem `(= A B) => (= (select A i) (select B i))` per write index.
        // This is entailed by the array theory (it can change no verdict), but
        // it materialises `select(var, store_idx)` atoms the lazy
        // read-over-write pass never creates when the array variable is
        // unread at the store index -- the ingredient a conditional
        // `(= (store...) var)` inside an `ite` needs to propagate its
        // read-over-write consequences (the `cvc/read8` shape).  Gated to
        // INPUT atoms only: lemmas this module asserted (an extensionality
        // witness clause, a congruence implication) carry the same `Eq`
        // syntactically, and re-firing write-index congruence off those
        // copies multiplies reads without bound -- the closure growth that
        // stalled the refinement loop on deep `swap` / `storecomm` chains.
        build_equality_read_congruence(manager, &collected, &mut candidates);
        // Axiom 1, eagerly (Z3 `assert_store_axiom1_core`): every store's
        // self-read.  See `build_store_self_reads` for why this family is
        // what makes an equality-only contradiction reachable at all.
        build_store_self_reads(manager, &collected, &mut candidates);

        // ======== Phase 2.4: constant-array reads ========
        // `select((as const S) v, i) = v` for every observed read of a
        // constant-function array.  The axiom holds for every index, so a
        // unit per read is exact (no guard, no witness); it is what makes a
        // stored value visible when the model reads the array (Z3 rewrites
        // this select away entirely at internalization – see
        // `th_rewriter::mk_select`'s `is_const` folding – the unit here is
        // the lazy-lemma equivalent).  Reads of a variable EQUAL to a const
        // array chain through the eq-pair select-congruence lemmas, and
        // store-over-const bases through the read-over-write family.
        //
        // A read of an array the search merged with a constant array – by a
        // chain of variable equalities (`c = store(a, 1, 5)`, `c = b`,
        // `b = K 0`) or through another theory (a record field) – is a read
        // of the constant too: Z3's array theory asserts the axiom for every
        // `select` parent of a class that holds a `const` (`add_parent_select`
        // / `instantiate_select_const_axiom`). The eq-pair congruence above
        // never carried the read that far: a level-0 alias skips it, and a
        // pair with no read of its own has no index to copy. The read then
        // contradicted nothing, the search kept `select(store(a,1,5), 1) = 5`
        // beside `store(a,1,5) = K 0`, and the model check answered `unknown`.
        // The lemma is guarded by the equality, so it holds in every branch;
        // the guard is a class read-over-write guard (Phase 2.45).
        let const_nodes: Vec<(TermId, TermId, _)> = {
            let mut v: Vec<(TermId, TermId)> = collected
                .const_arrays
                .iter()
                .map(|(&k, &val)| (k, val))
                .collect();
            v.sort_by_key(|&(k, _)| k.raw());
            v.into_iter()
                .filter_map(|(k, val)| self.euf.term_to_node(k).map(|n| (k, val, n)))
                .collect()
        };
        for &(sel_term, array, _index) in &collected.selects {
            if let Some(&value) = collected.const_arrays.get(&array) {
                candidates.push(manager.mk_eq(sel_term, value));
                continue;
            }
            let Some(na) = self.euf.term_to_node(array) else {
                continue;
            };
            if let Some(&(konst, value, _)) = const_nodes
                .iter()
                .find(|&&(_, _, nk)| self.euf.are_equal_immutable(na, nk))
            {
                self.arrays
                    .class_row_guards
                    .insert(unordered_pair(array, konst));
                let merged = manager.mk_eq(array, konst);
                let read = manager.mk_eq(sel_term, value);
                candidates.push(manager.mk_implies(merged, read));
            }
        }

        // ======== Phase 2.45: read-over-write across a merged class ========
        // Z3's axiom 2 is asserted for every `select` parent of a class and
        // every `store` in it (`add_parent_select` / `assert_store_axiom2`):
        // `A = store(B, i, v) => i = j \/ select(A, j) = select(B, j)`.
        // The families above reach a store through syntax or through a
        // variable's alias (Phase 1.2), but a read whose array is itself a
        // store, `select(store(C, 1, x), 1)`, never reaches a second store the
        // search merged it with, `store(B, 3, y)` – a lasso closes a queue onto
        // a store chain over itself, and the datatype theory merges two such
        // chains. The search then kept `B[1]` apart from the merged array's
        // `[1]`, which no array is, and the model check answered `unknown`
        // (issue #191). The new read of `B` seeds the next round, as Z3's
        // does.
        //
        // Two forms, by where the chains meet. Chains written over a datatype
        // field meet through the datatype theory, which no array family sees:
        // there the lemma is guarded by the merge, a fresh atom the search
        // decides – a clause it propagates both ways, so a read that
        // disagrees rules the merge out before it is made (the lasso queries
        // behind #191 settle only so). Elsewhere the instance is Z3's own,
        // `i = j \/ select(store(B, i, v), j) = select(B, j)`: keyed by the
        // store and the index, valid unguarded, carried to `select(A, j)` by
        // congruence. A guard atom per array, store and read there gave a
        // bounded unrolling – every step offers several stores over the last
        // step's array – thousands of atoms, and the witnesses their
        // disequalities demanded spent the whole instance budget.
        //
        // Each entry is `(probe, instance)`. The model filter evaluates the
        // probe, `i = j \/ A[j] = B[j]` over the search's own read: the
        // unguarded instance alone always reads true – the model reads the
        // store and its base from one array value.
        let mut class_row: Vec<(TermId, TermId)> = Vec::new();
        {
            let mut stores_by_class: FxHashMap<u32, Vec<TermId>> = FxHashMap::default();
            let mut store_apps: Vec<TermId> = collected.store_apps.to_vec();
            store_apps.sort_by_key(|t| t.raw());
            store_apps.dedup();
            for store in store_apps {
                if let Some(node) = self.euf.term_to_node(store) {
                    stores_by_class
                        .entry(self.euf.find_immutable(node))
                        .or_default()
                        .push(store);
                }
            }
            for &(sel_term, array, index) in &collected.selects {
                let Some(na) = self.euf.term_to_node(array) else {
                    continue;
                };
                let Some(stores) = stores_by_class.get(&self.euf.find_immutable(na)) else {
                    continue;
                };
                for &store in stores {
                    // A read of the store itself is the read-over-write
                    // family's; one of a variable's alias is the alias path's;
                    // one of a chain over the same base is the chain families'
                    // (finite-disjunction extensionality, the swap rules) –
                    // each reads through the whole chain already, and a pair
                    // of twelve-deep chains took minutes to settle when this
                    // family crossed their levels.
                    if store == array
                        || chain_root(array, manager) == chain_root(store, manager)
                        || is_alias_pair(array, store, &collected.aliases)
                        || is_alias_pair(store, array, &collected.aliases)
                    {
                        continue;
                    }
                    let Some((base, at, _)) = as_store(store, manager) else {
                        continue;
                    };
                    let through = manager.mk_select(base, index);
                    let same_index = manager.mk_eq(at, index);
                    let read = manager.mk_eq(sel_term, through);
                    if field_rooted(array, manager) || field_rooted(store, manager) {
                        self.arrays
                            .class_row_guards
                            .insert(unordered_pair(array, store));
                        let merged = manager.mk_eq(array, store);
                        let apart = manager.mk_not(merged);
                        let lemma = manager.mk_or(vec![apart, same_index, read]);
                        class_row.push((lemma, lemma));
                    } else {
                        let probe = manager.mk_or(vec![same_index, read]);
                        let here = manager.mk_select(store, index);
                        let at_store = manager.mk_eq(here, through);
                        class_row.push((probe, manager.mk_or(vec![same_index, at_store])));
                    }
                }
            }
        }

        // ======== Phase 2.5: interface-equality atoms (Z3
        // `mk_interface_eqs`) ========
        // For every pair of *interface* arrays (cross-theory arguments, ite
        // operands, select indices) whose equality atom is not yet encoded,
        // encode it so the next search must decide the pair's arrangement.  A
        // `true` decision merges the arrays in EUF (congruence then
        // propagates / conflicts as usual); a `false` decision records the
        // disequality, and the *next* refinement round's separation query
        // mints the extensionality witness the pair then requires.  Encoding
        // an atom adds no clause of its own, so this phase reports progress
        // through `interface_atoms_encoded` and forces the re-solve from
        // there -- without it the loop would accept a candidate model built
        // while the fresh atoms sat unassigned.
        let mut interface_atoms_encoded: usize = 0;
        for &(a, b) in &interface_pairs {
            let key = unordered_pair(a, b);
            if separated_pairs.contains(&key) {
                // Already separated: the witness clause covers the atom, and
                // Z3 skips `is_diseq` pairs here too.
                continue;
            }
            let atom = manager.mk_eq(a, b);
            if self.atoms.term_to_var.contains_key(&atom) {
                continue;
            }
            let _ = self.encode(atom, manager);
            debug_assert!(self.atoms.term_to_var.contains_key(&atom));
            interface_atoms_encoded += 1;
        }

        // ORIGIN TRACE: dump the candidate list tagged by which builder ran.
        // ======== Phase 3: filter (dedup) and assert ========
        // Deduplication (by interned lemma term) is the real limiter: every
        // candidate below is a *theorem* of the array theory, so asserting it
        // never changes satisfiability, and the candidate set is bounded by
        // the input structure (observed reads × their store chains, plus the
        // gated families above).
        //
        // The previous per-candidate model-satisfaction filter ("skip an
        // instance the candidate model already evaluates to true") drip-fed
        // read-over-write clauses into the core: a flat clause whose guard
        // the model currently falsifies is `true` in the model, gets skipped,
        // and only re-appears – one or two at a time – in later rounds after
        // the search moves the offending index.  Deep chains paid one full
        // re-solve per store level (the depth-60 `storecomm` family needed 60
        // rounds and timed out); Z3 pays one *assertion* per level inside a
        // single search. Asserting the whole bounded batch at once matches
        // that cost shape.
        let mut to_add: Vec<TermId> = Vec::new();
        {
            let model = self.outcome.model.as_ref();
            for &inst in &candidates {
                if self.arrays.array_axiom_instances.contains(&inst) {
                    continue;
                }
                // Upward-closure instances keep the model filter: they are
                // SYNTHETIC reads (no input atom mentions them), their count
                // grows with chain depth x closed index set rather than with
                // the input, and on satisfiable deep-chain goals almost every
                // `i = j` guard is falsified by the model that eventually
                // survives – asserting them all up front costs a re-solve
                // over a formula many times the input (the depth-10
                // `storeinv` sat side went from milliseconds to 16 s).  The
                // drip-feeding risk that motivated removing the filter for
                // observed reads does not apply the same way here: a skipped
                // upward instance only re-appears when the model actually
                // puts `i = j`, which is exactly when it is needed.
                to_add.push(inst);
            }
            for &inst in &upward_candidates {
                if self.arrays.array_axiom_instances.contains(&inst) {
                    continue;
                }
                // Upward-closure instances keep the model filter: they are
                // SYNTHETIC reads (no input atom mentions them), their count
                // grows with chain depth x closed index set rather than with
                // the input, and on satisfiable deep-chain goals almost every
                // `i = j` guard is falsified by the model that eventually
                // survives – asserting them all up front costs a re-solve
                // over a formula many times the input (the depth-10
                // `storeinv` sat side went from milliseconds to 16 s).  A
                // skipped upward instance only re-appears when the model
                // actually commits `i = j` – exactly when it is needed.
                if let Some(m) = model
                    && matches!(
                        self.eval_in_model(inst, m, manager, 0),
                        Some(EvalVal::Bool(true))
                    )
                {
                    continue;
                }
                to_add.push(inst);
            }
            // The class read-over-write instances (Phase 2.45), filtered by
            // their probes; an unguarded instance is one per store and index,
            // however many reads of the class ask for it.
            let mut class_row_added: FxHashSet<TermId> = FxHashSet::default();
            for &(probe, inst) in &class_row {
                if self.arrays.array_axiom_instances.contains(&inst)
                    || class_row_added.contains(&inst)
                {
                    continue;
                }
                if let Some(m) = model
                    && matches!(
                        self.eval_in_model(probe, m, manager, 0),
                        Some(EvalVal::Bool(true))
                    )
                {
                    continue;
                }
                class_row_added.insert(inst);
                to_add.push(inst);
            }
        }

        let mut added = interface_atoms_encoded > 0;
        for inst in to_add {
            if self.arrays.array_axiom_instances.len() >= MAX_ARRAY_AXIOM_INSTANCES {
                break;
            }
            // `insert` returns false if this exact instance is already tracked
            // (it may appear twice within one candidate batch).
            if !self.arrays.array_axiom_instances.insert(inst) {
                continue;
            }
            // Journal the instance so a `pop` retracts the dedup entry together
            // with the lemma clause the SAT core drops: keeping the entry would
            // silently suppress an axiom a later scope still needs.
            self.scopes
                .trail
                .push(super::trail::TrailOp::ArrayAxiomInstanceAdded { term: inst });
            let lit = self.encode(inst, manager);
            let _ = self.sat.add_clause([lit]);
            self.statistics.array_lemma_instances =
                self.statistics.array_lemma_instances.saturating_add(1);
            if tracing::enabled!(target: "nixie_solver::arrays", tracing::Level::DEBUG) {
                use nixie_core::smtlib::Printer;
                let p = Printer::new(manager);
                tracing::debug!(target: "nixie_solver::arrays", "ARRAY-LEMMA: {}", p.print_term(inst));
            }
            added = true;
        }

        added
    }

    /// Whether the two array terms are separated in the search that just
    /// finished: PROVEN disequal in the live EUF state (an asserted-atom
    /// disequality or a congruence-derived one – Z3's `new_diseq_eh`), or
    /// assigned a `false` equality atom by the candidate model.  This is the
    /// demand signal for the extensionality witness: a pair that is separated
    /// *needs* a concrete differing index, which is exactly what the witness
    /// clause supplies.  A pair that is not separated is free to be equal in
    /// the model, so the witness adds nothing but cost.
    ///
    /// Must be called before this round asserts anything: `add_clause`
    /// backtracks the SAT core to root, which drops the saved model the
    /// atom-value query reads.
    fn array_pair_separation(
        &self,
        a: TermId,
        b: TermId,
        manager: &mut TermManager,
    ) -> PairSeparation {
        if let (Some(na), Some(nb)) = (self.euf.term_to_node(a), self.euf.term_to_node(b))
            && self.euf.are_proven_disequal(na, nb)
        {
            return PairSeparation::Euf;
        }
        let atom = manager.mk_eq(a, b);
        if let Some(&var) = self.atoms.term_to_var.get(&atom)
            && self.sat.model_value(var).is_false()
        {
            // Only an *entailed* falsity (assigned at the root level: unit
            // propagation from level-0 clauses) is a durable demand for an
            // extensionality witness.  A branch-committed falsity can be
            // retracted by the next backtrack, and this module's witness
            // clauses PERSIST at the root – so reading every branch commit
            // as a demand mints witnesses for atoms the search keeps
            // flipping (the measured `memory`-alias engine: store-
            // congruence premise atoms between chain links are satisfied
            // VACUOUSLY false by phase, and each was spawning witness
            // reads whose re-flattening dominated the refinement loop).
            // Z3's `new_diseq_eh` fires on in-search disequality
            // assertions whose propagation is *incremental*; the
            // round-based equivalent of "durable" is exactly level 0.
            // SOUNDNESS: an AtomFalse pair no longer gets a witness clause
            // it would only have gotten for a transient reason; a pair
            // whose disequality is *decided* in the final accepting
            // candidate is either entailed (level 0, covered) or its
            // branch commit survives to that candidate, whose model then
            // needs the differing read – that need re-surfaces every round
            // this pair is queried, and a level>0 commit that STICKS
            // across the loop's root-backtracking re-asserts itself until
            // the propagation reaches level 0.
            if self.sat.trail().level(var) == 0 {
                return PairSeparation::AtomFalse;
            }
        }
        PairSeparation::None
    }
}

/// A resolved (direct- or alias-chain) store write map: `(base_array,
/// entries, guard_aliases)`.  `entries` is the outermost-write-wins
/// `{index -> value}` map; `guard_aliases` is the list of `(var, store_term)`
/// equalities traversed to resolve an aliased variable (empty for a direct
/// chain).  Factored into a type alias to keep [`aliased_store_map`]'s
/// signature under `clippy::type_complexity`.
type StoreMap = (TermId, Vec<(TermId, TermId)>, Vec<(TermId, TermId)>);

/// Array terms and (dis)equalities gathered from a term-graph walk.
#[derive(Default)]
struct ArrayStructure {
    /// `(select_term, array_operand, index)` for every `select` encountered.
    selects: Vec<(TermId, TermId, TermId)>,
    /// Select terms reachable from the USER assertions (as opposed to from
    /// axiom instances this module asserted earlier).  A read whose select
    /// term is NOT in here is *synthetic* – it exists only because some
    /// lemma minted it (an extensionality witness read, an else-clause base
    /// read, an equality-congruence copy at a write index) – and its
    /// read-over-write content is instantiated model-based (see the routing
    /// in [`build_read_over_write`]).
    input_selects: FxHashSet<TermId>,
    /// Unordered array-sorted equality atoms `(a, b)` (`a != b` syntactically).
    eq_pairs: Vec<(TermId, TermId)>,
    /// Ground distinct atoms with array operands, for exact finite pigeonholes.
    distinct_atoms: Vec<TermId>,
    /// The subset of [`ArrayStructure::eq_pairs`] whose `Eq` atom occurs in
    /// the *user assertions* (as opposed to inside a lemma this module
    /// asserted earlier).  Instantiation families that exist to make a
    /// specific input shape decidable – write-index read congruence for
    /// conditional inline equalities – must not re-fire off lemma-borne
    /// copies of the same `Eq`, which only re-seeds the closure.
    input_eq_pairs: FxHashSet<(TermId, TermId)>,
    /// Unordered array pairs `(a, b)` for which a DISEQUALITY `a ≠ b` is a
    /// conjunct of the user assertions (`Not(Eq(a, b))` reached at negative
    /// polarity through a chain of `and`s from an assertion root).  These are
    /// the Z3 `new_diseq_eh` pairs: an extensionality witness is *required*
    /// for them unconditionally.
    asserted_diseq_pairs: FxHashSet<(TermId, TermId)>,
    /// Array-sorted terms that appear in a *cross-theory* position: as an
    /// argument of an uninterpreted application (`g(a)`, `sk(a1, a2)`), as an
    /// operand of an array-valued `ite`, or as a `select` index (nested
    /// arrays).  Mirrors Z3's `collect_shared_vars` (`is_shared` /
    /// `is_select_arg`): the equality arrangement of exactly these arrays can
    /// be forced apart by congruence without any read witnessing it, so their
    /// pairwise equality atoms must be decided and, when decided false, be
    /// given an extensionality witness.  Arrays NOT in this set never need a
    /// witness: any separation between them is forced by reads on them, and
    /// those reads' own axioms already carry it.
    interface_arrays: Vec<TermId>,
    /// `array_variable -> store_term`s for every asserted `var = store(...)`.
    /// A variable may appear in several such assertions, so this is a list per
    /// variable – see [`record_alias`] for why dropping the second alias is
    /// unsound.
    aliases: FxHashMap<TermId, Vec<TermId>>,
    /// The subset of [`ArrayStructure::aliases`] whose `var = store`
    /// equality is a *level-0 conjunct* of the user assertions (positive
    /// polarity under an `and`-spine from an assertion root).  Only these may
    /// carry UNGUARDED upward read-over-write facts: a conditional alias
    /// (inside an `ite` / `or` / `=>`) is not a fact, and reasoning as if it
    /// were would fabricate lemmas.
    asserted_aliases: FxHashSet<(TermId, TermId)>,
    /// `(base, store_result)` for every `store` term, used to seed
    /// base↔store extensionality (see [`collect_array_structure`]).
    store_base_pairs: Vec<(TermId, TermId)>,
    /// Every `store(b, i, v)` application the walk encountered; the
    /// store-congruence family instantiates over these.
    store_apps: Vec<TermId>,
    /// Distinct indices read on each array operand (for select congruence).
    read_indices: FxHashMap<TermId, Vec<TermId>>,
    /// Constant-function array terms: `((as const S) v)` parses as an
    /// `Apply` named `(as const)` (see the parser's `Head::Qualified` arm) –
    /// an opaque array term unless this module recognizes it.  Maps the
    /// const-array term to its value term.  The constant-array axiom
    /// `select(const v, i) = v` holds for EVERY index, so one unit lemma per
    /// observed read makes the value visible to the core (reads through
    /// equalities chain via select congruence; store-over-const chains via
    /// read-over-write).
    const_arrays: FxHashMap<TermId, TermId>,
}

/// Gather array structure from `term`.  `visited` prevents re-descending
/// shared sub-terms of the interned DAG.
///
/// Iterative (explicit work stack), so nesting depth is bounded by memory
/// rather than by the native call stack – this walk has no error channel, so a
/// depth cap could only silently drop array structure and with it the
/// read-over-write / extensionality lemmas that make the answer sound.
/// Children are pushed in reverse, which reproduces the recursive pre-order
/// exactly and with it the order of `selects`, `eq_pairs` and `read_indices`.
fn collect_array_structure(
    term: TermId,
    from_input: bool,
    manager: &TermManager,
    visited: &mut FxHashSet<TermId>,
    out: &mut ArrayStructure,
) {
    collect_array_structure_with_asserted(term, from_input, true, manager, visited, out);
}

fn collect_array_structure_with_asserted(
    term: TermId,
    from_input: bool,
    asserted: bool,
    manager: &TermManager,
    visited: &mut FxHashSet<TermId>,
    out: &mut ArrayStructure,
) {
    // The stack carries three flags alongside the term:
    //
    // * `positive` (polarity, `true` = positive).  It flips under `Not`, so a
    //   top-level disequality `(not (= var store))` reaches its inner `Eq` at
    //   *negative* polarity.  That matters for `record_alias`: an alias is a
    //   *positive* `var = store` fact, and recording one from a disequality's
    //   inner equality would (a) make `is_self_alias` skip the fresh-witness
    //   extensionality that a disequality *needs*, and (b) feed alias-aware
    //   read-over-write a `var = store` premise that is actually false – both
    //   producing a spurious `sat` on an UNSAT goal (e.g.
    //   `store_noop_disequality_is_unsat`: `select(a,i) = v` with
    //   `a != store(a,i,v)` is UNSAT, but a phantom `a = store(a,i,v)` alias
    //   suppresses the witness and the contradiction is never derived).
    // * `asserted`: the term is a conjunct of the walked root at this
    //   polarity (`root` itself, and `and`-spines descending from it, keep the
    //   flag; everything else – `or`, `=>`, `ite`, `not`-of-or, … – clears
    //   it).  Only `(not (= a b))` at *asserted* negative polarity is a real
    //   disequality fact; the same shape under an `or` is conditional and
    //   certifies nothing.
    // * `from_input`: the sub-term is reachable from a user assertion rather
    //   than from a lemma this module asserted earlier.
    //
    // `eq_pairs` is recorded for either polarity: the extensionality /
    // congruence lemmas are valid regardless, and a disequality *requires*
    // the witness lemma.
    let mut stack: Vec<WalkFrame> = vec![WalkFrame {
        term,
        positive: true,
        asserted,
        from_input,
    }];
    while let Some(WalkFrame {
        term,
        positive,
        asserted,
        from_input,
    }) = stack.pop()
    {
        if !visited.insert(term) {
            continue;
        }
        let Some(data) = manager.get(term) else {
            continue;
        };
        match &data.kind {
            // Bound terms acquire ground axioms only after instantiation.
            TermKind::Forall { .. } | TermKind::Exists { .. } => {}
            TermKind::Not(inner) => {
                stack.push(WalkFrame {
                    term: *inner,
                    positive: !positive,
                    asserted,
                    from_input,
                });
            }
            TermKind::And(args) => {
                for &arg in args.iter().rev() {
                    stack.push(WalkFrame {
                        term: arg,
                        positive,
                        asserted,
                        from_input,
                    });
                }
            }
            TermKind::Select(array, index) => {
                out.selects.push((term, *array, *index));
                if from_input {
                    out.input_selects.insert(term);
                }
                let entry = out.read_indices.entry(*array).or_default();
                if !entry.contains(index) {
                    entry.push(*index);
                }
                // An array used as a `select` INDEX is a shared (interface)
                // array in Z3's sense (`is_select_arg`): nested arrays whose
                // equality arrangement cross-theory code can observe.
                if is_array_sorted(*index, manager) {
                    out.interface_arrays.push(*index);
                }
                stack.push(WalkFrame {
                    term: *index,
                    positive,
                    asserted: false,
                    from_input,
                });
                stack.push(WalkFrame {
                    term: *array,
                    positive,
                    asserted: false,
                    from_input,
                });
            }
            TermKind::Store(base, index, value) => {
                // Record the (base, store_result) pair for every store so
                // extensionality can be generated between an array and its
                // write when the write is *named by a variable* (see the
                // aliased-result gate in `build_extensionality_and_congruence`,
                // which is what keeps deep non-aliased chains like `storecomm`
                // from exploding).  Without base-extensionality a
                // contradiction that lives in whether `b = store(a, …)` forces
                // `a = b` (Stump-Barrett-Dill-Levitt `array_incompleteness1`,
                // or the deep-aliased writes in `cvc/read8`) is never explored,
                // because `(a, b)` is not an *asserted* equality atom.
                if *base != term {
                    out.store_base_pairs.push((*base, term));
                    out.store_apps.push(term);
                }
                stack.push(WalkFrame {
                    term: *value,
                    positive,
                    asserted: false,
                    from_input,
                });
                stack.push(WalkFrame {
                    term: *index,
                    positive,
                    asserted: false,
                    from_input,
                });
                stack.push(WalkFrame {
                    term: *base,
                    positive,
                    asserted: false,
                    from_input,
                });
            }
            TermKind::Distinct(args) => {
                if args.iter().any(|arg| is_array_sorted(*arg, manager)) {
                    out.distinct_atoms.push(term);
                }
                // The encoder expands distinct into pairwise disequalities,
                // but those equality atoms need not occur in the input DAG.
                // Discover them here as well so separated arrays receive an
                // extensional witness. Negative/conditional occurrences only
                // register pairs; their separation is read from the model.
                for (i, &lhs) in args.iter().enumerate() {
                    if !is_array_sorted(lhs, manager) {
                        continue;
                    }
                    for &rhs in &args[i + 1..] {
                        if lhs == rhs || !is_array_sorted(rhs, manager) {
                            continue;
                        }
                        out.eq_pairs.push((lhs, rhs));
                        let key = unordered_pair(lhs, rhs);
                        if from_input {
                            out.input_eq_pairs.insert(key);
                        }
                        if asserted && positive {
                            out.asserted_diseq_pairs.insert(key);
                        }
                    }
                }
                for &term in args.iter().rev() {
                    stack.push(WalkFrame {
                        term,
                        positive,
                        asserted: false,
                        from_input,
                    });
                }
            }
            TermKind::Eq(lhs, rhs) => {
                // Record an array-sorted equality atom (either polarity: the
                // extensionality / congruence lemmas are valid regardless).
                if lhs != rhs && is_array_sorted(*lhs, manager) && is_array_sorted(*rhs, manager) {
                    out.eq_pairs.push((*lhs, *rhs));
                    let key = unordered_pair(*lhs, *rhs);
                    if from_input {
                        out.input_eq_pairs.insert(key);
                    }
                    // A conjunct-level `(not (= a b))` is an asserted array
                    // disequality – the Z3 `new_diseq_eh` trigger.
                    if asserted && !positive {
                        out.asserted_diseq_pairs.insert(key);
                    }
                }
                // Record a `var = store(...)` alias for alias-aware
                // read-over-write – POSITIVE equalities only.  A disequality
                // `(not (= var store))` is not an alias; its inner `Eq` reaches
                // here at `positive == false`.
                if positive && from_input {
                    // Aliases are only meaningful for equalities the INPUT
                    // states.  The saturation walk below re-walks every
                    // asserted lemma, and a lemma's ANTECEDENT equality –
                    // e.g. a store-congruence premise `(= a (store a i x))`,
                    // true in no model – recorded here as an unconditional
                    // alias makes the upward/row builders reason "a IS that
                    // store", from which they derive `x = select(a, i)` and
                    // kin: lemmas valid individually, jointly refuting
                    // satisfiable goals (found via the store-commutativity
                    // shape, where the poisoned alias chain forced `x = y`
                    // and the solver reported `unsat` for a `sat` goal).
                    record_alias(*lhs, *rhs, manager, &mut out.aliases);
                    record_alias(*rhs, *lhs, manager, &mut out.aliases);
                    // A level-0 `var = store(...)` conjunct is a fact: the
                    // unguarded upward read-over-write pass below may rely on
                    // it.  Conditional equalities record the alias (for
                    // guarded reasoning) but not this flag.
                    if asserted {
                        mark_asserted_alias(*lhs, *rhs, manager, &mut out.asserted_aliases);
                        mark_asserted_alias(*rhs, *lhs, manager, &mut out.asserted_aliases);
                    }
                }
                stack.push(WalkFrame {
                    term: *rhs,
                    positive,
                    asserted: false,
                    from_input,
                });
                stack.push(WalkFrame {
                    term: *lhs,
                    positive,
                    asserted: false,
                    from_input,
                });
            }
            TermKind::Ite(_, _, _) => {
                // NOTE: array-valued `ite` operands are deliberately NOT
                // recorded as interface arrays.  The `ite` encoding already
                // ties the mux result to the selected branch
                // (`cond => ite = then` / `~cond => ite = else`), so an
                // arrangement between the operands becomes observable only
                // through an equality atom mentioning the mux or a branch –
                // and those atoms reach the separation query through
                // `eq_pairs`.  Pre-emptively encoding every operand pair's
                // atom (the read6 shape: dozens of nested array `ite`s)
                // floods the search with arrangement decisions before it has
                // any structure to decide them with, and stalls the
                // refinement loop.
                for child in get_children(&data.kind).into_iter().rev() {
                    stack.push(WalkFrame {
                        term: child,
                        positive,
                        asserted: false,
                        from_input,
                    });
                }
            }
            TermKind::Apply { func, args } => {
                // `((as const (Array D R)) v)`: the SMT-LIB constant-function
                // array, parsed as a qualified `Apply` whose function name is
                // `(as const)` (see the parser's `Head::Qualified` arm).
                // Without recognizing it here, every read of the array is an
                // opaque select and `select(const v, i) = v` is never derived
                // (QF_ANIA avg40: `F ∧ (= ret5 162)` stayed `sat` against a
                // z3-unsat because the whole heap model read as const-arrays
                // never forced a single stored value).
                if manager.resolve_str(*func) == nixie_core::reserved::CONST_ARRAY_FUNC
                    && args.len() == 1
                    && is_array_sorted(term, manager)
                {
                    out.const_arrays.insert(term, args[0]);
                }
                // An array-sorted argument of an uninterpreted application
                // (`g(a)`, `sk(a1, a2)`) is a shared (interface) array: a
                // disequality between the applications forces the arguments
                // apart by congruence, with no array read witnessing it –
                // exactly the separation for which an extensionality witness
                // exists.  Z3's `is_shared` (parent of another theory's
                // family).
                for &arg in args.iter() {
                    if is_array_sorted(arg, manager) {
                        out.interface_arrays.push(arg);
                    }
                }
                for child in get_children(&data.kind).into_iter().rev() {
                    stack.push(WalkFrame {
                        term: child,
                        positive,
                        asserted: false,
                        from_input,
                    });
                }
            }
            _ => {
                for child in get_children(&data.kind).into_iter().rev() {
                    stack.push(WalkFrame {
                        term: child,
                        positive,
                        asserted: false,
                        from_input,
                    });
                }
            }
        }
    }
}

/// One work-list frame of [`collect_array_structure`].
struct WalkFrame {
    term: TermId,
    positive: bool,
    asserted: bool,
    from_input: bool,
}

/// Canonical unordered pair key.
fn unordered_pair(a: TermId, b: TermId) -> (TermId, TermId) {
    if a.raw() <= b.raw() { (a, b) } else { (b, a) }
}

/// How a pair of arrays came to be separated in the search that just finished
/// (see [`Solver::array_pair_separation`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum PairSeparation {
    /// Nothing separates the pair.
    None,
    /// PROVEN disequal in the live EUF state (asserted or congruence-derived)
    /// – the Z3 `new_diseq_eh` case.
    Euf,
    /// The equality atom exists and the candidate model assigned it false.
    /// Weaker than [`PairSeparation::Euf`]: the atom's value may still be a
    /// free CDCL decision rather than a forced fact, but the search has
    /// committed to the separation in the model being refined.
    AtomFalse,
}

/// If `var_term` is a plain variable and `store_term` is a `store` expression,
/// record `var_term -> store_term`.
///
/// A variable may be equated to SEVERAL stores in one formula (e.g.
/// `(= b (store a x v))` and `(= b (store a y w))`), and the array decision
/// procedure must honour ALL of them: dropping the second alias silently
/// loses the read-over-write lemma through it, and the two stores then never
/// get reconciled – a spurious `sat` for an UNSAT goal (Stump-Barrett-Dill-
/// Levitt `array_incompleteness1` shape).  De-duplicate by `store_term` so a
/// repeated identical assertion does not double-instantiate.
/// If `(var_term, store_term)` is a `var = store(...)` pair, record it in the
/// asserted-alias set (see [`ArrayStructure::asserted_aliases`]).
fn mark_asserted_alias(
    var_term: TermId,
    store_term: TermId,
    manager: &TermManager,
    asserted: &mut FxHashSet<(TermId, TermId)>,
) {
    let (Some(var_data), Some(store_data)) = (manager.get(var_term), manager.get(store_term))
    else {
        return;
    };
    if matches!(var_data.kind, TermKind::Var(_)) && matches!(store_data.kind, TermKind::Store(..)) {
        asserted.insert((var_term, store_term));
    }
}

fn record_alias(
    var_term: TermId,
    store_term: TermId,
    manager: &TermManager,
    aliases: &mut FxHashMap<TermId, Vec<TermId>>,
) {
    let (Some(var_data), Some(store_data)) = (manager.get(var_term), manager.get(store_term))
    else {
        return;
    };
    if matches!(var_data.kind, TermKind::Var(_)) && matches!(store_data.kind, TermKind::Store(..)) {
        let entry = aliases.entry(var_term).or_default();
        if !entry.contains(&store_term) {
            entry.push(store_term);
        }
    }
}

/// Order-awareness guard for one entry of a *flat* read-over-write
/// encoding.
///
/// A flat `(index = kᵢ) ⇒ select = vᵢ` clause per map entry is only faithful
/// when the chain's index terms are pairwise distinct: `entries` is ordered
/// outermost (= latest write) first, and an inner write is visible at the
/// read index only where the index *misses* every outer write.  When outer
/// index `k_q` and this entry's `k_p` are provably distinct terms the miss is
/// automatic (`index = k_p` already gives `index ≠ k_q`), so those guards
/// drop out and the `storecomm` family (distinct literal indices) keeps the
/// exact clauses it had; same-term pairs cannot occur ([`direct_store_map`]
/// and [`aliased_store_map`] keep the outermost write), but the guard would
/// be correct for them too – the inner write is never visible under
/// co-equality.
///
/// Found via OxiZ's `store_commutativity_without_distinctness_is_sat`
/// control: with `i = j` the two flat implications `(k = i) ⇒ x` and
/// `(k = j) ⇒ y` both fire on a chain whose true value at the co-equal index
/// is only `y`, forcing `x = y` and a false `unsat`.
fn row_same_guard(
    entries: &[(TermId, TermId)],
    pos: usize,
    index: TermId,
    manager: &mut TermManager,
) -> Option<TermId> {
    let kp = entries[pos].0;
    let mut guards: Vec<TermId> = Vec::new();
    for (kq, _) in &entries[..pos] {
        if *kq != kp && provably_distinct_indices(kp, *kq, manager) {
            continue;
        }
        let eq = manager.mk_eq(index, *kq);
        guards.push(manager.mk_not(eq));
    }
    match guards.len() {
        0 => None,
        1 => Some(guards[0]),
        _ => Some(manager.mk_and(guards)),
    }
}

/// Build read-over-write instances for every collected `select`.
///
/// The axiom is emitted as its two case-split implications rather than a single
/// `ite`-valued equality, because the arithmetic / EUF theory solvers reduce a
/// guarded equality (`cond ⇒ x = y`) directly, whereas a term-level `ite`
/// operand of an equality would be handed to them opaque.
///
///   * RoW-1: `store_idx = index  ⇒  select_term = stored_val`
///   * RoW-2: `store_idx != index ⇒  select_term = select(base, index)`
fn build_read_over_write(
    manager: &mut TermManager,
    collected: &ArrayStructure,
    no_eager: &FxHashSet<TermId>,
    upward_defined: &FxHashSet<(TermId, TermId)>,
    candidates: &mut Vec<TermId>,
    model_filtered: &mut Vec<TermId>,
) {
    for &(select_term, array, index) in &collected.selects {
        // SYNTHETIC-READ ROUTING (per-level, model-based instantiation):
        // a read whose select term no user assertion mentions is synthetic
        // – it exists only because some earlier lemma minted it (an
        // extensionality witness read at a fresh index, an else-clause
        // base read, an equality-congruence copy at a write index).  Its
        // flat chain encoding's `(k = i_w) ⇒ select = v_w` implications
        // are vacuously true in every candidate model until the model's
        // `k` actually lands on a store index, and the else clause is the
        // only content the model cannot yet confirm.  Batch-asserting the
        // whole chain per synthetic read re-flattens every chain per
        // round – the saturation cascade measured on the `memory`-alias
        // family (100 congruence-minted reads × 51 clauses ≈ 5 100
        // instances in the first rounds alone, ~+200 per refinement
        // round, 60+ rounds; see
        // agent/memory/studies/2026-09-07-memory-alias-arrangement-gap.md).
        // Routing the read's candidates to the model-filtered list keeps
        // every instance AVAILABLE (re-proposed each round, asserted the
        // round the candidate model does not already prove it true – the
        // `upward` family's contract), so the loop's saturation
        // guarantee is unchanged while the asserted volume collapses to
        // the ~1-2 instances per read the model actually needs.  INPUT
        // reads keep the eager flat batch: the drip-feeding risk the
        // model filter was removed for (deep-chain goals whose search
        // keeps moving the index) lives on exactly those.
        let synthetic = !collected.input_selects.contains(&select_term)
            || is_extensionality_witness(index, manager);
        let sink: &mut Vec<TermId> = if synthetic {
            model_filtered
        } else {
            candidates
        };
        let candidates = sink;
        // A read whose (array, index) the upward closure already defined gets
        // its read-over-write content ONE level at a time from those clauses
        // (each level links to the next); re-flattening the whole chain here
        // would duplicate that content depth-many times.
        if upward_defined.contains(&(array, index)) {
            continue;
        }
        if let Some((base, store_idx, stored_val)) = as_store(array, manager) {
            // Direct read over a syntactic store chain.  Two paths:
            //
            //  * `no_eager` (the array is settled by a *complete* finite-
            //    disjunction clause): emit one level of read-over-write only.
            //  * otherwise: a FLAT encoding of the whole chain \u{2014 for every
            //    store index `ki`, the read-over-write-SAME implication
            //    `(index = ki) \u{21d2} select = vi`, PLUS a single "else" clause
            //    `select = select(base, index) \u{2228} \u{2228}_i (index = ki)`.
            //    This replaces the previous O(depth) nested RoW-DIFFERENT
            //    chain, which created an O(depth) cascade of intermediate
            //    `select(base_level, index)` atoms that ballooned the SAT
            //    search on deep `storecomm` reads (shape-2 goals).
            if no_eager.contains(&array) {
                let (row1, row2) =
                    row_implications(manager, select_term, store_idx, stored_val, base, index);
                candidates.push(row1);
                candidates.push(row2);
            } else if let Some((ultimate_base, entries)) = direct_store_map(array, manager) {
                let mut idx_eqs: Vec<TermId> = Vec::with_capacity(entries.len());
                for (pos, (ki, vi)) in entries.iter().enumerate() {
                    let idx_eq = manager.mk_eq(*ki, index);
                    let same = manager.mk_eq(select_term, *vi);
                    // RoW-SAME, order-aware: an inner write is visible only
                    // where the read index misses every outer write it could
                    // co-equal (see [`row_same_guard`]).
                    let imp = match row_same_guard(&entries, pos, index, manager) {
                        Some(g) => {
                            let antecedent = manager.mk_and([idx_eq, g]);
                            manager.mk_implies(antecedent, same)
                        }
                        None => manager.mk_implies(idx_eq, same),
                    };
                    candidates.push(imp);
                    idx_eqs.push(idx_eq);
                }
                // A store index that is SYNTACTICALLY the read index makes
                // every SAME guard's antecedent true and the ELSE disjunction
                // trivially satisfiable (`... ∨ index = ki` with ki == index):
                // the else clause is then a tautology and is dropped rather
                // than materialised.  Materialising it would mint
                // `select(ultimate_base, index)` - and on read-modify-write
                // heaps the ultimate base is itself a nested select, so the
                // fresh read re-seeds the select-over-select arm and the
                // chain resolves one memory level per refinement round
                // (the quadratic instance growth that first landed the
                // select-over-select fix: 0 -> 373 -> 997 -> 1659 over four
                // rounds on QF_ANIA avg40).
                if !entries.iter().any(|(ki, _)| *ki == index) {
                    let base_read = manager.mk_select(ultimate_base, index);
                    if synthetic {
                        // SYNTHETIC else: the miss-guarded ultimate-base
                        // implication `(∧_w index ≠ k_w) ⇒ select =
                        // select(ultimate_base, index)` instead of the
                        // `⋁(index = k_w)` disjunction.  Both are theorems;
                        // the difference is the model filter's reach: the
                        // disjunctive else is undetermined whenever the
                        // select equality is (which is every round until
                        // the read's value settles), so it asserts, and
                        // the base read it mints re-seeds the next chain
                        // level – one level per refinement round, the
                        // O(depth) peel measured on the `memory` family.
                        // The miss-guarded form is DETERMINED by the
                        // model's index values: as soon as the model puts
                        // the index on (or off) any write, the guard
                        // evaluates and the clause is skipped as true or
                        // asserted exactly once – and the single base read
                        // it can mint is over the ULTIMATE base (a
                        // non-store), so it terminates instead of peeling.
                        let misses: Vec<TermId> =
                            idx_eqs.iter().map(|&e| manager.mk_not(e)).collect();
                        let miss_guard = if misses.len() == 1 {
                            misses[0]
                        } else {
                            manager.mk_and(misses)
                        };
                        let eq = manager.mk_eq(select_term, base_read);
                        candidates.push(manager.mk_implies(miss_guard, eq));
                    } else {
                        let mut else_disj: Vec<TermId> = Vec::with_capacity(entries.len() + 1);
                        else_disj.push(manager.mk_eq(select_term, base_read));
                        else_disj.extend(idx_eqs);
                        candidates.push(manager.mk_or(else_disj));
                    }
                }
            }
        } else if let Some(store_terms) = collected.aliases.get(&array) {
            // Aliased read: an asserted `array = store(...)` makes the same
            // axiom apply.  TWO paths:
            //
            //  * a *single* unambiguous alias chain (`var = store(var' = store(...))`):
            //    resolve the WHOLE chain via [`aliased_store_map`] and emit a
            //    flat, guarded read-over-write encoding (one clause per store
            //    index + an else clause, all guarded by the conjunction of alias
            //    equalities).  This unfolds a depth-N alias chain in ONE
            //    refinement round instead of N – which collapses the timeout on
            //    deep `swap` UNSAT goals (e.g. `swap_t3_pp_sf_ai_00004`,
            //    30 s -> 0.01 s): the read resolves to a concrete value (or a
            //    base read) in the first round and the contradiction is found
            //    immediately.
            //  * an ambiguous (multi-)alias variable, or a chain that does not
            //    resolve: fall back to the original one-level-per-alias lemma so
            //    two stores equated through the same variable are still
            //    reconciled (see [`record_alias`]).
            if let Some((base, entries, guard_pairs)) =
                aliased_store_map(array, &collected.aliases, manager)
                && !entries.is_empty()
            {
                let guard_term: Option<TermId> = if guard_pairs.is_empty() {
                    None
                } else {
                    let conj: Vec<TermId> = guard_pairs
                        .iter()
                        .map(|(v, s)| manager.mk_eq(*v, *s))
                        .collect();
                    Some(if conj.len() == 1 {
                        conj[0]
                    } else {
                        manager.mk_and(conj)
                    })
                };
                let mut idx_eqs: Vec<TermId> = Vec::with_capacity(entries.len());
                for (pos, (ki, vi)) in entries.iter().enumerate() {
                    let idx_eq = manager.mk_eq(*ki, index);
                    // RoW-SAME (guarded): (alias ∧ idx = ki [∧ idx misses
                    // outer writes]) ⇒ select = vi – order-aware like the
                    // direct path (see [`row_same_guard`]).
                    let same = manager.mk_eq(select_term, *vi);
                    let inner = match row_same_guard(&entries, pos, index, manager) {
                        Some(g) => {
                            let antecedent = manager.mk_and([idx_eq, g]);
                            manager.mk_implies(antecedent, same)
                        }
                        None => manager.mk_implies(idx_eq, same),
                    };
                    candidates.push(match guard_term {
                        Some(g) => manager.mk_implies(g, inner),
                        None => inner,
                    });
                    idx_eqs.push(idx_eq);
                }
                // Else (guarded): for INPUT reads, `select =
                // select(base, index) ∨ ∨_i (index = ki)`; for SYNTHETIC
                // reads the miss-guarded ultimate-base implication (see
                // the direct path's note – the disjunctive form peels one
                // chain level per refinement round on exactly those).
                let base_read = manager.mk_select(base, index);
                let else_clause = if synthetic {
                    let misses: Vec<TermId> = idx_eqs.iter().map(|&e| manager.mk_not(e)).collect();
                    let miss_guard = if misses.len() == 1 {
                        misses[0]
                    } else {
                        manager.mk_and(misses)
                    };
                    let eq = manager.mk_eq(select_term, base_read);
                    manager.mk_implies(miss_guard, eq)
                } else {
                    let mut else_disj: Vec<TermId> = Vec::with_capacity(entries.len() + 1);
                    else_disj.push(manager.mk_eq(select_term, base_read));
                    else_disj.extend(idx_eqs);
                    manager.mk_or(else_disj)
                };
                candidates.push(match guard_term {
                    Some(g) => manager.mk_implies(g, else_clause),
                    None => else_clause,
                });
            } else {
                for &store_term in store_terms {
                    if let Some((base, store_idx, stored_val)) = as_store(store_term, manager) {
                        let alias_eq = manager.mk_eq(array, store_term);
                        let (row1, row2) = row_implications(
                            manager,
                            select_term,
                            store_idx,
                            stored_val,
                            base,
                            index,
                        );
                        let g1 = manager.mk_implies(alias_eq, row1);
                        let g2 = manager.mk_implies(alias_eq, row2);
                        candidates.push(g1);
                        candidates.push(g2);
                    }
                }
            }
        } else if let Some((c, a, b)) = as_array_ite(array, manager) {
            // select-over-ite:  select(ite(c, a, b), i) = ite(c, select(a, i),
            // select(b, i)).  Without this, a read of an array-valued `ite`
            // (ubiquitous in translated CVC processor-verification benchmarks,
            // e.g. `(= (ite cond (store …) b) b)`) is an opaque leaf and the
            // extensionality / read-over-write lemmas never reach the `store`.
            // Emitted as two implications (an `ite`-valued equality is opaque
            // to the arithmetic/EUF solvers – see the RoW note above); the new
            // `select(a, i)` / `select(b, i)` terms seed further instantiation
            // in the next refinement round.
            let read_a = manager.mk_select(a, index);
            let read_b = manager.mk_select(b, index);
            let hit = manager.mk_eq(select_term, read_a);
            let miss = manager.mk_eq(select_term, read_b);
            let not_c = manager.mk_not(c);
            candidates.push(manager.mk_implies(c, hit));
            candidates.push(manager.mk_implies(not_c, miss));
        } else if let Some((inner_array, inner_idx)) = as_select(array, manager) {
            // select-over-select: `select (select A j) i`, the
            // read-modify-write heap shape (`store(mem, base,
            // store(select(mem, base), off, v))`, Ultimate memory models).
            // The array operand is itself a read; resolve that inner read
            // through A's FULL store chain (aliases followed, so one round
            // instead of one level per round).  When a chain store's index
            // equals `j`, the array operand IS that store's value, so the
            // outer read twins to a read of the value (which the next
            // round's own read-over-write resolves).  Without this arm the
            // inner read is an opaque array term and the stored value never
            // reaches the outer read (QF_ANIA avg40: `F AND (= ret5 162)`
            // stayed `sat` against z3-unsat).
            let chain = collected
                .aliases
                .get(&inner_array)
                .and_then(|_| aliased_store_map(inner_array, &collected.aliases, manager))
                .or_else(|| {
                    direct_store_map(inner_array, manager).map(|(b, e)| (b, e, Vec::new()))
                });
            if let Some((_chain_base, entries, guard_pairs)) = chain
                && !entries.is_empty()
            {
                let guard_term: Option<TermId> = if guard_pairs.is_empty() {
                    None
                } else {
                    let conj: Vec<TermId> = guard_pairs
                        .iter()
                        .map(|(v, s)| manager.mk_eq(*v, *s))
                        .collect();
                    Some(if conj.len() == 1 {
                        conj[0]
                    } else {
                        manager.mk_and(conj)
                    })
                };
                // A store whose index is SYNTACTICALLY the read index makes
                // the resolution unconditional (outermost hit wins: entries
                // are newest-first) and every SAME guard's antecedent
                // trivially true - the ELSE disjunction is then trivially
                // satisfiable too, so it is dropped rather than
                // materialised.  A materialised ELSE twin is itself a
                // select-over-select and re-seeds this arm every round: the
                // quadratic instance growth that the first version of this
                // fix showed on avg40 (0 -> 373 -> 997 -> 1659 instances
                // over four rounds and a 2s -> 60s+ blowup).
                let syntactic_hit = entries
                    .iter()
                    .find(|(idx, _)| *idx == inner_idx)
                    .map(|&(idx, val)| (idx, val));
                if let Some((_, val)) = syntactic_hit {
                    let twin = manager.mk_select(val, index);
                    let same = manager.mk_eq(select_term, twin);
                    candidates.push(match guard_term {
                        Some(g) => manager.mk_implies(g, same),
                        None => same,
                    });
                }
                // No syntactic hit: the non-matching arrangement (store index
                // DIFFERS from the read index) is deliberately NOT
                // materialised here.  An ELSE twin would be a fresh nested
                // select that re-seeds this arm (and the upward-closure /
                // witness paths) every round - measured as the growth that
                // stalls the refinement loop on satisfiable QF_ANIA goals
                // (floppy2: `sat` 2.6 s -> honesty-gated `unknown`).  The
                // matching-index resolution above already covers the
                // RMW-heaps this arm exists for; the differing-index case
                // stays with the pre-existing machinery (incomplete, as
                // before this fix).
            }
        }
    }
}

/// Array-congruence at store-chain write indices for every collected
/// array-sorted equality.
///
/// For an equality `(= A B)` where at least one side is a (nested) store chain,
/// this asserts the array-congruence theorem `(= A B) ⇒ (= (select A i)
/// (select B i))` at each write index `i` of either chain.  The clause is
/// *entailed* by the theory of arrays, so adding it changes no verdict -- it
/// can only help the search derive a contradiction.  Its value is that it
/// materialises `select(var, store_idx)` atoms the lazy `build_read_over_write`
/// pass never creates when an array variable is unread at a store-chain write
/// index: that is exactly the ingredient a *conditional* inline equality
/// `(= (store…) var)` (e.g. one sitting inside an `ite` condition, as in
/// `cvc/read8`) needs to propagate its read-over-write consequences once the
/// SAT core commits to the branch that makes the equality hold.
///
/// Free-variable / non-store equalities contribute no write index, so they are
/// left to the witness extensionality (`build_extensionality_and_congruence`).
/// An unconditional `var = store(...)` alias is skipped only when the variable
/// has one unambiguous store definition: alias-aware RoW already unfolds every
/// observed read through that chain, so manufacturing otherwise-unobserved
/// reads is redundant.  A variable equated to *multiple* stores is different:
/// the stores must be reconciled at one another's write indices even when the
/// input contains no read.  Those congruence instances are the propagation
/// bridge required by the Stump-Barrett-Dill-Levitt array-incompleteness case.
/// **Axiom 1, eagerly** (Z3 `theory_array_base::assert_store_axiom1_core`):
/// for every `store(b, i, v)` term the walk encountered, the unit
///
/// ```text
/// select(store(b, i, v), i) = v
/// ```
///
/// This family **bootstraps the reads**, and without it an entire class of
/// UNSAT goals is invisible.  Every other family here is gated on indices
/// something already reads (`read_indices`), on pairs already *separated*,
/// or on observed `select` terms – and a store's own write index is read by
/// nothing until this unit mints the read.  A contradiction that lives
/// entirely in array EQUALITIES – e.g.
/// `(= f (store b1 1 1)) ∧ (= f g) ∧ (= g (store b2 1 2))`, UNSAT because
/// the merged chains write 1 and 2 at the same index – then has no lever:
/// EUF merges the arrays (the equalities are facts) but congruence closure
/// has no selects to close over, the refinement loop asserts nothing, and
/// the solver answers a false `sat` (found through the TLA+ two-array BMC
/// shape, where two branch-update atoms go simultaneously true through
/// no-op writes and the decoded trace then satisfies no branch).
///
/// With the self-read minted, the standard machinery finishes the job: the
/// unit pins `select(store1, 1) = 1`; EUF congruence merges the two stores'
/// self-reads (same index, arrays merged by the committed equalities); the
/// pinned values collide; the search backtracks off the contradictory
/// equality arrangement.
///
/// One unit per store term, deduplicated by interned term id like every
/// other family – bounded by the input's store terms plus the stores
/// earlier rounds minted, never by pairs × indices (the store-congruence
/// cascade shape).  A read the INPUT already makes at the store's own
/// index is left to `build_read_over_write`, which derives the same
/// content from the observed read.
fn build_store_self_reads(
    manager: &mut TermManager,
    collected: &ArrayStructure,
    candidates: &mut Vec<TermId>,
) {
    for &store in &collected.store_apps {
        let Some(TermKind::Store(_, idx, val)) = manager.get(store).map(|t| t.kind.clone()) else {
            continue;
        };
        let self_read = manager.mk_select(store, idx);
        if collected
            .selects
            .iter()
            .any(|&(sel, _, _)| sel == self_read)
        {
            // Already observed (input or an earlier round): its own family
            // carries the content; a second unit would be a duplicate term
            // anyway, but skipping keeps the candidate list lean.
            continue;
        }
        candidates.push(manager.mk_eq(self_read, val));
    }
}

fn build_equality_read_congruence(
    manager: &mut TermManager,
    collected: &ArrayStructure,
    candidates: &mut Vec<TermId>,
) {
    for &(a, b) in &collected.eq_pairs {
        // INPUT atoms only.  Lemmas this module asserts (witness clauses,
        // congruence implications) re-contain the same `Eq` atoms, and firing
        // write-index congruence off those copies manufactures a fresh
        // `select(var, store_idx)` pair per copy per round – the closure
        // growth that stalled the refinement loop on deep chains.
        if !collected.input_eq_pairs.contains(&unordered_pair(a, b)) {
            continue;
        }
        if is_unambiguous_alias_pair(a, b, &collected.aliases)
            || is_unambiguous_alias_pair(b, a, &collected.aliases)
        {
            continue;
        }
        // Gather the write indices exposed by either side's store chain,
        // RESTRICTED to indices something already READS (input reads,
        // witness reads, or any observed read on either operand).  The
        // original write-index closure minted `select(var, store_idx)` at
        // EVERY write of a deep chain – on the `memory`-alias family that
        // is 50 fresh synthetic reads per chain per pair, each of which
        // then paid the full flat read-over-write treatment – the
        // measured ~5 100-instance head of the saturation cascade (see
        // agent/memory/studies/2026-09-07-memory-alias-arrangement-gap.md).  The
        // shape this family exists for (`cvc/read8`: an ite-conditional
        // `(= (store…) var)` whose read-over-write consequence must
        // propagate) reads the array at the very index whose consequence
        // it needs, so that index is already observed; an index nothing
        // reads cannot have an observable consequence, and the read of a
        // symbolic index `X` reaches every write index it could equal
        // through the ordinary read-over-write family on
        // `select(chain, X)`.
        let mut idx_terms: Vec<TermId> = Vec::new();
        for array in [a, b] {
            if let Some(indices) = collected.read_indices.get(&array) {
                for idx in indices {
                    if !idx_terms.contains(idx) {
                        idx_terms.push(*idx);
                    }
                }
            }
        }
        if idx_terms.is_empty() {
            continue;
        }
        let eq_ab = manager.mk_eq(a, b);
        for (pos, &idx) in idx_terms.iter().enumerate() {
            // Dedup (small vec -> linear scan): a shared index on both sides
            // needs only one congruence clause.
            if idx_terms[..pos].contains(&idx) {
                continue;
            }
            let sa = manager.mk_select(a, idx);
            let sb = manager.mk_select(b, idx);
            let reads_eq = manager.mk_eq(sa, sb);
            candidates.push(manager.mk_implies(eq_ab, reads_eq));
        }
    }
}

/// Upward read-over-write through a LEVEL-0 alias (Z3
/// `theory_array_full::set_prop_upward` + `instantiate_axiom2b`).
///
/// For every asserted `c = store(a, i, v)` and every index `j` the base `a` is
/// read at, the read of the WRITE at `j` is exactly
/// `ite(i = j, v, select(a, j))`.  Materialising `select(c, j)` with those two
/// case-split facts (UNGUARDED – the alias is a level-0 unit) is what lets an
/// asserted array equality between two aliased chains refute through the base
/// reads: e.g. the `storeinv` family, where `a_1 = store(a1,i1,e_0)` and
/// `a_1 = a_3` must force `select(a1, sk) = select(a2, sk)` – impossible with
/// `e_5 != e_6`.  Without this pass `select(a_1, j)` never exists as a term,
/// EUF congruence on `a_1 = a_3` has nothing to close over, and the goal goes
/// through as a false `sat`.
///
/// This is also the *replacement* for the old base-pair select-congruence
/// clauses (`a1 = store(a1,i1,e_0) => select(a1,j) = select(store(...),j)`):
/// those guarded clauses mostly sat vacuously (the antecedent is a free `false`
/// decision), and re-reading that free decision as a demanded separation
/// minted witnesses for every chain link – the closure growth this rework
/// exists to kill.  The upward facts carry the useful content without creating
/// the separating atoms at all.
///
/// Conditional aliases (a `var = store` equality under an `ite` / `or` / `=>`)
/// are NOT facts and are skipped here; the guarded per-alias lemmas of
/// [`build_read_over_write`] remain their path.
fn build_connected_upward_read_over_write(
    manager: &mut TermManager,
    collected: &ArrayStructure,
    candidates: &mut Vec<TermId>,
) -> FxHashSet<(TermId, TermId)> {
    let mut upward_defined: FxHashSet<(TermId, TermId)> = FxHashSet::default();
    let connected = connected_array_set(collected, manager);
    if connected.is_empty() {
        return upward_defined;
    }
    // Flow the observed read indices UP through the store/alias graph to a
    // fixpoint BEFORE minting axioms, so a depth-N chain whose bottom link is
    // read at `j` gets `select(link_k, j)` for EVERY level k in this single
    // round.  Minting one level per refinement round instead costs one full
    // re-solve per level (the depth-60 `storecomm` chains timed out exactly
    // there), and the dataflow is finite: each iteration adds an index to
    // some array's set, and both sets are bounded by the collected structure.
    let mut idx_closure: FxHashMap<TermId, Vec<TermId>> = collected.read_indices.clone();
    loop {
        let mut changed = false;
        // Store edge: `store(base, ...)`'s reads at `j` include the base's.
        for &(base, store_term) in &collected.store_base_pairs {
            flow_indices(&mut idx_closure, base, store_term, &mut changed);
        }
        // Alias edge: an asserted `var = store(base, ...)` makes the var and
        // the store term the same array, so the var inherits the base's
        // indices (and a chain through alias vars continues past the store
        // edge's result).
        for (&var, store_terms) in &collected.aliases {
            for &store_term in store_terms {
                let Some((base, _, _)) = as_store(store_term, manager) else {
                    continue;
                };
                flow_indices(&mut idx_closure, base, var, &mut changed);
                flow_indices(&mut idx_closure, base, store_term, &mut changed);
            }
        }
        if !changed {
            break;
        }
    }
    // Mint the upward read-over-write axioms.  Unlike the guarded congruence
    // clauses these are UNCONDITIONAL theorems: `select(store(a,i,v), j) =
    // ite(i = j, v, select(a, j))` needs no antecedent.  They are limited to
    // CONNECTED chains – chains an input array equality compares – because a
    // chain with no equality partner never needs its lower reads lifted, and
    // lifting them anyway cascades a read per link per level.
    for &(base, store_term) in &collected.store_base_pairs {
        if !connected.contains(&base) {
            continue;
        }
        let Some((_, store_idx, stored_val)) = as_store(store_term, manager) else {
            continue;
        };
        let Some(indices) = idx_closure.get(&base) else {
            continue;
        };
        for &j in indices {
            let read_s = manager.mk_select(store_term, j);
            let idx_eq = manager.mk_eq(store_idx, j);
            let hit = manager.mk_eq(read_s, stored_val);
            let __c1 = manager.mk_implies(idx_eq, hit);
            let idx_neq = manager.mk_not(idx_eq);
            let base_read = manager.mk_select(base, j);
            let miss = manager.mk_eq(read_s, base_read);
            let __c2 = manager.mk_implies(idx_neq, miss);
            candidates.push(__c1);
            candidates.push(__c2);
            upward_defined.insert((store_term, j));
        }
    }
    // Aliased form: an ASSERTED `var = store(base, i, v)` also carries the
    // read on the VAR itself (same axiom, and the var is what other input
    // atoms mention).
    //
    // The `asserted_aliases` gate is the soundness line this loop walks:
    // these lemmas carry the alias as NO antecedent, so they are theorems
    // only when the `var = store(...)` equality is a level-0 conjunct of
    // the input.  A CONDITIONAL alias -- the same equality sitting inside
    // an `or` / `ite` / `=>`, which `aliases` also records for the guarded
    // families -- is true in some branches and not others, and an unguarded
    // miss-case lemma read off it (`i \u{2260} j \u{21d2} select(var, j) =
    // select(base, j)`) is simply false whenever another branch ran
    // instead.  Found as a false `unsat` on a PlusCal-translated
    // two-process spec, where the transition relation's disjunction made
    // every `pc' = [pc EXCEPT ...]` exactly such a conditional alias and
    // the fabricated lemmas killed the satisfiable interleavings (see
    // `tests/array_axioms_conditional_alias.rs`).
    for (&var, store_terms) in &collected.aliases {
        if !connected.contains(&var) {
            continue;
        }
        for &store_term in store_terms {
            if !collected.asserted_aliases.contains(&(var, store_term)) {
                continue;
            }
            let Some((base, store_idx, stored_val)) = as_store(store_term, manager) else {
                continue;
            };
            let Some(indices) = idx_closure.get(&base) else {
                continue;
            };
            for &j in indices {
                let read_v = manager.mk_select(var, j);
                let idx_eq = manager.mk_eq(store_idx, j);
                let hit = manager.mk_eq(read_v, stored_val);
                candidates.push(manager.mk_implies(idx_eq, hit));
                let idx_neq = manager.mk_not(idx_eq);
                let base_read = manager.mk_select(base, j);
                let miss = manager.mk_eq(read_v, base_read);
                candidates.push(manager.mk_implies(idx_neq, miss));
                upward_defined.insert((var, j));
            }
        }
    }
    upward_defined
}

/// Flow `from`'s closed read-index set into `to`'s (one dataflow step of the
/// upward closure in [`build_connected_upward_read_over_write`]).
fn flow_indices(
    idx_closure: &mut FxHashMap<TermId, Vec<TermId>>,
    from: TermId,
    to: TermId,
    changed: &mut bool,
) {
    let Some(src) = idx_closure.get(&from).cloned() else {
        return;
    };
    let entry = idx_closure.entry(to).or_default();
    for j in src {
        if !entry.contains(&j) {
            entry.push(j);
            *changed = true;
        }
    }
}

/// The set of array terms whose store chains are *connected through an input
/// array equality* – an `Eq` atom from the user assertions that is not itself
/// a `var = store` alias definition.  Comparing two such chains pointwise
/// (which is what the upward read pass materialises) is only ever needed
/// between arrays the input actually equates; a chain with no equality
/// partner never needs its lower reads lifted, and lifting them anyway
/// cascades one read per link per level – the closure growth that stalls
/// deep `swap` / `storecomm` chains.
///
/// Seeded from the operands of non-alias input `Eq` atoms (either polarity: a
/// asserted disequality between two differently-based store chains is refuted
/// by the very same pointwise comparison) and closed DOWN each operand's alias
/// / store chain to the ultimate base, so every link that a compared read must
/// traverse is a member.
fn connected_array_set(collected: &ArrayStructure, manager: &TermManager) -> FxHashSet<TermId> {
    let mut connected: FxHashSet<TermId> = FxHashSet::default();
    let mut work: Vec<TermId> = Vec::new();
    for &(a, b) in &collected.eq_pairs {
        if !collected.input_eq_pairs.contains(&unordered_pair(a, b)) {
            continue;
        }
        if is_alias_pair(a, b, &collected.aliases) || is_alias_pair(b, a, &collected.aliases) {
            continue;
        }
        work.push(a);
        work.push(b);
    }
    while let Some(t) = work.pop() {
        if !connected.insert(t) {
            continue;
        }
        // Follow the term's own store chain down, and any asserted alias
        // definitions of it down their bases.
        let mut cur = t;
        while let Some((base, _, _)) = as_store(cur, manager) {
            if !connected.insert(base) {
                break;
            }
            cur = base;
        }
        if let Some(stores) = collected.aliases.get(&t) {
            for &store_term in stores {
                if let Some((base, _, _)) = as_store(store_term, manager)
                    && !connected.contains(&base)
                {
                    work.push(base);
                }
            }
        }
    }
    connected
}

/// Build the two read-over-write case-split implications for a
/// `select(store(base, store_idx, stored_val), index)` read.
fn row_implications(
    manager: &mut TermManager,
    select_term: TermId,
    store_idx: TermId,
    stored_val: TermId,
    base: TermId,
    index: TermId,
) -> (TermId, TermId) {
    let idx_eq = manager.mk_eq(store_idx, index);
    // RoW-1: (store_idx = index) ⇒ (select_term = stored_val)
    let hit = manager.mk_eq(select_term, stored_val);
    let row1 = manager.mk_implies(idx_eq, hit);
    // RoW-2: (store_idx != index) ⇒ (select_term = select(base, index))
    let idx_neq = manager.mk_not(idx_eq);
    let base_read = manager.mk_select(base, index);
    let miss = manager.mk_eq(select_term, base_read);
    let row2 = manager.mk_implies(idx_neq, miss);
    (row1, row2)
}

struct ReadCongruence<'a> {
    pairs: &'a FxHashSet<(TermId, TermId)>,
    euf: Option<&'a nixie_theories::euf::EufSolver>,
}

/// Build extensionality and select-congruence instances for every collected
/// array-sorted equality atom.  Returns the candidate lemmas and the set of
/// arrays that a *complete* finite-disjunction clause settles – reads on those
/// arrays need not be eagerly unfolded (the clause decides them), which is the
/// lever that makes a depth-60 `storecomm` chain one flat clause instead of a
/// 60-deep unfolding.
fn build_extensionality_and_congruence(
    manager: &mut TermManager,
    collected: &ArrayStructure,
    separated_pairs: &FxHashSet<(TermId, TermId)>,
    interface_pairs: &[(TermId, TermId)],
    congruence: ReadCongruence<'_>,
    existing_instances: &FxHashSet<TermId>,
    candidates: &mut Vec<TermId>,
    budget: &mut WitnessBudget,
    reverse_demands: &mut Vec<ReverseDemand>,
    decided_true: &FxHashSet<TermId>,
) -> FxHashSet<TermId> {
    let mut finite_decided: FxHashSet<TermId> = FxHashSet::default();
    // Extensionality candidate pairs: the asserted array equalities, PLUS
    // every (base, store_result) pair for a store that is *named by a
    // variable* (asserted `var = store(...)`), so an array and its write are
    // compared even when their (in)equality is only implied.
    //
    // Gated to aliased stores: base-extensionality is the ingredient that
    // decides the Stump-Barrett-Dill-Levitt `array_incompleteness1` /
    // `storeinv` shape (a variable equated to a write over a base array, where
    // the contradiction is whether the write forces `base = var`).  Applying
    // it to EVERY store – including the innermost write of a deep `storecomm`
    // chain – spawns extensionality pairs whose witness reads unfold the whole
    // chain, turning a sub-millisecond SAT into a multi-second solve or a
    // timeout.  Deep chains never need it: their (in)equality is already an
    // asserted atom whose own extensionality lemma decides them.
    // Set of store terms that some array variable is asserted equal to
    // (`var = store(...)`).  A store in this set is "named" by a variable, so
    // reconciling it against its own base array may be required to decide the
    // goal; a store that is NOT named (e.g. an internal link of a deep
    // `storecomm` chain) is already decided by the extensionality lemma on its
    // asserted (dis)equality atom and needs no base-extensionality.
    let aliased_stores: FxHashSet<TermId> = collected.aliases.values().flatten().copied().collect();
    let mut pairs: Vec<(TermId, TermId)> = collected.eq_pairs.clone();
    // Base `(array, store-of-that-array)` pairs feed finite-disjunction; they
    // are NOT eligible for a fresh-witness clause and no longer feed select
    // congruence (`build_connected_upward_read_over_write` carries the alias-shape
    // bridge as level-0 facts instead – see its doc comment).
    for &(base, result) in &collected.store_base_pairs {
        if aliased_stores.contains(&result)
            && !pairs.contains(&(base, result))
            && !pairs.contains(&(result, base))
        {
            pairs.push((base, result));
        }
    }
    // Interface pairs take part in extensionality (witness) decisions only;
    // finite-disjunction / congruence over them is covered by their own atoms.
    for &(a, b) in interface_pairs {
        let key = unordered_pair(a, b);
        if !pairs.iter().any(|&(x, y)| unordered_pair(x, y) == key) {
            pairs.push((a, b));
        }
    }
    for &(a, b) in &pairs {
        let mut pair_complete = false;
        // Fast path: finite-disjunction extensionality for two store chains
        // over a common (non-store) base.  This adds a flat clause (value-term
        // comparisons, no `select` / unfolding) that settles `storecomm`-style
        // pairs in one round.  It is generated IN ADDITION to (not instead of)
        // the fresh-witness extensionality below: that witness's `select(a,k)`
        // / `select(b,k)` terms can link this pair to other constraints a pure
        // value-disjunction misses (e.g. `cvc/read8`), so skipping it would
        // lose completeness.  The clause is cheap, and on the deep-chain goals
        // it dominates the search so the witness path adds little.
        // An adjacent swap – two chains over one base that differ only in
        // the order of two neighbouring writes – carries an exact fact the
        // two clauses below state: the arrays are equal once the swapped
        // writes touch different cells or write the same value.  It refutes
        // an asserted `a ≠ b` the moment the index disequality (or the value
        // equality) is decided, where the witness clause unfolded both
        // chains; it derives nothing for an asserted `a = b`, which the
        // write-map clause below settles as before.
        if let Some((lemmas, reverse)) =
            adjacent_swap_equivalence(a, b, &collected.aliases, manager, decided_true)
        {
            candidates.extend(lemmas);
            reverse_demands.extend(reverse);
        }
        if let Some(finite) = finite_disjunction_extensionality(manager, a, b, decided_true) {
            candidates.push(finite.forward);
            if !finite.reverse.clauses.is_empty() {
                reverse_demands.push(finite.reverse);
            }
            pair_complete = finite.is_complete;
            if finite.is_complete {
                // The clause decides `a = b` with no array-read unfolding.
                // Record both operands so `build_read_over_write` can skip the
                // eager full-chain unfold for reads on them (lazy one-level RoW
                // is sound and, since the search finishes once the clause fires,
                // never actually needs the deeper levels).
                finite_decided.insert(a);
                finite_decided.insert(b);
            }
        }
        // Extensionality: a = b ∨ select(a,k) != select(b,k), with a fresh but
        // deterministic witness index per unordered pair.  Minted ONLY for a
        // SEPARATED pair (`separated_pairs` – Z3's `new_diseq_eh` semantics):
        // an asserted input disequality, a pair the finished search proved
        // disequal in EUF, or a pair whose equality atom the candidate model
        // assigned false.  Extensionality exists to give a *demanded*
        // separation a concrete differing index; a pair nothing separates is
        // free to be equal in the model, and minting its witness anyway used
        // to unfold `select(a,k)` / `select(b,k)` through whole store chains
        // for every (base, store-of-it) pair of every chain link – the ~10-round
        // cascade that stalled deep `swap` / `storecomm` goals.  The demand
        // signal is made available by the interface-equality phase (Z3
        // `mk_interface_eqs`): cross-theory array pairs get their `a = b` atom
        // encoded so CDCL decides it, and a false decision lands the pair in
        // `separated_pairs` next round.
        //
        // Also skipped for a *self-alias* pair – one whose `a = b` IS an
        // asserted alias equality (`(= var store...)` collected in
        // [`ArrayStructure::aliases`]).  There `a = b` is a level-0 fact, so
        // the witness clause `a = b ∨ ...` is trivially satisfied and adds
        // nothing.  SOUND: the skipped clause is a tautology under the
        // level-0 alias, and the witness could never fire (`a ≠ b` is
        // impossible while the alias holds); the lemmas are retracted on `pop`
        // with the alias.
        let is_self_alias =
            is_alias_pair(a, b, &collected.aliases) || is_alias_pair(b, a, &collected.aliases);
        // A complete finite-disjunction clause also makes the witness redundant
        // (see [`finite_disjunction_extensionality`]: the flat value-disjunction
        // already decides `a = b`, and a fresh witness outside both store sets
        // can never witness `a ≠ b` over a shared base).
        if !(is_self_alias || pair_complete)
            && separated_pairs.contains(&unordered_pair(a, b))
            && let Some(domain) = array_domain(a, manager)
        {
            // Over a complete small domain, extensionality is a finite
            // disjunction. Larger domains retain the deterministic Skolem.
            let indices = match enumerable_index_values(manager, domain) {
                Some(indices) => indices,
                None => vec![extensionality_witness(manager, a, b, domain)],
            };
            let mut arms = vec![manager.mk_eq(a, b)];
            for index in indices {
                let read_a = manager.mk_select(a, index);
                let read_b = manager.mk_select(b, index);
                let reads_eq = manager.mk_eq(read_a, read_b);
                arms.push(manager.mk_not(reads_eq));
            }
            let ext = manager.mk_or(arms);
            // An extensionality instance already asserted in an earlier round
            // consumes no additional budget. Count distinct obligations, not
            // how often refinement revisits the same pair.
            if !existing_instances.contains(&ext) && !candidates.contains(&ext) {
                if budget.used >= MAX_ARRAY_WITNESS_PAIRS {
                    budget.exhausted = true;
                } else {
                    budget.used += 1;
                    candidates.push(ext);
                }
            }
        }

        // Both cases above already provide a complete path for every relevant
        // read without materialising the same read across this pair:
        //
        // * a level-0 alias is handled directly by alias-aware RoW, guarded by
        //   that asserted equality;
        // * a complete finite store-map clause characterises `a = b` at every
        //   index where the arrays can differ, while ordinary RoW handles any
        //   observed read on either operand.
        //
        // Generating select congruence here recursively copies every observed
        // index across an alias chain.  Those copied selects then seed more
        // RoW and congruence instances, creating the full array×index closure
        // even though none of the extra reads occurs in the input.  Conditional
        // inline equalities still take the congruence path below (and the
        // write-index path in `build_equality_read_congruence`).
        if is_self_alias || pair_complete {
            continue;
        }

        // Include active derived equalities as well as input equalities.
        // Synthetic base/store candidates above must not create arbitrary
        // new separations merely because their implication is vacuous.
        if !congruence.pairs.contains(&unordered_pair(a, b)) {
            continue;
        }
        let mut indices = array_domain(a, manager)
            .and_then(|domain| enumerable_index_values(manager, domain))
            .unwrap_or_default();
        if let Some(idxs) = collected.read_indices.get(&a) {
            for &idx in idxs {
                if !indices.contains(&idx) {
                    indices.push(idx);
                }
            }
        }
        if let Some(idxs) = collected.read_indices.get(&b) {
            for &idx in idxs {
                if !indices.contains(&idx) {
                    indices.push(idx);
                }
            }
        }
        for idx in indices {
            let read_a = manager.mk_select(a, idx);
            let read_b = manager.mk_select(b, idx);
            // Existing equal reads already satisfy this candidate's
            // obligation. Recheck on the next candidate rather than adding
            // redundant clauses that re-seed synthetic array equalities.
            if !collected.input_eq_pairs.contains(&unordered_pair(a, b))
                && let Some(euf) = congruence.euf
                && let (Some(na), Some(nb)) = (euf.term_to_node(read_a), euf.term_to_node(read_b))
                && euf.are_equal_immutable(na, nb)
            {
                continue;
            }
            let reads_eq = manager.mk_eq(read_a, read_b);
            let eq_ab = manager.mk_eq(a, b);
            let cong = manager.mk_implies(eq_ab, reads_eq);
            candidates.push(cong);
        }
    }
    finite_decided
}

/// Materialise (interning is idempotent) a deterministic extensionality witness
/// index variable for the unordered array pair `{a, b}`.  Using a name derived
/// from the two term ids keeps the witness stable across refinement rounds, so
/// the extensionality lemma for a given pair is asserted exactly once instead of
/// spawning a fresh variable each round.
fn extensionality_witness(
    manager: &mut TermManager,
    a: TermId,
    b: TermId,
    domain: SortId,
) -> TermId {
    let (lo, hi) = if a.raw() <= b.raw() {
        (a.raw(), b.raw())
    } else {
        (b.raw(), a.raw())
    };
    // The [`nixie_core::reserved::ARRAY_EXT_WITNESS_PREFIX`] prefix cannot collide with an SMT-LIB source symbol.
    let name = format!(
        "{}{lo}!{hi}",
        nixie_core::reserved::ARRAY_EXT_WITNESS_PREFIX
    );
    manager.mk_var(&name, domain)
}

/// Whether `term` is an extensionality witness index minted by
/// [`extensionality_witness`]: a variable whose name carries the
/// solver-internal [`nixie_core::reserved::ARRAY_EXT_WITNESS_PREFIX`] prefix (which cannot collide with an
/// SMT-LIB source symbol – the same guarantee the mint relies on).  A read
/// at such an index is a SYNTHETIC read: no input constraint mentions the
/// index, so its read-over-write content is instantiated model-based (see
/// the routing in [`build_read_over_write`]).
pub(crate) fn is_extensionality_witness(term: TermId, manager: &TermManager) -> bool {
    match manager.get(term).map(|t| &t.kind) {
        Some(TermKind::Var(name)) => {
            nixie_core::reserved::is_reserved_tag(manager.resolve_str(*name), "ext")
        }
        _ => false,
    }
}

/// If `term` is a `store`, return `(base, index, value)`.
fn as_store(term: TermId, manager: &TermManager) -> Option<(TermId, TermId, TermId)> {
    match manager.get(term)?.kind {
        TermKind::Store(base, index, value) => Some((base, index, value)),
        _ => None,
    }
}

/// `(select A i)` destructuring for the select-over-select arm of
/// [`build_read_over_write`].
fn as_select(term: TermId, manager: &TermManager) -> Option<(TermId, TermId)> {
    match manager.get(term)?.kind {
        TermKind::Select(array, index) => Some((array, index)),
        _ => None,
    }
}

/// Whether a chain of stores is written over a datatype field: two such
/// chains meet through the datatype theory, which the array families never
/// see (issue #191).
fn field_rooted(term: TermId, manager: &TermManager) -> bool {
    matches!(
        manager.get(chain_root(term, manager)).map(|t| &t.kind),
        Some(TermKind::DtSelector { .. })
    )
}

/// The array a chain of `store`s is written over: `b` for
/// `store(store(b, i, v), j, w)`, the term itself for a non-store.
fn chain_root(term: TermId, manager: &TermManager) -> TermId {
    let mut cur = term;
    while let Some((base, _, _)) = as_store(cur, manager) {
        cur = base;
    }
    cur
}

/// Whether `(a, b)` is a recorded `var = store` alias: `a` is a variable and
/// `b` is one of its asserted alias stores.  Used to detect *self-alias*
/// extensionality pairs whose `a = b` is a level-0 fact (so the fresh-witness
/// extensionality is a no-op tautology and can be skipped).
fn is_alias_pair(a: TermId, b: TermId, aliases: &FxHashMap<TermId, Vec<TermId>>) -> bool {
    aliases.get(&a).is_some_and(|stores| stores.contains(&b))
}

/// Whether `(a, b)` is the sole asserted store definition of `a`.
///
/// Only this unambiguous form may omit synthetic write-index congruence: with
/// two definitions `a = store(..i..)` and `a = store(..j..)`, each definition
/// has to be observed at the other definition's index to reconcile them.
fn is_unambiguous_alias_pair(
    a: TermId,
    b: TermId,
    aliases: &FxHashMap<TermId, Vec<TermId>>,
) -> bool {
    aliases
        .get(&a)
        .is_some_and(|stores| stores.len() == 1 && stores[0] == b)
}

/// If `term` is an array-sorted `ite`, return `(cond, then, else)`.
fn as_array_ite(term: TermId, manager: &TermManager) -> Option<(TermId, TermId, TermId)> {
    match manager.get(term)?.kind {
        TermKind::Ite(c, t, e) => Some((c, t, e)),
        _ => None,
    }
}

/// Normalise a direct (non-aliased) store chain `store(store(... store(base)
/// ...))` into `(base, entries)` with `entries` the outermost-write-wins
/// `{idx -> val}` map.  Returns `None` if `term` is not a `Store`-rooted
/// chain (a plain variable / select / UF normalises to itself with an empty
/// map, which is not useful here – callers gate on a non-empty map).
fn direct_store_map(
    term: TermId,
    manager: &TermManager,
) -> Option<(TermId, Vec<(TermId, TermId)>)> {
    let mut entries: Vec<(TermId, TermId)> = Vec::new();
    let mut cur = term;
    loop {
        match manager.get(cur)?.kind {
            TermKind::Store(base, idx, val) => {
                if !entries.iter().any(|(i, _)| *i == idx) {
                    entries.push((idx, val));
                }
                cur = base;
            }
            _ => return Some((cur, entries)),
        }
    }
}

/// Alias-aware store-map resolution: like [`direct_store_map`] but also follows
/// `var = store(...)` aliases so an array *variable* asserted equal to a store
/// chain resolves to that chain's write map.  Returns
/// `(base, entries, guard_pairs)` where `guard_pairs` is the list of
/// `(var, store_term)` alias equalities traversed (empty for a direct chain).
/// A variable with zero or more than one alias stops the walk (ambiguous).
/// Cycle-safe via a `visited` set.
fn aliased_store_map(
    term: TermId,
    aliases: &FxHashMap<TermId, Vec<TermId>>,
    manager: &TermManager,
) -> Option<StoreMap> {
    let mut entries: Vec<(TermId, TermId)> = Vec::new();
    let mut guard: Vec<(TermId, TermId)> = Vec::new();
    let mut cur = term;
    let mut visited: FxHashSet<TermId> = FxHashSet::default();
    loop {
        if !visited.insert(cur) {
            return None;
        }
        let Some(data) = manager.get(cur) else {
            return if entries.is_empty() {
                None
            } else {
                Some((cur, entries, guard))
            };
        };
        match data.kind {
            TermKind::Store(base, idx, val) => {
                if !entries.iter().any(|(i, _)| *i == idx) {
                    entries.push((idx, val));
                }
                cur = base;
            }
            TermKind::Var(_) => {
                if let Some(store_terms) = aliases.get(&cur)
                    && store_terms.len() == 1
                    && let Some((base2, idx2, val2)) = as_store(store_terms[0], manager)
                {
                    guard.push((cur, store_terms[0]));
                    if !entries.iter().any(|(i, _)| *i == idx2) {
                        entries.push((idx2, val2));
                    }
                    cur = base2;
                    continue;
                }
                return if entries.is_empty() {
                    None
                } else {
                    Some((cur, entries, guard))
                };
            }
            _ => {
                return if entries.is_empty() {
                    None
                } else {
                    Some((cur, entries, guard))
                };
            }
        }
    }
}

/// Whether `term` is a value the SAT + arithmetic + EUF core can decide
/// directly, without an array `select` unfolding – anything that is not a
/// `Select`, array-sorted `Ite`, or `Store`.  Used to tell when a
/// finite-disjunction clause is *complete* (decides the pair with no unfolding).
fn is_scalar_value(term: TermId, manager: &TermManager) -> bool {
    !matches!(
        manager.get(term).map(|d| &d.kind),
        Some(TermKind::Select(..) | TermKind::Ite(..) | TermKind::Store(..))
    )
}

/// The pairwise-distinctness guard for one store chain's write map.
///
/// A write map `{i₁→v₁, …, iₖ→vₖ}` is a faithful model of its chain **only
/// when the chain's index terms are pairwise distinct**: with `i = j`,
/// `store(store(a,i,x),j,y)` reads `y` at the shared index while the map
/// keeps both writes – and the two *orderings* of the same two writes keep
/// *different* survivors (`x` vs `y`), so a lemma built from the maps alone
/// can assert `a = b` for two arrays a model can separate.  Upstream v0.3.3's
/// `store_commutativity_without_distinctness_is_sat` control pins exactly
/// that: `i = j, x ≠ y` separates the two chains, and the unguarded
/// single-disjunct `a = b` lemma turned the satisfiable goal `unsat`.
///
/// Returns `None` when the guard is trivially true (at most one write, or
/// every pair provably distinct – e.g. the distinct literal indices of the
/// `storecomm` family) and `Some(t)` otherwise, with `t` the conjunction of
/// `iₚ ≠ i_q` over every unordered pair that is not provably distinct.
/// Same-term pairs are skipped: [`direct_store_map`] already collapsed them
/// by last-write-wins, which is exactly what shadowing does when the terms
/// are equal.
fn index_distinctness_guard(
    entries: &[(TermId, TermId)],
    manager: &mut TermManager,
) -> Option<TermId> {
    let mut conjuncts: Vec<TermId> = Vec::new();
    for p in 0..entries.len() {
        for q in (p + 1)..entries.len() {
            let (ip, iq) = (entries[p].0, entries[q].0);
            if ip == iq || provably_distinct_indices(ip, iq, manager) {
                continue;
            }
            let eq = manager.mk_eq(ip, iq);
            conjuncts.push(manager.mk_not(eq));
        }
    }
    match conjuncts.len() {
        0 => None,
        1 => Some(conjuncts[0]),
        _ => Some(manager.mk_and(conjuncts)),
    }
}

/// Coincidence literals one reverse clause of
/// [`finite_disjunction_extensionality`] may carry.  A one-sided index of one
/// chain is compared with every index of the other, so two chains with
/// disjoint index sets of `n` writes each would state `n²` of them; past this
/// the condition's reverse clause is left out (a valid clause omitted, never
/// an invalid one asserted – the pair then behaves as before this bound).
const MAX_REVERSE_COINCIDENCES: usize = 16;

/// The other direction of a clause whose first literal is an array equality
/// `(= a b)`, for a candidate that decided it TRUE: the clauses, and the
/// index pairs they compare across two chains (Int/Real terms that get a
/// trichotomy once the clauses are asserted).
struct ReverseDemand {
    clauses: Vec<TermId>,
    cross_pairs: Vec<(TermId, TermId)>,
}

/// What [`finite_disjunction_extensionality`] states for one pair.
struct FiniteDisjunction {
    /// `a = b ∨ ⋁ differ-conditions`.
    forward: TermId,
    /// The other direction, one clause per differ-condition (see the
    /// function's doc), demanded by a candidate that decides the equality.
    reverse: ReverseDemand,
    is_complete: bool,
}

/// Finite-disjunction extensionality for two store chains over a *common base*:
/// returns the valid lemma
/// `a = b ∨ ∨_{k∈K} val_a(k) ≠ val_b(k)`, where each `val_·(k)` is the chain's
/// value TERM at `k`.  Because the operands share a base, the two arrays can
/// differ only at `K`, so this one clause fully decides the pair – and it
/// compares value terms directly (no `select`, no read-over-write unfolding),
/// so a depth-60 `storecomm` chain becomes one flat clause instead of a 60-deep
/// unfolding that costs seconds per refinement round.  Returns `None` when the
/// precondition (common base + at least one store on each side) does not
/// hold, so the caller falls back to the fresh-witness extensionality.
///
/// The clause is stated **both ways**, the reverse on demand.  Forward alone
/// leaves `a = b` a literal the core may decide TRUE for free once a
/// differ-condition is settled – and a true array equality is a congruence
/// merge the lazy theory has no read to refute: two lemma-borne stores over
/// one base, `store(base, i1, e)` and `store(base, i2, e)` with `e = base[i2]`
/// and `e ≠ base[i1]`, merged in the candidate although they differ at `i1`,
/// and the model rendered from the merged class falsified the assertion that
/// named one of them (the `swap` cell `swap_invalid_t3_pp_sf_ai_00003_007`:
/// `unknown` where the verdict was `sat`).  So each differ-condition `D` is
/// also the conclusion of `a = b ∧ guards → agreement-or-coincidence`: for a
/// shared index `val_a = val_b`; for a one-sided index `k` of chain `a`,
/// `val_a(k) = base[k]` unless `k` is one of `b`'s indices by value (the maps
/// compare index terms, and two terms may denote one cell).  A true `a = b`
/// now carries its cell agreements, and the spurious merge is a conflict the
/// moment the values differ.
///
/// The reverse is **demanded, not volunteered**: built and asserted in a
/// round only for an equality that round's candidate decides TRUE
/// (`decided_true`, collected off the search's assignment by the caller).
/// Asserted for every pair, the clauses cost a search that never decides one
/// of these equalities true its atoms and splits – `cs_dekker` (QF_ANIA,
/// `unsat`) went from 50 s to past 200 s, `floppy2_..c_7` from 4 s to 66 s –
/// and merely built every round they cost the `floppy2` cells their
/// coincidence terms (48 s → 68 s).
fn finite_disjunction_extensionality(
    manager: &mut TermManager,
    a: TermId,
    b: TermId,
    decided_true: &FxHashSet<TermId>,
) -> Option<FiniteDisjunction> {
    // `is_complete` is true only when the clause decides `a = b` with no
    // array-select unfolding – a common free-variable base whose every
    // compared value is scalar (variable / constant / arithmetic / UF).
    // `storecomm` qualifies (base `a1`, values are free `e_i`); `swap`/`read8`
    // do not (values are `select`s), so their reads must still be unfolded
    // and the caller keeps the eager path.
    let (ba, ma) = direct_store_map(a, manager)?;
    let (bb, mb) = direct_store_map(b, manager)?;
    if ma.is_empty() || ba != bb {
        return None;
    }
    // The base must not itself be a `Store`: the one-sided disjuncts below read
    // `select(base, idx)`, and if `base` were a store chain those reads would
    // unfold (the very cost this lemma exists to avoid).  For the `storecomm`
    // family the base is a free array variable, so the reads stay opaque.
    if as_store(ba, manager).is_some() {
        return None;
    }
    let base = ba;
    // Each chain's write map is faithful only under that chain's own pairwise
    // index distinctness (see [`index_distinctness_guard`]).  The guard is
    // `None` (trivially true) for the `storecomm` family's distinct literal
    // indices, so the fast path is unchanged there; for symbolic or possibly
    // co-equal indices the lemma is emitted **guarded** – vacuous exactly in
    // the models where the maps lie – and `is_complete` stays `false` so the
    // caller still mints the fresh-witness extensionality clause for the pair.
    let guard_a = index_distinctness_guard(&ma, manager);
    let guard_b = index_distinctness_guard(&mb, manager);
    let unguarded = guard_a.is_none() && guard_b.is_none();
    // `is_complete`: the clause decides `a = b` with no array-read unfolding.
    // Requires (1) a free-variable base, (2) every compared value scalar, and
    // (3) the SAME index set on both sides – a differing index set forces a
    // one-sided `select(base, idx)` disjunct whose opaque read the SAT core
    // cannot settle instantly, so the eager chain unfold is still needed there.
    // (4) the lemma is unguarded: a guarded clause decides nothing in the
    // models where its antecedent is false, so the pair still needs its
    // witness clause.
    let is_complete = unguarded
        && matches!(manager.get(base).map(|d| &d.kind), Some(TermKind::Var(_)))
        && ma
            .iter()
            .chain(mb.iter())
            .all(|&(_, v)| is_scalar_value(v, manager));
    // Over a common base the two arrays can differ only at K = idx_a ∪ idx_b.
    // At a shared index they compare value-term to value-term; at a one-sided
    // index the writer's value compares to `select(base, idx)` (the unwritten
    // side).  All comparisons are on value terms / opaque base reads – no
    // read-over-write unfolding – so this is a flat clause regardless of chain
    // depth.
    // One differ-condition per entry: the negated agreement as the forward
    // clause states it.  The agreement itself, and – for a one-sided index –
    // the coincidences that excuse it (the other chain writes that cell too,
    // under another term for the same index), are collected for the reverse
    // clause only when the candidate decided `a = b` TRUE: built for every
    // pair, the terms alone cost the Automizer cells a round's worth of
    // interning each (`floppy2_..c_3`, 48 s → 68 s).
    let same = manager.mk_eq(a, b);
    let wanted = decided_true.contains(&same);
    let mut disjuncts: Vec<TermId> = vec![same];
    let mut cross_pairs: Vec<(TermId, TermId)> = Vec::new();
    struct Condition {
        agrees: Vec<TermId>,
        coincidences: Vec<TermId>,
    }
    let mut conditions: Vec<Condition> = Vec::new();
    fn numeric_pair(
        manager: &TermManager,
        l: TermId,
        r: TermId,
        cross_pairs: &mut Vec<(TermId, TermId)>,
    ) {
        let numeric = |t: &TermId| {
            manager.get(*t).is_some_and(|n| {
                n.sort == manager.sorts.int_sort || n.sort == manager.sorts.real_sort
            })
        };
        if l != r
            && numeric(&l)
            && numeric(&r)
            && !cross_pairs.contains(&(l, r))
            && !cross_pairs.contains(&(r, l))
        {
            cross_pairs.push((l, r));
        }
    }
    for (idx, va) in &ma {
        match mb.iter().find(|(i, _)| *i == *idx) {
            Some((_, vb)) if vb != va => {
                let eq = manager.mk_eq(*va, *vb);
                disjuncts.push(manager.mk_not(eq));
                if wanted {
                    conditions.push(Condition {
                        agrees: vec![eq],
                        coincidences: Vec::new(),
                    });
                }
            }
            Some(_) => {} // shared index, equal value terms – cannot witness a diff
            None => {
                // a-only:  a writes va, b reads select(base, idx).
                let br = manager.mk_select(base, *idx);
                let eq = manager.mk_eq(*va, br);
                disjuncts.push(manager.mk_not(eq));
                if wanted {
                    let mut coincidences = Vec::new();
                    for (j, _) in &mb {
                        numeric_pair(manager, *idx, *j, &mut cross_pairs);
                        coincidences.push(manager.mk_eq(*idx, *j));
                    }
                    conditions.push(Condition {
                        agrees: vec![eq],
                        coincidences,
                    });
                }
            }
        }
    }
    for (idx, vb) in &mb {
        if !ma.iter().any(|(i, _)| *i == *idx) {
            // b-only:  b writes vb, a reads select(base, idx).
            let br = manager.mk_select(base, *idx);
            let eq = manager.mk_eq(br, *vb);
            disjuncts.push(manager.mk_not(eq));
            if wanted {
                let mut coincidences = Vec::new();
                for (j, _) in &ma {
                    numeric_pair(manager, *idx, *j, &mut cross_pairs);
                    coincidences.push(manager.mk_eq(*idx, *j));
                }
                conditions.push(Condition {
                    agrees: vec![eq],
                    coincidences,
                });
            }
        }
    }
    // A single-disjunct lemma is just `a = b`, which is valid precisely when
    // the two chains write identical values to identical indices over an
    // identical base – sound to assert (guarded below when the indices are
    // not provably distinct), and it forces a conflict with any `not(= a b)`
    // that survives the guard.
    let clause = if disjuncts.len() == 1 {
        disjuncts[0]
    } else {
        manager.mk_or(disjuncts)
    };
    // Combine both chains' guards into one antecedent.  `guard_a`/`guard_b`
    // are `None` when trivially true, so the common `storecomm` case keeps the
    // exact lemma it had before this guard existed.
    let guards: Vec<TermId> = [guard_a, guard_b].into_iter().flatten().collect();
    let forward = match &guards[..] {
        [] => clause,
        [g] => manager.mk_implies(*g, clause),
        _ => {
            let both = manager.mk_and(guards.iter().copied());
            manager.mk_implies(both, clause)
        }
    };
    // The other direction, one clause per condition: `a = b ∧ guards →
    // agreement ∨ coincidences`.  With no condition the forward clause is
    // the unconditional `a = b`, and there is nothing to reverse.
    let mut reverse = Vec::with_capacity(conditions.len());
    if !conditions.is_empty() {
        let mut antecedent: Vec<TermId> = guards;
        antecedent.push(same);
        let antecedent = manager.mk_and(antecedent);
        for condition in conditions {
            if condition.coincidences.len() > MAX_REVERSE_COINCIDENCES {
                continue;
            }
            let mut literals = condition.coincidences;
            literals.extend(condition.agrees);
            let conclusion = if literals.len() == 1 {
                literals[0]
            } else {
                manager.mk_or(literals)
            };
            reverse.push(manager.mk_implies(antecedent, conclusion));
        }
    }
    Some(FiniteDisjunction {
        forward,
        reverse: ReverseDemand {
            clauses: reverse,
            cross_pairs,
        },
        is_complete,
    })
}

/// An adjacent store swap between two chains over one base: two flat
/// clauses stating that the arrays are equal once the swapped writes touch
/// different cells or write the same value.
///
/// The two operands are resolved through their `var = store` aliases into
/// ORDERED write lists (outermost write first, no last-write-wins collapse –
/// the order is the point) over a common base.  When the lists share an
/// innermost prefix and an outermost suffix term for term, and differ only in
/// two neighbouring writes that trade places – `(i, u)` then `(j, v)` against
/// `(j, v)` then `(i, u)` – the two arrays differ at most at the one cell the
/// writes share when `i = j`, so `i ≠ j ∨ u = v → (= a b)` holds whatever the
/// suffix writes (a suffix write at the shared cell is a further case of
/// equality, left to the ordinary path: stating it would add one arithmetic
/// atom per suffix write, and the search was measured to wander into those
/// atoms – 2.4× the conflicts on a satisfiable aliased swap with sixteen
/// writes either side).  The implication is the two clauses of
/// `(⋀ aliases ∧ (i ≠ j ∨ u = v)) → (= a b)`, each guarded by the alias
/// equalities the resolution walked (units when they are asserted, as in the
/// `swap` family).  `None` for every other shape.
fn adjacent_swap_equivalence(
    a: TermId,
    b: TermId,
    aliases: &FxHashMap<TermId, Vec<TermId>>,
    manager: &mut TermManager,
    decided_true: &FxHashSet<TermId>,
) -> Option<(Vec<TermId>, Option<ReverseDemand>)> {
    let (base_a, chain_a, guards_a) = ordered_store_chain(a, aliases, manager)?;
    let (base_b, chain_b, guards_b) = ordered_store_chain(b, aliases, manager)?;
    if base_a != base_b || chain_a.len() != chain_b.len() || chain_a.len() < 2 {
        return None;
    }
    // Outermost first: the innermost writes are the common prefix, compared
    // from the end of the lists.
    let n = chain_a.len();
    let mut prefix = 0usize;
    while prefix + 2 <= n && chain_a[n - 1 - prefix] == chain_b[n - 1 - prefix] {
        prefix += 1;
    }
    if prefix + 2 > n {
        return None;
    }
    let at = n - 2 - prefix;
    // The suffix applied after the swap: identical term for term.
    if chain_a[..at] != chain_b[..at] {
        return None;
    }
    let ((i, u), (j, v)) = (chain_a[at], chain_a[at + 1]);
    // The two writes trade places: `a` applies `(i, u)` then `(j, v)`, `b`
    // the other way round (in application order; `first` is the later write).
    if (j, v) != chain_b[at] || (i, u) != chain_b[at + 1] {
        return None;
    }
    let mut negated_aliases: Vec<TermId> = Vec::with_capacity(guards_a.len() + guards_b.len());
    for &(var, store) in guards_a.iter().chain(guards_b.iter()) {
        let alias = manager.mk_eq(var, store);
        negated_aliases.push(manager.mk_not(alias));
    }
    negated_aliases.sort_unstable_by_key(|t| t.raw());
    negated_aliases.dedup();
    let same = manager.mk_eq(a, b);
    let cells_coincide = manager.mk_eq(i, j);
    let values_differ = {
        let values_agree = manager.mk_eq(u, v);
        manager.mk_not(values_agree)
    };
    // `(aliases ∧ (i ≠ j ∨ u = v)) → (= a b)`, distributed into its two
    // clauses `(i = j ∨ ¬aliases ∨ (= a b))` and `(u ≠ v ∨ ¬aliases ∨ (= a b))`:
    // flat, no auxiliary variable.
    let mut first = negated_aliases.clone();
    first.push(cells_coincide);
    first.push(same);
    let mut second = negated_aliases.clone();
    second.push(values_differ);
    second.push(same);
    // The other direction: `aliases ∧ a = b → i ≠ j ∨ u = v ∨ a suffix write
    // hits the shared cell`.  Forward alone leaves `a = b` free once both
    // clauses are satisfied by their first literals – the writes share a cell
    // and differ – and a true array equality is a congruence merge no read
    // may be there to refute (see [`finite_disjunction_extensionality`]).
    // With `i = j` the two chains read `v` and `u` at that cell, so equal
    // chains need `u = v` – unless a write of the common outer suffix lands
    // on the same cell afterwards and covers the difference (the "further
    // case of equality" the forward direction leaves to the ordinary path).
    // That case is an index coincidence by value, so it is stated as one.
    // Built only for a candidate that decided `a = b` TRUE (the same
    // demand rule as the finite-disjunction reverse).
    let reverse = decided_true.contains(&same).then(|| {
        let mut third = negated_aliases;
        third.push(manager.mk_not(same));
        third.push(manager.mk_not(cells_coincide));
        third.push(manager.mk_eq(u, v));
        for (suffix_index, _) in &chain_a[..at] {
            third.push(manager.mk_eq(*suffix_index, i));
        }
        ReverseDemand {
            clauses: vec![manager.mk_or(third)],
            cross_pairs: Vec::new(),
        }
    });
    Some((vec![manager.mk_or(first), manager.mk_or(second)], reverse))
}

/// An array term resolved through its `var = store` aliases into its ordered
/// chain of writes over the base: `(base, writes outermost first, the alias
/// equalities walked)`.  The writes are NOT collapsed by last-write-wins –
/// the order and the repetitions are what [`adjacent_swap_equivalence`]
/// reads.  `None` for a term with no store, or whose alias is ambiguous or
/// cyclic.
fn ordered_store_chain(
    term: TermId,
    aliases: &FxHashMap<TermId, Vec<TermId>>,
    manager: &TermManager,
) -> Option<(TermId, Vec<(TermId, TermId)>, Vec<(TermId, TermId)>)> {
    let mut writes: Vec<(TermId, TermId)> = Vec::new();
    let mut guards: Vec<(TermId, TermId)> = Vec::new();
    let mut visited: FxHashSet<TermId> = FxHashSet::default();
    let mut cur = term;
    loop {
        if !visited.insert(cur) {
            return None;
        }
        let data = manager.get(cur)?;
        match data.kind {
            TermKind::Store(base, idx, val) => {
                writes.push((idx, val));
                cur = base;
            }
            TermKind::Var(_) => {
                let Some(store_terms) = aliases.get(&cur) else {
                    break;
                };
                let [store] = store_terms.as_slice() else {
                    return None;
                };
                let (base, idx, val) = as_store(*store, manager)?;
                guards.push((cur, *store));
                writes.push((idx, val));
                cur = base;
            }
            _ => break,
        }
    }
    if writes.is_empty() {
        return None;
    }
    Some((cur, writes, guards))
}

/// Whether `term` has an array sort.
fn is_array_sorted(term: TermId, manager: &TermManager) -> bool {
    manager
        .get(term)
        .and_then(|d| manager.sorts.get(d.sort))
        .is_some_and(|s| matches!(s.kind, SortKind::Array { .. }))
}

/// The domain (index) sort of `term`'s array sort, if `term` is array-sorted.
fn array_domain(term: TermId, manager: &TermManager) -> Option<SortId> {
    let sort = manager.get(term)?.sort;
    match manager.sorts.get(sort)?.kind {
        SortKind::Array { domain, .. } => Some(domain),
        _ => None,
    }
}

#[cfg(test)]
mod s8_iterative_tests;

#[cfg(test)]
mod store_self_read_tests;

#[cfg(test)]
mod conditional_alias_tests;

#[cfg(test)]
mod derived_equality_tests;

/// Read a well-sorted qualified constant array. The reserved symbol alone is
/// insufficient: raw AST clients can construct malformed applications.
pub(crate) fn const_array_default(term: TermId, manager: &TermManager) -> Option<TermId> {
    let data = manager.get(term)?;
    let TermKind::Apply { func, args } = &data.kind else {
        return None;
    };
    if manager.resolve_str(*func) != nixie_core::reserved::CONST_ARRAY_FUNC {
        return None;
    }
    let [default] = args.as_slice() else {
        return None;
    };
    let SortKind::Array { range, .. } = manager.sorts.get(data.sort)?.kind else {
        return None;
    };
    (manager.get(*default)?.sort == range).then_some(*default)
}
