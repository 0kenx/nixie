//! Independent result certification at the public solver exit gate.
//!
//! `Sat` is accepted only when a concrete model evaluates every active,
//! original assertion to `true`. `Unsat` is accepted only when a fresh
//! canonical Tseitin encoding of the original assertions is refuted and the
//! resulting LRAT transcript is checked – over the skeleton alone, or over
//! the skeleton with the theory clauses this gate has verified itself:
//! recorded lemmas, by congruence closure (`verify_euf_lemma`) or by a
//! Farkas certificate (`lia`), and the clauses that block a candidate model
//! those verifiers refute. Unsupported or incomplete certificates fail
//! closed to `Unknown`.

#[cfg(feature = "std")]
#[path = "cp_proof.rs"]
pub(crate) mod cp_proof;

use super::Solver;
use super::types::{CertificationMode, Model, SolverResult};
use crate::prelude::*;
use nixie_core::ast::{
    CachedEvaluator, Model as CertificateModel, ModelValue, TermId, TermKind, TermManager,
};
use nixie_sat::Lit;
#[cfg(feature = "std")]
use nixie_sat::{Solver as SatSolver, SolverResult as SatResult};
use num_bigint::BigInt;
use num_rational::BigRational;

/// One strategy of the solver's unified model checker (ADR 0027 rule 3).
///
/// Every strategy shares one contract: a candidate is certified only when
/// every active assertion is decided true under it; otherwise the strategy
/// declines or refutes and never fabricates `Sat`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum CertStrategy {
    /// Independent exit-gate certificate (`CachedEvaluator`, congruence, CP).
    IndependentExit,
    /// Exact value-only evaluation of assertions (`model_eval`).
    ExactValue,
    /// Symbolic finite-region / real quantified certification (`mbqi::model_certify`).
    QuantifiedSymbolic,
    /// Quantified array completion search and certification (`array_completion_certify`).
    ArrayCompletion,
    /// Unpinned uninterpreted-function consistency check (`uf_consistency`).
    UfConsistency,
}

/// Unified verdict of a [`CertStrategy`] run on the current candidate model.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum CertOutcome {
    /// Every active assertion is decided true under the candidate.
    Certified,
    /// At least one active assertion is concretely falsified under the candidate.
    Refuted(String),
    /// The strategy declined (fragment or budget); never treated as certified.
    Declined(String),
}

impl CertOutcome {
    /// Whether the strategy positively certified the candidate model.
    #[must_use]
    pub(crate) fn is_certified(&self) -> bool {
        matches!(self, Self::Certified)
    }
}

impl Solver {
    /// Unified entry point for model certification (ADR 0027 rule 3): dispatch
    /// one [`CertStrategy`] against the current candidate model under the
    /// shared "certified iff every active assertion is decided true" contract.
    pub(crate) fn check_model_with(
        &mut self,
        strategy: CertStrategy,
        manager: &mut TermManager,
    ) -> CertOutcome {
        nixie_core::stack_guard!(CertOutcome::Declined("stack budget exhausted".to_string()));
        match strategy {
            CertStrategy::IndependentExit => match self.certify_sat(manager) {
                Ok(()) => CertOutcome::Certified,
                Err(reason) => {
                    if reason.contains("falsifies") {
                        CertOutcome::Refuted(reason)
                    } else {
                        CertOutcome::Declined(reason)
                    }
                }
            },
            CertStrategy::ExactValue => match self.model_certificate_status(manager) {
                super::model_eval::CertStatus::Pass => CertOutcome::Certified,
                super::model_eval::CertStatus::Refuted => {
                    CertOutcome::Refuted("candidate model refutes an active assertion".to_string())
                }
                super::model_eval::CertStatus::Undecided => {
                    CertOutcome::Declined("exact value evaluator declined".to_string())
                }
            },
            CertStrategy::QuantifiedSymbolic => {
                if self.certify_quantified_sat(manager) {
                    CertOutcome::Certified
                } else {
                    CertOutcome::Declined("symbolic quantified certifier declined".to_string())
                }
            }
            CertStrategy::ArrayCompletion => {
                if self.certify_sat_by_array_completion(manager) {
                    CertOutcome::Certified
                } else {
                    CertOutcome::Declined("array completion certifier declined".to_string())
                }
            }
            CertStrategy::UfConsistency => {
                if self.functional_collision_lemmas(manager, false).is_empty()
                    && self.unpinned_function_model_is_consistent(manager)
                {
                    CertOutcome::Certified
                } else {
                    CertOutcome::Refuted("unverified function interpretation".to_string())
                }
            }
        }
    }

    /// Apply the configured result certificate policy to a raw solver result.
    pub(super) fn certify_result(
        &mut self,
        raw_result: SolverResult,
        manager: &mut TermManager,
    ) -> SolverResult {
        nixie_core::stack_guard!(SolverResult::Unknown);
        if raw_result == SolverResult::Unknown && self.user_state.active() {
            return raw_result;
        }
        if self.config.certification_mode != CertificationMode::Certified {
            // The reason a gate of `check` recorded stands: clearing it here
            // reported every such `unknown` as `incomplete`.
            return raw_result;
        }
        // Certified mode decides the verdict again from scratch, so a reason
        // recorded on the way is not its verdict's.
        self.outcome.certification_failure = None;

        let checked = match raw_result {
            SolverResult::Sat => {
                match self.check_model_with(CertStrategy::IndependentExit, manager) {
                    CertOutcome::Certified => Ok(()),
                    CertOutcome::Refuted(reason) | CertOutcome::Declined(reason) => Err(reason),
                }
            }
            SolverResult::Unsat => self.certify_unsat(manager),
            SolverResult::Unknown => return SolverResult::Unknown,
        };

        match checked {
            Ok(()) => raw_result,
            Err(reason) => {
                #[cfg(feature = "std")]
                {
                    self.user_state.cp_proof = None;
                }
                self.outcome.certification_failure = Some(reason);
                self.outcome.model = None;
                self.outcome.unsat_core = None;
                SolverResult::Unknown
            }
        }
    }

    /// Check a concrete witness against the original active assertion DAG.
    pub(super) fn certify_sat(&self, manager: &mut TermManager) -> Result<(), String> {
        let model = self
            .outcome
            .model
            .as_ref()
            .ok_or_else(|| "candidate Sat verdict did not include a model".to_string())?;
        let mut budget = 10_000_000;
        for original in &self.user_state.cp_originals {
            original
                .check_encoding(manager)
                .map_err(|e| e.to_string())?;
            original
                .check_model(
                    |atom| match self.eval_in_model_outcome(atom, model, manager, 0) {
                        super::model_eval::EvalOutcome::Value(super::EvalVal::Bool(b)) => Some(b),
                        _ => None,
                    },
                    &mut budget,
                )
                .map_err(|e| e.to_string())?;
        }
        let mut certificate = certificate_model(model, manager);
        self.complete_uninterpreted_witnesses(&mut certificate, manager);
        let mut evaluator = CachedEvaluator::new(manager, &certificate);
        if tracing::enabled!(target: "nixie_solver::cert", tracing::Level::DEBUG) {
            for (&term, value) in certificate.assignments() {
                tracing::debug!(target: "nixie_solver::cert",
                    "[cert] {:?} -> {value:?}",
                    manager.get(term).map(|t| &t.kind)
                );
            }
        }
        for (i, &assertion) in self.certification_roots().iter().enumerate() {
            if tracing::enabled!(target: "nixie_solver::cert", tracing::Level::DEBUG) {
                tracing::debug!(target: "nixie_solver::cert", "[cert] assertion {i} = {:?}", evaluator.eval(assertion));
            }
            match evaluator.validate_assertion(assertion) {
                Ok(true) => {}
                Ok(false) => {
                    return Err("candidate model falsifies an active assertion".to_string());
                }
                Err(error) => {
                    return Err(format!(
                        "candidate model could not be completely checked: {error}"
                    ));
                }
            }
        }
        // A per-application lookup table is a genuine first-order structure
        // only if it is well-defined: equal argument values must map to
        // equal results. The EUF congruence classes used to *propose* the
        // witness values satisfy this by construction; the check below
        // verifies it independently, so the certificate never trusts the
        // theory solver's class assignment (a broken closure can only make
        // certification fail, never pass).
        self.check_application_congruence(&mut evaluator, manager)
    }

    /// Complete the certificate with abstract witnesses for reachable
    /// terms of uninterpreted sorts.
    ///
    /// The candidate is built by a small, independent **congruence closure**
    /// over the reachable ground terms:
    ///
    /// * seed unions from the EUF congruence classes (pure candidate – a
    ///   wrong class can only fail certification, never pass it),
    /// * union both sides of equalities the assertions guarantee true
    ///   (top level and through `and` conjuncts – an equality under `or`,
    ///   `not` or `ite` is not known true and is deliberately skipped),
    /// * close under congruence: applications of one function whose
    ///   arguments are class-equal are unioned, to fixpoint.
    ///
    /// One witness index is then allocated per class root. This repairs the
    /// coverage hole where the solver satisfied an application equality at
    /// the SAT level without an EUF merge (e.g. `f` applied to an
    /// `ite`-over-uninterpreted-sort term the E-graph never interned): the
    /// asserted-equality seed unions it directly.
    ///
    /// The closure is *candidate construction only* – the assertion
    /// evaluation and [`Self::check_application_congruence`] verify the
    /// result; an unsound closure can only make certification fail.
    fn complete_uninterpreted_witnesses(
        &self,
        certificate: &mut CertificateModel,
        manager: &TermManager,
    ) {
        use nixie_core::ast::traversal::get_children;
        use nixie_core::sort::SortKind;

        // ======== 1. collect reachable terms (deterministic walk order) ========
        let mut terms: Vec<TermId> = Vec::new();
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        let mut stack: Vec<TermId> = self.certification_roots();
        while let Some(id) = stack.pop() {
            if !visited.insert(id) {
                continue;
            }
            let Some(term) = manager.get(id) else {
                continue;
            };
            terms.push(id);
            for child in get_children(&term.kind) {
                stack.push(child);
            }
        }

        let is_uninterpreted = |id: TermId| -> bool {
            manager
                .get(id)
                .and_then(|t| manager.sorts.get(t.sort))
                .is_some_and(|s| matches!(s.kind, SortKind::Uninterpreted(_)))
        };

        // ======== 2. union-find over the uninterpreted-sorted terms ========
        // Parent map; a term absent from the map is its own root.
        let mut parent: FxHashMap<TermId, TermId> = FxHashMap::default();
        fn find(parent: &mut FxHashMap<TermId, TermId>, x: TermId) -> TermId {
            let mut root = x;
            while let Some(&p) = parent.get(&root)
                && p != root
            {
                root = p;
            }
            // Path compression.
            let mut cur = x;
            while let Some(&p) = parent.get(&cur)
                && p != root
            {
                parent.insert(cur, root);
                cur = p;
            }
            root
        }
        let union = |parent: &mut FxHashMap<TermId, TermId>, a: TermId, b: TermId| {
            let (ra, rb) = (find(parent, a), find(parent, b));
            if ra != rb {
                // Deterministic root choice: the larger TermId wins.
                let (keep, redirect) = if ra > rb { (ra, rb) } else { (rb, ra) };
                parent.insert(redirect, keep);
                parent.entry(keep).or_insert(keep);
            }
        };

        // Register every uninterpreted-sorted constant and application so
        // later lookups find them.
        for &id in &terms {
            if let Some(term) = manager.get(id)
                && matches!(term.kind, TermKind::Var(_) | TermKind::Apply { .. })
                && is_uninterpreted(id)
            {
                parent.entry(id).or_insert(id);
            }
        }

        // Seed 1: EUF congruence classes (rep -> first member seen).
        let mut euf_reps: FxHashMap<u32, TermId> = FxHashMap::default();
        for &id in &terms {
            if parent.contains_key(&id)
                && let Some(rep) = self.euf_class_representative(id)
                && let Some(&first) = euf_reps.get(&rep)
            {
                union(&mut parent, id, first);
            } else if parent.contains_key(&id) {
                if let Some(rep) = self.euf_class_representative(id) {
                    euf_reps.insert(rep, id);
                }
            }
        }

        // Seed 2: equalities the assertions guarantee true – the roots
        // themselves and, recursively, the conjuncts of top-level `and`s.
        // An equality anywhere else (`or`, `not`, `ite`, …) is not known
        // true; skipping it can only lose coverage, never soundness.
        let mut guarantee_stack: Vec<TermId> = self.certification_roots();
        let mut seen_guarantees: FxHashSet<TermId> = FxHashSet::default();
        while let Some(id) = guarantee_stack.pop() {
            if !seen_guarantees.insert(id) {
                continue;
            }
            let Some(term) = manager.get(id) else {
                continue;
            };
            match &term.kind {
                TermKind::And(args) => {
                    for &arg in args.iter() {
                        guarantee_stack.push(arg);
                    }
                }
                TermKind::Eq(lhs, rhs)
                    if is_uninterpreted(*lhs)
                        && is_uninterpreted(*rhs)
                        && parent.contains_key(lhs)
                        && parent.contains_key(rhs) =>
                {
                    union(&mut parent, *lhs, *rhs);
                }
                _ => {}
            }
        }

        // Seed 3 / fixpoint: congruence – applications of one function
        // with class-equal argument tuples are unioned. Iterate until no
        // union fires (each pass is O(applies); the fixpoint is bounded by
        // the class count).
        let mut applications: Vec<TermId> = Vec::new();
        for &id in &terms {
            if let Some(term) = manager.get(id)
                && matches!(term.kind, TermKind::Apply { .. })
                && parent.contains_key(&id)
            {
                applications.push(id);
            }
        }
        loop {
            let mut changed = false;
            // signature -> one member seen with it
            let mut sigs: FxHashMap<
                (nixie_core::interner::Spur, smallvec::SmallVec<[TermId; 4]>),
                TermId,
            > = FxHashMap::default();
            for &app in &applications {
                let Some(TermKind::Apply { func, args }) = manager.get(app).map(|t| &t.kind) else {
                    continue;
                };
                let mut key: smallvec::SmallVec<[TermId; 4]> = smallvec::SmallVec::new();
                for &arg in args.iter() {
                    key.push(find(&mut parent, arg));
                }
                match sigs.entry((*func, key)) {
                    hash_map::Entry::Occupied(first) => {
                        let first = *first.get();
                        let before_a = find(&mut parent, app);
                        let before_b = find(&mut parent, first);
                        if before_a != before_b {
                            union(&mut parent, app, first);
                            changed = true;
                        }
                    }
                    hash_map::Entry::Vacant(slot) => {
                        slot.insert(app);
                    }
                }
            }
            if !changed {
                break;
            }
        }

        // ======== 3. allocate one witness per class root ========
        let mut witness_index: FxHashMap<TermId, u64> = FxHashMap::default();
        for &id in &terms {
            if let Some(term) = manager.get(id)
                && matches!(term.kind, TermKind::Var(_) | TermKind::Apply { .. })
                && is_uninterpreted(id)
            {
                let root = find(&mut parent, id);
                let next = witness_index.len() as u64;
                let index = *witness_index.entry(root).or_insert(next);
                let sort = manager.get(id).map_or(term.sort, |t| t.sort);
                certificate.assign_uninterpreted(id, sort, index);
            }
        }
    }

    /// Independent well-definedness check for the certificate's function
    /// table: over every `Apply` term reachable from the assertions that
    /// fully evaluates, group by (function, argument values) and require a
    /// single result value. An application that does not evaluate played
    /// no role in the checked verdict (the Boolean fold short-circuits
    /// past unevaluated subterms), so skipping it is sound.
    ///
    /// Values are keyed by their exact `Debug` form – for the `ModelValue`
    /// variants this is injective (each variant is prefixed distinctly and
    /// the payloads print exactly), so equal keys mean equal values and the
    /// grouping is exact.
    fn check_application_congruence(
        &self,
        evaluator: &mut CachedEvaluator<'_>,
        manager: &TermManager,
    ) -> Result<(), String> {
        use nixie_core::ast::traversal::get_children;
        use nixie_core::interner::Spur;

        let mut table: FxHashMap<(Spur, String), String> = FxHashMap::default();
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        let mut stack: Vec<TermId> = self.certification_roots();
        while let Some(id) = stack.pop() {
            if !visited.insert(id) {
                continue;
            }
            let Some(term) = manager.get(id) else {
                continue;
            };
            if let TermKind::Apply { func, args } = &term.kind {
                let mut arg_key = String::new();
                let mut complete = true;
                for &arg in args.iter() {
                    match evaluator.eval(arg) {
                        Some(value) => {
                            arg_key.push_str(&format!("{value:?};"));
                        }
                        None => {
                            complete = false;
                            break;
                        }
                    }
                }
                // The application's own value is part of the same
                // completeness requirement: without it the term could not
                // have contributed to any checked assertion.
                if complete && let Some(result) = evaluator.eval(id) {
                    let result_key = format!("{result:?}");
                    match table.entry((*func, arg_key)) {
                        hash_map::Entry::Occupied(existing) => {
                            if *existing.get() != result_key {
                                return Err(
                                    "candidate function interpretation is not well-defined: congruent arguments map to different values".to_string(),
                                );
                            }
                        }
                        hash_map::Entry::Vacant(slot) => {
                            slot.insert(result_key);
                        }
                    }
                }
            }
            for child in get_children(&term.kind) {
                stack.push(child);
            }
        }
        Ok(())
    }

    /// Check an LRAT-backed canonical refutation of the original assertions.
    #[cfg(feature = "std")]
    fn certify_unsat(&self, manager: &mut TermManager) -> Result<(), String> {
        if self.user_state.active() {
            return self
                .user_state
                .cp_proof
                .as_ref()
                .ok_or_else(|| "missing complete CP refutation".to_string())?
                .check(
                    &self.user_state.cp_originals,
                    &self.user_state.graph_statements,
                    &self.cp_user_assertions(),
                    manager,
                    10_000_000,
                );
        }
        // The finite-field ideal-membership / pigeonhole certificate
        // (FF design §8, the "easy half"): re-encode the named literals
        // and re-multiply the cofactors in exact arithmetic – one pass,
        // independent of the Gröbner machinery that produced them. The
        // literals must each be conjuncts of the active assertions
        // (entailment); refuting them refutes the goal.
        if let Some((certificate, literals)) = &self.ff.ff_certificate {
            if literals.iter().all(|l| {
                assertion_spine_contains(manager, &self.asserted.certificate_assertions, *l)
            }) && certificate.verify(manager, literals)
            {
                return Ok(());
            }
            return Err("finite-field UNSAT certificate failed verification".to_string());
        }
        let mut checker = BooleanLratChecker::new();
        checker.assert_all(&self.asserted.certificate_assertions, manager)?;
        // Independently verified EUF theory lemmas recorded during the
        // search (proof-carrying: nothing is trusted until each lemma
        // passes the congruence-closure check inside `assert_euf_lemmas`).
        if !self.derived_reasons.lemma_log_poisoned
            && !self.derived_reasons.theory_lemmas.is_empty()
        {
            let skipped = checker.assert_euf_lemmas(&self.derived_reasons.theory_lemmas, manager);
            #[cfg(feature = "std")]
            if skipped > 0 && tracing::enabled!(target: "nixie_solver::cert", tracing::Level::DEBUG)
            {
                tracing::debug!(
                    target: "nixie_solver::cert",
                    "[cert] {} of {} recorded lemmas skipped (outside verifier fragments)",
                    skipped,
                    self.derived_reasons.theory_lemmas.len()
                );
            }
        }
        checker.verify_unsat(&self.asserted.certificate_assertions, manager)
    }

    #[cfg(not(feature = "std"))]
    fn certify_unsat(&self, _manager: &mut TermManager) -> Result<(), String> {
        Err("certified Unsat checking requires the std feature".to_string())
    }
}

/// Whether `needle` appears on the asserted conjunct spine of the
/// assertion list (top-level assertions and their `and` conjuncts – the
/// positions whose truth the assertions guarantee).
fn assertion_spine_contains(manager: &TermManager, assertions: &[TermId], needle: TermId) -> bool {
    let mut stack: Vec<TermId> = assertions.to_vec();
    let mut seen: FxHashSet<TermId> = FxHashSet::default();
    while let Some(t) = stack.pop() {
        if !seen.insert(t) {
            continue;
        }
        let Some(term) = manager.get(t) else {
            continue;
        };
        if t == needle {
            return true;
        }
        if let TermKind::And(children) = &term.kind {
            stack.extend(children.iter().copied());
        }
    }
    false
}

/// Convert the solver's term-valued model into the exact, deliberately small
/// model format consumed by `nixie-core`'s independent AST validator.
///
/// Unsupported values are omitted rather than guessed. If a reachable
/// assertion needs one, the evaluator reports that it could not completely
/// check the witness and certified mode returns `Unknown`.
fn certificate_model(model: &Model, manager: &TermManager) -> CertificateModel {
    let mut certificate = CertificateModel::new();
    for (&term, &value_term) in model.assignments() {
        let Some(value) = concrete_value(value_term, model, manager) else {
            continue;
        };
        match value {
            ModelValue::Bool(value) => certificate.assign_bool(term, value),
            ModelValue::Int(value) => certificate.assign_int(term, value),
            ModelValue::Real(value) => certificate.assign_real(term, value),
            ModelValue::BitVec { value, width } => {
                certificate.assign_bitvec_big(term, value, width);
            }
            ModelValue::Uninterpreted { sort, id } => {
                certificate.assign_uninterpreted(term, sort, id);
            }
            ModelValue::FiniteField { value, field } => {
                certificate.assign_ff(term, value.clone(), field);
            }
        }
    }
    certificate
}

/// Decode a concrete value term, following model aliases with a hard bound.
fn concrete_value(
    mut value_term: TermId,
    model: &Model,
    manager: &TermManager,
) -> Option<ModelValue> {
    for _ in 0..=model.size() {
        let term = manager.get(value_term)?;
        return match &term.kind {
            TermKind::True => Some(ModelValue::Bool(true)),
            TermKind::False => Some(ModelValue::Bool(false)),
            TermKind::IntConst(value) => Some(ModelValue::Int(value.clone())),
            TermKind::RealConst(value) => Some(ModelValue::Real(BigRational::new(
                BigInt::from(*value.numer()),
                BigInt::from(*value.denom()),
            ))),
            TermKind::BitVecConst { value, width } if *width != 0 => {
                Some(ModelValue::from_bitvec_int(value, *width))
            }
            // A field element value term: already normalized into [0, p).
            TermKind::FfConst { value, field } => Some(ModelValue::FiniteField {
                value: value.clone(),
                field: *field,
            }),
            TermKind::Var(_) => {
                value_term = model.get(value_term)?;
                continue;
            }
            _ => None,
        };
    }
    None
}

/// Small, independent propositional translation and LRAT checking kernel.
///
/// It intentionally does not consume the main SMT encoder's clauses. A bug in
/// that encoder therefore cannot make a raw false-`Unsat` pass this gate. The
/// Boolean structure is explicit and exhaustive below. Any other Boolean term
/// is conservatively abstracted as an independent atom. This is a relaxation:
/// if the abstraction is UNSAT then the original SMT formula is UNSAT too; if
/// theory semantics are needed to derive the contradiction, the abstraction
/// is SAT and the public result fails closed to `Unknown`.
#[cfg(feature = "std")]
struct BooleanLratChecker {
    solver: SatSolver,
    clauses: Vec<Vec<Lit>>,
    encoded: FxHashMap<TermId, Lit>,
}

#[cfg(feature = "std")]
impl BooleanLratChecker {
    fn new() -> Self {
        let config = nixie_sat::SolverConfig {
            enable_inprocessing: false,
            ..nixie_sat::SolverConfig::default()
        };
        let solver = SatSolver::with_config(config);
        Self {
            solver,
            clauses: Vec::new(),
            encoded: FxHashMap::default(),
        }
    }

    fn assert_all(
        &mut self,
        assertions: &[TermId],
        manager: &mut TermManager,
    ) -> Result<(), String> {
        for &assertion in assertions {
            let lit = self.encode(assertion, manager)?;
            self.buffer_clause([lit]);
        }
        Ok(())
    }

    /// Full, polarity-independent Tseitin encoding driven by an explicit heap
    /// stack. Each node is emitted only after all children have their literals.
    fn encode(&mut self, root: TermId, manager: &mut TermManager) -> Result<Lit, String> {
        nixie_core::stack_guard!(Err("stack budget exhausted".to_string()));
        let mut stack = vec![(root, false)];
        while let Some((term_id, combine)) = stack.pop() {
            if self.encoded.contains_key(&term_id) {
                continue;
            }
            let term = manager
                .get(term_id)
                .ok_or_else(|| format!("missing term {term_id:?} in Boolean certificate"))?;
            if term.sort != manager.sorts.bool_sort {
                return Err(format!(
                    "certified Unsat currently supports propositional formulas; {term_id:?} is not Bool"
                ));
            }

            if !combine {
                stack.push((term_id, true));
                match &term.kind {
                    TermKind::Not(arg) => stack.push((*arg, false)),
                    TermKind::And(args) | TermKind::Or(args) => {
                        for &arg in args.iter().rev() {
                            stack.push((arg, false));
                        }
                    }
                    TermKind::Xor(lhs, rhs) | TermKind::Implies(lhs, rhs) => {
                        stack.push((*rhs, false));
                        stack.push((*lhs, false));
                    }
                    TermKind::Eq(lhs, rhs)
                        if self.is_boolean_term(*lhs, manager)
                            && self.is_boolean_term(*rhs, manager) =>
                    {
                        stack.push((*rhs, false));
                        stack.push((*lhs, false));
                    }
                    TermKind::Ite(condition, then_branch, else_branch) => {
                        stack.push((*else_branch, false));
                        stack.push((*then_branch, false));
                        stack.push((*condition, false));
                    }
                    // Variables and every non-connective Boolean term are
                    // independent atoms in the propositional relaxation.
                    TermKind::True | TermKind::False | TermKind::Var(_) | TermKind::Eq(_, _) => {}
                    _ => {}
                }
                continue;
            }

            // `Distinct` is structural, not an opaque atom: the EUF lemmas'
            // `¬Eq` literals need the link `distinct ⇒ pairwise ¬Eq`, and the
            // pair atoms are the hash-consed `Eq` terms the lemma literals
            // use, so both sides unify on one Tseitin variable.  Forward
            // direction only – sound for UNSAT certification, and exactly
            // what a refutation consumes.  Handled before the general
            // combine match because building the pair atoms interns new
            // terms (needs `&mut manager`, incompatible with the `&Term`
            // borrow inside the match).
            if combine && let TermKind::Distinct(distinct_args) = &term.kind {
                let args: Vec<TermId> = distinct_args.iter().copied().collect();
                let result = Lit::pos(self.solver.new_var());
                for i in 0..args.len() {
                    for j in (i + 1)..args.len() {
                        let eq = manager.mk_eq(args[i], args[j]);
                        let eq_lit = self.encode(eq, manager)?;
                        self.buffer_clause([result.negate(), eq_lit.negate()]);
                    }
                }
                self.encoded.insert(term_id, result);
                continue;
            }

            let lit = match &term.kind {
                TermKind::True => {
                    let lit = Lit::pos(self.solver.new_var());
                    self.buffer_clause([lit]);
                    lit
                }
                TermKind::False => {
                    let lit = Lit::pos(self.solver.new_var());
                    self.buffer_clause([lit.negate()]);
                    lit
                }
                TermKind::Var(_) => Lit::pos(self.solver.new_var()),
                TermKind::Not(arg) => self.child(*arg)?.negate(),
                TermKind::And(args) => {
                    let result = Lit::pos(self.solver.new_var());
                    let mut reverse = Vec::with_capacity(args.len() + 1);
                    for &arg in args {
                        let arg = self.child(arg)?;
                        self.buffer_clause([result.negate(), arg]);
                        reverse.push(arg.negate());
                    }
                    reverse.push(result);
                    self.buffer_clause(reverse);
                    result
                }
                TermKind::Or(args) => {
                    let result = Lit::pos(self.solver.new_var());
                    let mut forward = Vec::with_capacity(args.len() + 1);
                    forward.push(result.negate());
                    for &arg in args {
                        let arg = self.child(arg)?;
                        forward.push(arg);
                        self.buffer_clause([arg.negate(), result]);
                    }
                    self.buffer_clause(forward);
                    result
                }
                TermKind::Xor(lhs, rhs) => {
                    let lhs = self.child(*lhs)?;
                    let rhs = self.child(*rhs)?;
                    let result = Lit::pos(self.solver.new_var());
                    self.buffer_clause([result.negate(), lhs, rhs]);
                    self.buffer_clause([result.negate(), lhs.negate(), rhs.negate()]);
                    self.buffer_clause([lhs.negate(), rhs, result]);
                    self.buffer_clause([lhs, rhs.negate(), result]);
                    result
                }
                TermKind::Implies(lhs, rhs) => {
                    let lhs = self.child(*lhs)?;
                    let rhs = self.child(*rhs)?;
                    let result = Lit::pos(self.solver.new_var());
                    self.buffer_clause([result.negate(), lhs.negate(), rhs]);
                    self.buffer_clause([lhs, result]);
                    self.buffer_clause([rhs.negate(), result]);
                    result
                }
                TermKind::Eq(lhs, rhs)
                    if self.is_boolean_term(*lhs, manager)
                        && self.is_boolean_term(*rhs, manager) =>
                {
                    let lhs = self.child(*lhs)?;
                    let rhs = self.child(*rhs)?;
                    let result = Lit::pos(self.solver.new_var());
                    self.buffer_clause([result.negate(), lhs.negate(), rhs]);
                    self.buffer_clause([result.negate(), rhs.negate(), lhs]);
                    self.buffer_clause([lhs, rhs, result]);
                    self.buffer_clause([lhs.negate(), rhs.negate(), result]);
                    result
                }
                TermKind::Ite(condition, then_branch, else_branch) => {
                    let condition = self.child(*condition)?;
                    let then_branch = self.child(*then_branch)?;
                    let else_branch = self.child(*else_branch)?;
                    let result = Lit::pos(self.solver.new_var());
                    self.buffer_clause([condition.negate(), result.negate(), then_branch]);
                    self.buffer_clause([condition.negate(), then_branch.negate(), result]);
                    self.buffer_clause([condition, result.negate(), else_branch]);
                    self.buffer_clause([condition, else_branch.negate(), result]);
                    result
                }
                // An opaque Boolean atom. Assigning it a fresh independent
                // variable removes theory constraints and therefore cannot
                // manufacture an UNSAT result.
                _ => Lit::pos(self.solver.new_var()),
            };
            self.encoded.insert(term_id, lit);
        }
        self.child(root)
    }

    /// Buffer an original clause without letting input-time unit propagation
    /// interleave derived LRAT ids with the original-clause prefix.
    ///
    /// A unit `l` is replaced by `(l or p) and (l or not p)` for a fresh `p`.
    /// The pair is exactly equivalent to `l`, contains no unit clause, and
    /// lets every original be registered before `solve` derives anything.
    fn buffer_clause(&mut self, lits: impl IntoIterator<Item = Lit>) {
        // Dedup literals and drop tautologies, matching what any CNF
        // consumer does: the Tseitin walk emits one entry per *occurrence*,
        // and an `or`/`and` term with a repeated argument term (QG-class
        // inputs have them) otherwise lands duplicate literals in the
        // canonical CNF. A tautology is trivially satisfied – dropping it
        // is sound (it never constrains).
        let mut clause: Vec<Lit> = Vec::new();
        for lit in lits {
            if clause.contains(&lit.negate()) {
                return;
            }
            if !clause.contains(&lit) {
                clause.push(lit);
            }
        }
        if let [lit] = clause.as_slice() {
            let padding = Lit::pos(self.solver.new_var());
            self.clauses.push(vec![*lit, padding]);
            self.clauses.push(vec![*lit, padding.negate()]);
        } else {
            self.clauses.push(clause);
        }
    }

    fn child(&self, term: TermId) -> Result<Lit, String> {
        self.encoded
            .get(&term)
            .copied()
            .ok_or_else(|| format!("Boolean certificate child {term:?} was not encoded"))
    }

    fn is_boolean_term(&self, term: TermId, manager: &TermManager) -> bool {
        manager
            .get(term)
            .is_some_and(|term| term.sort == manager.sorts.bool_sort)
    }

    /// Verify each recorded theory lemma independently (congruence closure
    /// or exact LP, by atom kind) and add the verified ones as clauses
    /// over the lemma atoms' Tseitin literals. Returns the number of
    /// *skipped* lemmas.
    ///
    /// A lemma that fails its verifier is **skipped, not fatal**: the
    /// verified clauses form a subset of the true constraint set, so a
    /// refutation over them is sound regardless – and a refutation the
    /// skipped lemma was needed for simply does not happen (the SAT solve
    /// finds the subset satisfiable and the certification fails closed to
    /// `unknown`). This keeps fragment gaps (disequality literals,
    /// div/mod atoms, mixed lemmas) from rejecting whole certifications
    /// whose other lemmas suffice.
    fn assert_euf_lemmas(
        &mut self,
        lemmas: &[Vec<(TermId, bool)>],
        manager: &mut TermManager,
    ) -> usize {
        let mut skipped = 0usize;
        for lemma in lemmas {
            // Route by atom kind: all-EUF atoms (equalities over
            // non-arith non-Bool operands, Bool-sorted applications) go to
            // the congruence-closure verifier; all-arithmetic atoms
            // (linear (in)equalities over Int/Real) to the Farkas search
            // and its checker (`lia`). Mixed lemmas need interface
            // reasoning (Nelson–Oppen) – declined (fail closed).
            let int_sort = manager.sorts.int_sort;
            let real_sort = manager.sorts.real_sort;
            let mut euf = false;
            let mut arith = false;
            let mut unclassifiable = false;
            for &(atom, _) in lemma {
                match manager.get(atom).map(|t| &t.kind) {
                    Some(TermKind::Lt(_, _))
                    | Some(TermKind::Le(_, _))
                    | Some(TermKind::Gt(_, _))
                    | Some(TermKind::Ge(_, _)) => arith = true,
                    Some(TermKind::Eq(lhs, rhs)) => {
                        let side_arith = |x: &TermId| {
                            manager
                                .get(*x)
                                .is_some_and(|s| s.sort == int_sort || s.sort == real_sort)
                        };
                        if side_arith(lhs) || side_arith(rhs) {
                            arith = true;
                        } else {
                            euf = true;
                        }
                    }
                    Some(TermKind::Apply { .. }) => euf = true,
                    _ => unclassifiable = true,
                }
            }
            let verified = if unclassifiable || (euf && arith) {
                // Mixed lemmas need interface reasoning (Nelson–Oppen) –
                // future work; unclassifiable atoms cannot be decoded –
                // skip either way.
                false
            } else if arith {
                verify_lia_lemma(lemma, manager)
            } else {
                verify_euf_lemma(lemma, manager)
            };
            if !verified {
                skipped += 1;
                if tracing::enabled!(target: "nixie_solver::cert", tracing::Level::DEBUG) {
                    for &(atom, pol) in lemma {
                        let detail = manager
                            .get(atom)
                            .map(|t| format!("{:?}", t.kind))
                            .unwrap_or_else(|| "<missing>".to_string());
                        tracing::debug!(target: "nixie_solver::cert", "[lemma-skip] atom={atom:?} pol={pol} kind={detail}");
                    }
                }
                continue;
            }
            let mut clause: smallvec::SmallVec<[Lit; 8]> =
                smallvec::SmallVec::with_capacity(lemma.len());
            for &(atom, polarity) in lemma {
                let lit = match self.encode(atom, manager) {
                    Ok(lit) => lit,
                    // A lemma atom the encoder rejects (should not happen:
                    // the recorder only accepts Eq/Apply/comparison atoms)
                    // skips the lemma – same fail-closed semantics as a
                    // failed verification.
                    Err(_) => {
                        skipped += 1;
                        clause.clear();
                        break;
                    }
                };
                clause.push(if polarity { lit } else { lit.negate() });
            }
            if !clause.is_empty() {
                self.buffer_clause(clause);
            }
        }
        skipped
    }

    fn verify_unsat(
        mut self,
        assertions: &[TermId],
        manager: &mut TermManager,
    ) -> Result<(), String> {
        // Phase 1 – verified model blocking. Solve the Boolean
        // abstraction; for each candidate model, hand the model's *true*
        // theory atoms to the independent verifiers (congruence closure
        // / exact LP). An infeasible atom conjunction yields a blocking
        // clause that is valid by exactly that verified infeasibility –
        // the gate never adds a clause it has not itself verified. A
        // theory-consistent model (or the iteration cap) fails closed.
        // Recorded lemmas (all independently verified as well) tighten
        // the loop.
        let mut search_solver = nixie_sat::Solver::with_config(nixie_sat::SolverConfig {
            enable_inprocessing: false,
            ..nixie_sat::SolverConfig::default()
        });
        let mut all_clauses: Vec<Vec<Lit>> = Vec::with_capacity(self.clauses.len());
        for clause in core::mem::take(&mut self.clauses) {
            search_solver.add_clause(clause.iter().copied());
            all_clauses.push(clause);
        }
        let mut iterations = 0u32;
        loop {
            match search_solver.solve() {
                SatResult::Unsat => break,
                SatResult::Sat => {
                    let blocked = match self.block_theory_inconsistent_model(
                        &search_solver,
                        assertions,
                        manager,
                    ) {
                        Some(block) => block,
                        None => {
                            return Err(
                                    "independent checker found a theory-consistent model of the asserted formula"
                                        .to_string(),
                                );
                        }
                    };
                    search_solver.backtrack_to_root();
                    search_solver.add_clause(blocked.iter().copied());
                    all_clauses.push(blocked);
                    iterations += 1;
                    if iterations > 10_000 {
                        return Err("model-blocking iteration cap exceeded; refusing to certify"
                            .to_string());
                    }
                }
                SatResult::Unknown => {
                    return Err("independent propositional checker returned Unknown".to_string());
                }
            }
        }

        // Phase 2 – transcript replay. Every clause (skeleton, verified
        // recorded lemmas, verified blocking clauses) enters a fresh
        // solver as an *original* in order – the LRAT original prefix is
        // sequential, which mid-stream additions after derived clauses
        // cannot be – and the refutation is checked as usual.
        let mut proof_solver = nixie_sat::Solver::with_config(nixie_sat::SolverConfig {
            enable_inprocessing: false,
            ..nixie_sat::SolverConfig::default()
        });
        let transcript = proof_solver.enable_lrat_transcript();
        for clause in &all_clauses {
            if !proof_solver.add_clause(clause.iter().copied()) {
                return Err(
                    "canonical CNF became inconsistent while registering original clauses"
                        .to_string(),
                );
            }
        }
        match proof_solver.solve() {
            SatResult::Unsat => {}
            SatResult::Sat => {
                return Err(
                    "transcript replay disagreed with the blocking search (nondeterminism)"
                        .to_string(),
                );
            }
            SatResult::Unknown => {
                return Err("independent propositional checker returned Unknown".to_string());
            }
        }
        proof_solver.flush_proof();
        let transcript = transcript
            .snapshot()
            .map_err(|error| format!("could not read complete LRAT transcript: {error}"))?;
        // Reproduction aid (env-gated): dump the gate's CNF + proof so the
        // standalone checker and the lrat_file tool can replay exactly what
        // the in-process checker saw.
        #[cfg(feature = "std")]
        if let Some(dir) = crate::diagnostics::diag().cert_dump
            && let Err(error) = dump_gate_transcript(dir, &transcript)
        {
            tracing::debug!(target: "nixie_solver::cert", "[cert] transcript dump failed: {error}");
        }
        let report = nixie_proof::lrat_check::check_lrat_proof(
            &transcript.original_clauses,
            &transcript.proof,
        );
        if report.verified {
            Ok(())
        } else {
            Err(format!(
                "LRAT checker rejected the independent refutation: {}",
                report
                    .failure
                    .unwrap_or_else(|| "no rejection reason was provided".to_string())
            ))
        }
    }

    /// Try to refute a candidate model of the Boolean abstraction with
    /// the independent theory verifiers: collect the model's theory atoms
    /// over the assertion DAG in both polarities, hand the EUF atoms to
    /// congruence closure and the arithmetic atoms to the Farkas search
    /// and its checker. An infeasible conjunction yields the blocking clause
    /// (negations of exactly the witnessed atoms – valid by the verified
    /// infeasibility, and it falsifies the model). `None` when neither
    /// verifier refutes the model (fail closed).
    fn block_theory_inconsistent_model(
        &self,
        solver: &nixie_sat::Solver,
        assertions: &[TermId],
        manager: &TermManager,
    ) -> Option<Vec<Lit>> {
        use nixie_core::ast::traversal::get_children;

        let int_sort = manager.sorts.int_sort;
        let real_sort = manager.sorts.real_sort;
        let bool_sort = manager.sorts.bool_sort;

        // Collect the assertion DAG's theory-atom leaves.
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        let mut stack: Vec<TermId> = assertions.to_vec();
        let mut euf_true: Vec<(TermId, bool)> = Vec::new();
        let mut arith_true: Vec<(TermId, bool)> = Vec::new();
        let mut euf_lits: Vec<Lit> = Vec::new();
        let mut arith_lits: Vec<Lit> = Vec::new();
        while let Some(id) = stack.pop() {
            if !visited.insert(id) {
                continue;
            }
            let Some(term) = manager.get(id) else {
                continue;
            };
            let atom_kind = match &term.kind {
                TermKind::Eq(lhs, rhs) => {
                    let l_arith = manager
                        .get(*lhs)
                        .is_some_and(|t| t.sort == int_sort || t.sort == real_sort);
                    let r_arith = manager
                        .get(*rhs)
                        .is_some_and(|t| t.sort == int_sort || t.sort == real_sort);
                    let l_bool = manager.get(*lhs).is_some_and(|t| t.sort == bool_sort);
                    if l_bool {
                        None // Boolean iff: structural, not a theory atom
                    } else if l_arith || r_arith {
                        Some(true) // arithmetic
                    } else {
                        Some(false) // EUF
                    }
                }
                TermKind::Lt(_, _)
                | TermKind::Le(_, _)
                | TermKind::Gt(_, _)
                | TermKind::Ge(_, _) => Some(true),
                TermKind::Apply { .. } if term.sort == bool_sort => Some(false),
                _ => None,
            };
            if let Some(is_arith) = atom_kind
                && let Some(&lit) = self.encoded.get(&id)
            {
                // The model IS the full atom assignment – both polarities
                // join the check. A TRUE atom is asserted in the
                // conjunction (clause-literal polarity `false` = negative
                // literal, and the blocking clause negates it); a FALSE
                // atom contributes its negation (clause-literal polarity
                // `true` = positive literal, and the blocking clause
                // asserts it). Validity of the blocking clause is exactly
                // the verified infeasibility of this full assignment –
                // including the case where congruence derives an equality
                // the model denies.
                match solver.model_value(lit.var()) {
                    value if value.is_true() => {
                        if is_arith {
                            arith_true.push((id, false));
                            arith_lits.push(lit.negate());
                        } else {
                            euf_true.push((id, false));
                            euf_lits.push(lit.negate());
                        }
                    }
                    value if value.is_false() => {
                        if is_arith {
                            arith_true.push((id, true));
                            arith_lits.push(lit);
                        } else {
                            euf_true.push((id, true));
                            euf_lits.push(lit);
                        }
                    }
                    _ => {}
                }
            }
            for child in get_children(&term.kind) {
                stack.push(child);
            }
        }

        if tracing::enabled!(target: "nixie_solver::cert", tracing::Level::DEBUG) {
            tracing::debug!(target: "nixie_solver::cert",
                "[block] euf atoms: {} (cc: {}), arith atoms: {} (lp: {})",
                euf_true.len(),
                if euf_true.is_empty() {
                    false
                } else {
                    verify_euf_lemma(&euf_true, manager)
                },
                arith_true.len(),
                if arith_true.is_empty() {
                    false
                } else {
                    verify_lia_lemma(&arith_true, manager)
                },
            );
        }
        if !euf_true.is_empty() && verify_euf_lemma(&euf_true, manager) {
            return Some(minimize_verified_block(
                euf_true,
                euf_lits,
                manager,
                verify_euf_lemma,
            ));
        }
        if !arith_true.is_empty() && verify_lia_lemma(&arith_true, manager) {
            return Some(minimize_verified_block(
                arith_true,
                arith_lits,
                manager,
                verify_lia_lemma,
            ));
        }
        None
    }
}

#[cfg(test)]
mod tests;

// ======== Independent congruence-closure verification of EUF lemmas ========

/// Check that a recorded lemma – a clause whose literals are `(Eq atom,
/// literal polarity)` pairs – is a **valid** EUF consequence, by a fresh,
/// self-contained congruence closure over the lemma's ground subterm
/// closure. The clause is valid iff its negation (the conjunction of the
/// negated literals: a positive clause literal `Eq` becomes a *disequality*,
/// a negative one an *equality*) is EUF-unsatisfiable:
///
/// * equality literals (negated negative clause literals) merge their
///   operands,
/// * disequality literals (negated positive clause literals) become
///   pending,
/// * the closure runs to fixpoint (applications of one function whose
///   arguments are class-equal merge – the congruence axiom schema),
/// * the lemma verifies iff some pending pair ended up merged.
///
/// Congruence closure is complete for ground EUF, so `false` is exactly
/// "this clause is NOT a valid EUF lemma". The verifier shares no state
/// with the solver's own EUF: a bug there can only make a lemma fail
/// here, never pass.
fn verify_euf_lemma(lemma: &[(TermId, bool)], manager: &TermManager) -> bool {
    use nixie_core::ast::traversal::get_children;

    if lemma.is_empty() {
        return false;
    }

    // Ground subterm closure of every atom's operands. `ite`-over-uninterpreted
    // operands and nested applications are walked generically – no
    // assumption that the E-graph ever interned them (the addendum-7
    // candidate-bug class). Bool-sorted `Apply` atoms seed themselves (a
    // `f(x…)` atom is the equality `f(x…) = true/false`).
    let mut terms: Vec<TermId> = Vec::new();
    let mut visited: FxHashSet<TermId> = FxHashSet::default();
    let mut stack: Vec<TermId> = Vec::new();
    let true_term = manager.mk_true();
    let false_term = manager.mk_false();
    for &(atom, _polarity) in lemma {
        match manager.get(atom).map(|t| &t.kind) {
            Some(TermKind::Eq(lhs, rhs)) => {
                stack.push(*lhs);
                stack.push(*rhs);
            }
            Some(TermKind::Apply { .. }) => stack.push(atom),
            _ => return false,
        }
    }
    while let Some(id) = stack.pop() {
        if !visited.insert(id) {
            continue;
        }
        let Some(term) = manager.get(id) else {
            return false;
        };
        terms.push(id);
        for child in get_children(&term.kind) {
            stack.push(child);
        }
    }

    // Union-find over the closure (a term absent from the map is its own
    // root).
    let mut parent: FxHashMap<TermId, TermId> = FxHashMap::default();
    fn find(parent: &mut FxHashMap<TermId, TermId>, x: TermId) -> TermId {
        let mut root = x;
        while let Some(&p) = parent.get(&root)
            && p != root
        {
            root = p;
        }
        let mut cur = x;
        while let Some(&p) = parent.get(&cur)
            && p != root
        {
            parent.insert(cur, root);
            cur = p;
        }
        root
    }
    fn union(parent: &mut FxHashMap<TermId, TermId>, a: TermId, b: TermId) {
        let (ra, rb) = (find(parent, a), find(parent, b));
        if ra != rb {
            let (keep, redirect) = if ra > rb { (ra, rb) } else { (rb, ra) };
            parent.insert(redirect, keep);
            parent.entry(keep).or_insert(keep);
        }
    }

    let mut pending: Vec<(TermId, TermId)> = Vec::new();
    for &(atom, polarity) in lemma {
        match manager.get(atom).map(|t| &t.kind) {
            // An `Eq` atom: positive clause literal → the negated
            // conjunction asserts the *disequality*; negative → the
            // *equality*.
            Some(TermKind::Eq(lhs, rhs)) => {
                parent.entry(*lhs).or_insert(*lhs);
                parent.entry(*rhs).or_insert(*rhs);
                if polarity {
                    pending.push((*lhs, *rhs));
                } else {
                    union(&mut parent, *lhs, *rhs);
                }
            }
            // A Bool-sorted application: `A` is the equality `A = true`,
            // so a positive clause literal negates to `A = false` (merge
            // with the false constant) and a negative to `A = true`.
            Some(TermKind::Apply { .. }) => {
                parent.entry(atom).or_insert(atom);
                if polarity {
                    union(&mut parent, atom, false_term);
                } else {
                    union(&mut parent, atom, true_term);
                }
            }
            _ => return false,
        }
    }

    // Congruence to fixpoint over the closure's applications.
    let applications: Vec<TermId> = terms
        .iter()
        .copied()
        .filter(|&id| {
            manager
                .get(id)
                .is_some_and(|t| matches!(t.kind, TermKind::Apply { .. }))
        })
        .collect();
    loop {
        let mut changed = false;
        let mut sigs: FxHashMap<
            (nixie_core::interner::Spur, smallvec::SmallVec<[TermId; 4]>),
            TermId,
        > = FxHashMap::default();
        for &app in &applications {
            let Some(TermKind::Apply { func, args }) = manager.get(app).map(|t| &t.kind) else {
                continue;
            };
            let mut key: smallvec::SmallVec<[TermId; 4]> = smallvec::SmallVec::new();
            for &arg in args.iter() {
                key.push(find(&mut parent, arg));
            }
            match sigs.entry((*func, key)) {
                hash_map::Entry::Occupied(first) => {
                    let first = *first.get();
                    if find(&mut parent, app) != find(&mut parent, first) {
                        union(&mut parent, app, first);
                        changed = true;
                    }
                }
                hash_map::Entry::Vacant(slot) => {
                    slot.insert(app);
                }
            }
        }
        if !changed {
            break;
        }
    }

    // Contradiction = a pending disequality whose sides merged, OR the
    // Boolean constants merged (a Bool-sorted application forced both true
    // and false – the eq_diamond reasoning shape).
    find(&mut parent, true_term) == find(&mut parent, false_term)
        || pending
            .iter()
            .any(|&(a, b)| find(&mut parent, a) == find(&mut parent, b))
}

/// Write the gate's CNF (original clauses, id order) and text LRAT proof
/// under `dir` for offline reproduction (see `NIXIE_CERT_DUMP`).
#[cfg(feature = "std")]
fn dump_gate_transcript(dir: &str, transcript: &nixie_sat::LratTranscript) -> std::io::Result<()> {
    use std::io::Write;
    let _ = std::fs::create_dir_all(dir);
    let max_var = transcript
        .original_clauses
        .iter()
        .flat_map(|c| c.iter().map(|l| l.unsigned_abs()))
        .max()
        .unwrap_or(0);
    let cnf = std::fs::File::create(std::path::Path::new(dir).join("gate.cnf"))?;
    let mut w = std::io::BufWriter::new(cnf);
    writeln!(w, "p cnf {max_var} {}", transcript.original_clauses.len())?;
    for clause in &transcript.original_clauses {
        for lit in clause {
            write!(w, "{lit} ")?;
        }
        writeln!(w, "0")?;
    }
    w.flush()?;
    let lrat = std::fs::File::create(std::path::Path::new(dir).join("gate.lrat"))?;
    let mut w = std::io::BufWriter::new(lrat);
    write!(w, "{}", transcript.proof)?;
    w.flush()?;
    Ok(())
}

/// Arithmetic lemmas at the gate: a search for the multipliers of a Farkas
/// certificate, and the checker that decides (`nixie-proof`, which the `std`
/// feature alone links, as it alone runs the certified `unsat`).
#[cfg(feature = "std")]
mod lia;
#[cfg(feature = "std")]
use lia::verify_lia_lemma;

/// Greedy deletion minimization of a verified blocking clause: drop each
/// atom in turn, keeping the drop when the remaining conjunction is still
/// verifier-infeasible. Every intermediate is re-verified, so the final
/// clause is valid by the same evidence; a small core (the transitivity
/// chain, the bound collision) blocks the whole class of models sharing
/// it instead of exactly one assignment. Probe-capped so a pathological
/// model cannot dominate.
fn minimize_verified_block(
    mut atoms: Vec<(TermId, bool)>,
    mut lits: Vec<Lit>,
    manager: &TermManager,
    verify: fn(&[(TermId, bool)], &TermManager) -> bool,
) -> Vec<Lit> {
    const PROBE_CAP: usize = 256;
    let mut probes = 0usize;
    if atoms.len() <= 4 {
        return lits;
    }
    let mut i = 0;
    while i < atoms.len() && probes < PROBE_CAP {
        let removed_atom = atoms.remove(i);
        let removed_lit = lits.remove(i);
        probes += 1;
        if !verify(&atoms, manager) {
            // The atom is load-bearing: restore it.
            atoms.insert(i, removed_atom);
            lits.insert(i, removed_lit);
            i += 1;
        }
        // Dropped: stay at index i (the next candidate shifted in).
    }
    lits
}

#[cfg(test)]
mod euf_lemma_tests;
