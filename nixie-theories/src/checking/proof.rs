//! Proof Checker
//!
//! Validates proof steps and integrates with DRAT/Alethe proof generation.

#[cfg(test)]
use super::CheckResult;
use super::{CheckerStats, Literal};
#[cfg(test)]
use crate::prelude::FxHashMap;
use crate::prelude::*;
use nixie_core::ast::TermId;
#[cfg(test)]
use nixie_core::ast::{TermKind, TermManager};
#[cfg(test)]
use nixie_time::Instant;
use std::collections::{HashMap, HashSet};

/// Kind of proof step
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofStepKind {
    /// Axiom (input assertion)
    Axiom,
    /// Resolution between two clauses
    Resolution {
        /// The pivot literal
        pivot: TermId,
        /// First clause ID
        clause1: usize,
        /// Second clause ID
        clause2: usize,
    },
    /// Theory lemma
    TheoryLemma(String),
    /// Unit propagation
    UnitPropagation {
        /// The unit literal
        unit: Literal,
        /// Antecedent clause ID
        antecedent: usize,
    },
    /// Assumption (for proof by contradiction)
    Assumption,
    /// Contradiction (empty clause derivation)
    Contradiction,
    /// Symmetry: a = b => b = a
    Symmetry(TermId, TermId),
    /// Transitivity: a = b, b = c => a = c
    Transitivity(TermId, TermId, TermId),
    /// Congruence: f(a) = f(b) from a = b
    Congruence {
        /// The function being applied
        function: TermId,
        /// Arguments for first application
        args1: Vec<TermId>,
        /// Arguments for second application
        args2: Vec<TermId>,
    },
    /// Instantiation of quantifier
    Instantiation {
        /// The quantifier being instantiated
        quantifier: TermId,
        /// Variable substitutions
        substitution: Vec<(TermId, TermId)>,
    },
    /// Skolemization
    Skolemization {
        /// Original quantified formula
        original: TermId,
        /// Skolemized result
        skolemized: TermId,
    },
}

/// A proof step
#[derive(Debug, Clone)]
pub struct ProofStep {
    /// Step ID
    pub id: usize,
    /// Kind of step
    pub kind: ProofStepKind,
    /// Result clause
    pub clause: Vec<Literal>,
    /// Antecedent step IDs
    pub antecedents: Vec<usize>,
}

impl ProofStep {
    /// Create a new proof step
    pub fn new(id: usize, kind: ProofStepKind, clause: Vec<Literal>) -> Self {
        Self {
            id,
            kind,
            clause,
            antecedents: Vec::new(),
        }
    }

    /// Create with antecedents
    #[cfg(test)]
    pub(crate) fn with_antecedents(
        id: usize,
        kind: ProofStepKind,
        clause: Vec<Literal>,
        antecedents: Vec<usize>,
    ) -> Self {
        Self {
            id,
            kind,
            clause,
            antecedents,
        }
    }
}

/// Outcome of beginning exploration of a step in [`ProofChecker::validate_step`].
#[cfg(test)]
enum StepEntry {
    /// The step's verdict is already known without exploring its
    /// antecedents (already validated, unknown, or a cyclic back-edge).
    Immediate(CheckResult),
    /// The step needs its antecedents checked; the caller should push this
    /// frame and resume the exploration loop.
    Explore(StepFrame),
}

/// One level of [`ProofChecker::validate_step`]'s explicit exploration
/// stack, equivalent to one still-open recursive call.
#[cfg(test)]
struct StepFrame {
    /// The step this frame is validating.
    step_id: usize,
    /// A clone of the step's data (owned so it can be read while `self` is
    /// mutably borrowed for `check_step`/stats bookkeeping elsewhere).
    step: ProofStep,
    /// Index of the next antecedent to resolve.
    next_antecedent: usize,
    /// When this frame started, for the `check_time_us` stat.
    start: Instant,
}

/// Proof checker that validates proof steps
#[derive(Debug)]
pub struct ProofChecker {
    /// Steps in the proof
    steps: HashMap<usize, ProofStep>,
    /// Validated steps
    validated: HashSet<usize>,
    /// Statistics
    stats: CheckerStats,
    /// Whether to check thoroughly
    #[cfg(test)]
    thorough: bool,
}

impl ProofChecker {
    /// Create a new proof checker
    pub fn new() -> Self {
        Self {
            steps: HashMap::new(),
            validated: HashSet::new(),
            stats: CheckerStats::default(),
            #[cfg(test)]
            thorough: true,
        }
    }

    /// Create with thorough checking disabled
    pub fn quick() -> Self {
        Self {
            steps: HashMap::new(),
            validated: HashSet::new(),
            stats: CheckerStats::default(),
            #[cfg(test)]
            thorough: false,
        }
    }

    /// Add a proof step
    pub fn add_step(&mut self, step: ProofStep) {
        self.steps.insert(step.id, step);
    }

    /// Validate a proof step against the term manager that owns its terms.
    ///
    /// The manager is required to decode the structure of the terms referenced
    /// by equality/quantifier rules; without it those rules could only be
    /// rubber-stamped. Antecedent steps are validated first (iteratively; see
    /// below), and any step's verdict is exactly what a direct recursive
    /// implementation would have produced: propagate an antecedent's
    /// non-valid result upward as-is (skipping this step's own check and
    /// stats update, matching the antecedent-cascade behaviour), and only
    /// mark a step validated once its own `check_step` succeeds.
    ///
    /// # Why iterative
    ///
    /// A direct recursive implementation ("first validate antecedents, then
    /// check this step") both overflows the native stack on a deep proof and
    /// hangs forever on a cyclic antecedent graph (a step that transitively
    /// depends on itself), since nothing marks a step "in progress" before
    /// recursing into it. This walks the antecedent graph with an explicit
    /// stack instead, and `enter_step` marks each step's exploration
    /// with `in_progress`: revisiting one is a back-edge, reported as a
    /// malformed proof (`CheckResult::Invalid`) rather than looped on
    /// forever. A cyclic proof is unsound by construction (its "premises"
    /// include its own conclusion), so rejecting it is the correct verdict,
    /// not merely a safe one.
    #[cfg(test)]
    pub(crate) fn validate_step(
        &mut self,
        step_id: usize,
        manager: &mut TermManager,
    ) -> CheckResult {
        // Steps currently being explored on the current path (as opposed to
        // already validated or not yet visited). Revisiting one of these
        // means the antecedent graph has a cycle back to an ancestor.
        let mut in_progress: HashSet<usize> = HashSet::new();

        // `top` is the frame currently being resolved, owned directly rather
        // than peeked from `stack` -- `stack` holds only the *suspended*
        // ancestors waiting for `top` (or one of its descendants) to finish,
        // one entry per still-open recursive call.
        let mut top = match self.enter_step(step_id, &mut in_progress) {
            StepEntry::Immediate(result) => return result,
            StepEntry::Explore(frame) => frame,
        };
        let mut stack: Vec<StepFrame> = Vec::new();

        loop {
            let next_antecedent = top.step.antecedents.get(top.next_antecedent).copied();
            top.next_antecedent += 1;

            match next_antecedent {
                Some(ant_id) => match self.enter_step(ant_id, &mut in_progress) {
                    StepEntry::Immediate(result) if !result.is_valid() => {
                        // Propagate the antecedent's non-valid verdict as
                        // this step's own verdict, exactly like a
                        // direct-recursion early `return result`: no
                        // check_step call and no stats update for the step
                        // being unwound here -- and every still-open
                        // ancestor below it made that identical recursive
                        // call and so unwinds the same way in turn.
                        in_progress.remove(&top.step_id);
                        return Self::unwind_invalid(&mut stack, &mut in_progress, result);
                    }
                    StepEntry::Immediate(_valid) => {
                        // The antecedent resolved to Valid; keep resuming
                        // `top` at its next antecedent (index already
                        // advanced above).
                    }
                    StepEntry::Explore(frame) => {
                        stack.push(top);
                        top = frame;
                    }
                },
                None => {
                    // Every antecedent validated; check this step itself.
                    let result = self.check_step(&top.step, manager);
                    if result.is_valid() {
                        self.validated.insert(top.step_id);
                    }
                    let elapsed = top.start.elapsed();
                    self.stats.check_time_us += elapsed.as_micros() as u64;
                    in_progress.remove(&top.step_id);

                    if !result.is_valid() {
                        return Self::unwind_invalid(&mut stack, &mut in_progress, result);
                    }
                    top = match stack.pop() {
                        Some(parent) => parent,
                        None => return result,
                    };
                }
            }
        }
    }

    /// Drain every still-suspended ancestor frame in `stack`, removing each
    /// from `in_progress` without ever running its `check_step` (mirroring a
    /// chain of direct-recursion early `return result` calls unwinding
    /// through each waiting caller in turn), then hand back `result` once
    /// none are left -- the empty case is not a failure, it is the answer
    /// for the original `validate_step` call.
    #[cfg(test)]
    fn unwind_invalid(
        stack: &mut Vec<StepFrame>,
        in_progress: &mut HashSet<usize>,
        result: CheckResult,
    ) -> CheckResult {
        while let Some(frame) = stack.pop() {
            in_progress.remove(&frame.step_id);
        }
        result
    }

    /// Begin exploring `id` during [`Self::validate_step`]: resolve it
    /// immediately if possible (already validated, unknown, or a cyclic
    /// back-edge), otherwise stake out `in_progress` and hand back a frame
    /// for the caller to push.
    #[cfg(test)]
    fn enter_step(&self, id: usize, in_progress: &mut HashSet<usize>) -> StepEntry {
        if self.validated.contains(&id) {
            return StepEntry::Immediate(CheckResult::Valid);
        }
        let step = match self.steps.get(&id) {
            Some(s) => s.clone(),
            None => {
                return StepEntry::Immediate(CheckResult::Invalid(format!("Unknown step: {}", id)));
            }
        };
        if !in_progress.insert(id) {
            // `id` is already on the exploration path: some antecedent of
            // `id`, transitively, names `id` itself. A proof that requires
            // its own conclusion as a premise is malformed, not merely
            // unverifiable -- report it as such instead of recursing
            // forever.
            return StepEntry::Immediate(CheckResult::Invalid(format!(
                "Cyclic proof: step {} depends on itself through its antecedents",
                id
            )));
        }
        StepEntry::Explore(StepFrame {
            step_id: id,
            step,
            next_antecedent: 0,
            start: Instant::now(),
        })
    }

    /// Check a single proof step
    #[cfg(test)]
    fn check_step(&self, step: &ProofStep, manager: &mut TermManager) -> CheckResult {
        match &step.kind {
            ProofStepKind::Axiom => {
                // Axioms are always valid (they're input)
                CheckResult::Valid
            }

            ProofStepKind::Assumption => {
                // Assumptions are valid (for proof by contradiction)
                CheckResult::Valid
            }

            ProofStepKind::Resolution {
                pivot,
                clause1,
                clause2,
            } => self.check_resolution(*pivot, *clause1, *clause2, &step.clause),

            ProofStepKind::UnitPropagation { unit, antecedent } => {
                self.check_unit_propagation(*unit, *antecedent, &step.clause)
            }

            ProofStepKind::TheoryLemma(theory) => {
                // Theory lemmas are trusted (checked by theory-specific checker)
                if self.thorough {
                    CheckResult::Unknown(format!("Theory lemma from {}", theory))
                } else {
                    CheckResult::Valid
                }
            }

            ProofStepKind::Contradiction => {
                // Contradiction step should have empty clause
                if step.clause.is_empty() {
                    CheckResult::Valid
                } else {
                    CheckResult::Invalid("Contradiction with non-empty clause".to_string())
                }
            }

            ProofStepKind::Symmetry(a, b) => self.check_symmetry(*a, *b, step, manager),

            ProofStepKind::Transitivity(a, b, c) => {
                self.check_transitivity(*a, *b, *c, step, manager)
            }

            ProofStepKind::Congruence {
                function,
                args1,
                args2,
            } => self.check_congruence(*function, args1, args2, step, manager),

            ProofStepKind::Instantiation {
                quantifier,
                substitution,
            } => self.check_instantiation(*quantifier, substitution, step, manager),

            ProofStepKind::Skolemization {
                original,
                skolemized,
            } => self.check_skolemization(*original, *skolemized, manager),
        }
    }

    /// Decode a positive equality literal into its two sides, if it is one.
    #[cfg(test)]
    fn as_equality(manager: &TermManager, lit: &Literal) -> Option<(TermId, TermId)> {
        if !lit.positive {
            return None;
        }
        match manager.get(lit.term).map(|t| t.kind.clone()) {
            Some(TermKind::Eq(l, r)) => Some((l, r)),
            _ => None,
        }
    }

    /// Decode a clause that is a single positive equality literal.
    #[cfg(test)]
    fn single_equality(manager: &TermManager, clause: &[Literal]) -> Option<(TermId, TermId)> {
        if clause.len() != 1 {
            return None;
        }
        Self::as_equality(manager, &clause[0])
    }

    /// Test whether an equality `(x, y)` equates the unordered pair `{a, b}`.
    #[cfg(test)]
    fn equates(pair: (TermId, TermId), a: TermId, b: TermId) -> bool {
        (pair.0 == a && pair.1 == b) || (pair.0 == b && pair.1 == a)
    }

    /// Collect the equalities established by a step's antecedent clauses.
    #[cfg(test)]
    fn antecedent_equalities(
        &self,
        manager: &TermManager,
        step: &ProofStep,
    ) -> Vec<(TermId, TermId)> {
        step.antecedents
            .iter()
            .filter_map(|id| self.steps.get(id))
            .filter_map(|s| Self::single_equality(manager, &s.clause))
            .collect()
    }

    /// Check resolution step
    #[cfg(test)]
    fn check_resolution(
        &self,
        pivot: TermId,
        clause1_id: usize,
        clause2_id: usize,
        result: &[Literal],
    ) -> CheckResult {
        let clause1 = match self.steps.get(&clause1_id) {
            Some(s) => &s.clause,
            None => return CheckResult::Invalid(format!("Missing clause {}", clause1_id)),
        };

        let clause2 = match self.steps.get(&clause2_id) {
            Some(s) => &s.clause,
            None => return CheckResult::Invalid(format!("Missing clause {}", clause2_id)),
        };

        // Check that pivot appears positive in one and negative in other
        let has_pos1 = clause1.iter().any(|l| l.term == pivot && l.positive);
        let has_neg1 = clause1.iter().any(|l| l.term == pivot && !l.positive);
        let has_pos2 = clause2.iter().any(|l| l.term == pivot && l.positive);
        let has_neg2 = clause2.iter().any(|l| l.term == pivot && !l.positive);

        if !((has_pos1 && has_neg2) || (has_neg1 && has_pos2)) {
            return CheckResult::Invalid("Pivot not complementary in clauses".to_string());
        }

        // Check that result is union minus pivot literals
        let expected: HashSet<_> = clause1
            .iter()
            .chain(clause2.iter())
            .filter(|l| l.term != pivot)
            .collect();

        let actual: HashSet<_> = result.iter().collect();

        if expected != actual {
            return CheckResult::Invalid("Resolution result incorrect".to_string());
        }

        CheckResult::Valid
    }

    /// Check unit propagation.
    ///
    /// Structurally verifies that the derived clause is exactly the propagated
    /// unit and that the unit occurs in the antecedent clause. The semantic
    /// side-condition (every other antecedent literal is falsified by the
    /// current trail) cannot be certified without a trail model, so a
    /// well-formed step is reported as `Unknown` rather than silently accepted.
    #[cfg(test)]
    fn check_unit_propagation(
        &self,
        unit: Literal,
        antecedent: usize,
        result: &[Literal],
    ) -> CheckResult {
        let ante = match self.steps.get(&antecedent) {
            Some(s) => s,
            None => {
                return CheckResult::Invalid(format!(
                    "Unit propagation references missing antecedent {}",
                    antecedent
                ));
            }
        };
        if !ante.clause.contains(&unit) {
            return CheckResult::Invalid(
                "Propagated unit does not occur in the antecedent clause".to_string(),
            );
        }
        if result.len() != 1 || result[0] != unit {
            return CheckResult::Invalid(
                "Unit propagation result clause is not the propagated unit".to_string(),
            );
        }
        CheckResult::Unknown(
            "Unit propagation is well-formed but the trail condition is unchecked".to_string(),
        )
    }

    /// Check symmetry: from `a = b` conclude the equality of `a` and `b`.
    ///
    /// Because `mk_eq` canonicalizes operand order, `a = b` and `b = a` intern
    /// to the same term, so the verifiable content is that the conclusion is an
    /// equality over exactly the pair `{a, b}` (and, when the premise is
    /// supplied as an antecedent, that it too equates `{a, b}`).
    #[cfg(test)]
    fn check_symmetry(
        &self,
        a: TermId,
        b: TermId,
        step: &ProofStep,
        manager: &TermManager,
    ) -> CheckResult {
        let concl = match Self::single_equality(manager, &step.clause) {
            Some(eq) => eq,
            None => {
                return CheckResult::Invalid(
                    "Symmetry conclusion is not a single equality literal".to_string(),
                );
            }
        };
        if !Self::equates(concl, a, b) {
            return CheckResult::Invalid(
                "Symmetry conclusion does not equate the stated operands".to_string(),
            );
        }
        let premises = self.antecedent_equalities(manager, step);
        if premises.is_empty() {
            // Sound inference shape, but the premise a=b was not attached.
            return CheckResult::Unknown(
                "Symmetry conclusion well-formed but premise a=b not supplied".to_string(),
            );
        }
        if premises.iter().any(|p| Self::equates(*p, a, b)) {
            CheckResult::Valid
        } else {
            CheckResult::Invalid("Symmetry premise does not establish a=b".to_string())
        }
    }

    /// Check transitivity: from `a = b` and `b = c` conclude `a = c`.
    #[cfg(test)]
    fn check_transitivity(
        &self,
        a: TermId,
        b: TermId,
        c: TermId,
        step: &ProofStep,
        manager: &TermManager,
    ) -> CheckResult {
        let concl = match Self::single_equality(manager, &step.clause) {
            Some(eq) => eq,
            None => {
                return CheckResult::Invalid(
                    "Transitivity conclusion is not a single equality literal".to_string(),
                );
            }
        };
        if !Self::equates(concl, a, c) {
            return CheckResult::Invalid(
                "Transitivity conclusion does not equate the chain endpoints a and c".to_string(),
            );
        }
        let premises = self.antecedent_equalities(manager, step);
        if premises.is_empty() {
            return CheckResult::Unknown(
                "Transitivity endpoints well-formed but premises a=b, b=c not supplied".to_string(),
            );
        }
        let has_ab = premises.iter().any(|p| Self::equates(*p, a, b));
        let has_bc = premises.iter().any(|p| Self::equates(*p, b, c));
        if has_ab && has_bc {
            CheckResult::Valid
        } else {
            CheckResult::Invalid(
                "Transitivity premises do not chain a=b and b=c through the middle term"
                    .to_string(),
            )
        }
    }

    /// Check congruence: from `args1[i] = args2[i]` conclude
    /// `f(args1) = f(args2)`.
    #[cfg(test)]
    fn check_congruence(
        &self,
        _function: TermId,
        args1: &[TermId],
        args2: &[TermId],
        step: &ProofStep,
        manager: &TermManager,
    ) -> CheckResult {
        if args1.len() != args2.len() {
            return CheckResult::Invalid("Congruence argument lists differ in length".to_string());
        }
        let concl = match Self::single_equality(manager, &step.clause) {
            Some(eq) => eq,
            None => {
                return CheckResult::Invalid(
                    "Congruence conclusion is not a single equality literal".to_string(),
                );
            }
        };
        // Both sides must be applications of the same function symbol, one over
        // args1 and the other over args2 (either operand order, since equality
        // is canonicalized).
        if !(Self::is_application_of(manager, concl.0, args1, concl.1, args2)
            || Self::is_application_of(manager, concl.1, args1, concl.0, args2))
        {
            return CheckResult::Invalid(
                "Congruence conclusion is not f(args1) = f(args2)".to_string(),
            );
        }
        // Every argument position that actually differs must be justified by a
        // premise equality; positions that are syntactically identical need no
        // premise.
        let premises = self.antecedent_equalities(manager, step);
        for (l, r) in args1.iter().zip(args2.iter()) {
            if l == r {
                continue;
            }
            if !premises.iter().any(|p| Self::equates(*p, *l, *r)) {
                return CheckResult::Unknown(format!(
                    "Congruence lacks a premise for differing argument {:?} = {:?}",
                    l, r
                ));
            }
        }
        CheckResult::Valid
    }

    /// Check that `side_x` is `f(exp_x)` and `side_y` is `f(exp_y)` for a
    /// common function symbol `f`.
    #[cfg(test)]
    fn is_application_of(
        manager: &TermManager,
        side_x: TermId,
        exp_x: &[TermId],
        side_y: TermId,
        exp_y: &[TermId],
    ) -> bool {
        let kx = manager.get(side_x).map(|t| t.kind.clone());
        let ky = manager.get(side_y).map(|t| t.kind.clone());
        match (kx, ky) {
            (
                Some(TermKind::Apply { func: fx, args: ax }),
                Some(TermKind::Apply { func: fy, args: ay }),
            ) => fx == fy && ax.as_slice() == exp_x && ay.as_slice() == exp_y,
            _ => false,
        }
    }

    /// Check quantifier instantiation: `result` should contain `body[subst]`.
    #[cfg(test)]
    fn check_instantiation(
        &self,
        quantifier: TermId,
        substitution: &[(TermId, TermId)],
        step: &ProofStep,
        manager: &mut TermManager,
    ) -> CheckResult {
        let body = match manager.get(quantifier).map(|t| t.kind.clone()) {
            Some(TermKind::Forall { body, .. }) | Some(TermKind::Exists { body, .. }) => body,
            _ => {
                return CheckResult::Invalid(
                    "Instantiation target is not a quantified formula".to_string(),
                );
            }
        };
        let mut map: FxHashMap<TermId, TermId> = FxHashMap::default();
        for (var, replacement) in substitution {
            map.insert(*var, *replacement);
        }
        let instance = manager.substitute(body, &map);
        if step.clause.iter().any(|l| l.term == instance) {
            CheckResult::Valid
        } else {
            CheckResult::Unknown(
                "Instantiation instance not found verbatim in the result clause".to_string(),
            )
        }
    }

    /// Check Skolemization.
    ///
    /// Confirms the original is a quantified formula; verifying that the
    /// Skolemized form introduces genuinely fresh Skolem symbols requires
    /// context this checker does not track, so a well-formed step stays
    /// `Unknown` rather than being accepted.
    #[cfg(test)]
    fn check_skolemization(
        &self,
        original: TermId,
        _skolemized: TermId,
        manager: &TermManager,
    ) -> CheckResult {
        match manager.get(original).map(|t| t.kind.clone()) {
            Some(TermKind::Exists { .. }) | Some(TermKind::Forall { .. }) => CheckResult::Unknown(
                "Skolemization target is a quantifier but freshness is unchecked".to_string(),
            ),
            _ => {
                CheckResult::Invalid("Skolemization target is not a quantified formula".to_string())
            }
        }
    }

    /// Check if proof derives empty clause
    #[cfg(test)]
    pub(crate) fn check_proof(&mut self, manager: &mut TermManager) -> CheckResult {
        // Find contradiction step
        for (&id, step) in &self.steps.clone() {
            if matches!(step.kind, ProofStepKind::Contradiction) {
                return self.validate_step(id, manager);
            }
        }

        CheckResult::Unknown("No contradiction found".to_string())
    }

    /// Get number of steps
    pub fn num_steps(&self) -> usize {
        self.steps.len()
    }

    /// Get number of validated steps
    #[cfg(test)]
    pub(crate) fn num_validated(&self) -> usize {
        self.validated.len()
    }

    /// Get statistics
    pub fn stats(&self) -> &CheckerStats {
        &self.stats
    }

    /// Reset the checker
    pub fn reset(&mut self) {
        self.steps.clear();
        self.validated.clear();
        self.stats = CheckerStats::default();
    }
}

impl Default for ProofChecker {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
