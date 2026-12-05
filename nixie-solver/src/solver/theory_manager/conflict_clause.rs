//! Turning a theory solver's reason terms into a CDCL(T) conflict clause.
//!
//! Split out of the parent module so `theory_manager.rs` stays under the
//! workspace 2000-line limit.  This is the whole of the translation from
//! "which facts did the theory blame" to "which literals make up the lemma",
//! including the honesty net that refuses to emit a clause whose justification
//! it cannot fully account for.

use super::TheoryManager;
use crate::prelude::*;
use nixie_core::ast::TermId;
use nixie_sat::{Lit, Var};
use smallvec::SmallVec;

impl TheoryManager<'_> {
    /// Convert a list of reason term IDs into a theory conflict clause.
    ///
    /// `analyze_theory_conflict` (in `nixie-sat`) requires every literal of the
    /// conflict clause to be **false** under the current assignment.  A reason
    /// atom may have been assigned either polarity: a disequality (`Eq` assigned
    /// false), a `~(a != b)`, or a Bool application assigned false all store
    /// their term as a theory reason.  We therefore emit, for each reason atom,
    /// the literal opposite to its recorded assignment – `¬var` when the atom is
    /// currently true, `var` when it is currently false – so the literal is
    /// false as required.  Emitting `¬var` unconditionally (the previous
    /// behaviour) produced a *true* literal for negatively-assigned atoms,
    /// yielding an unsound lemma.
    ///
    /// A reason term that names no SAT variable must be *accounted for*, never
    /// dropped.  Omitting one does not weaken the clause, it falsifies it: the
    /// clause then asserts that the surviving literals alone are contradictory.
    /// That is how `(> (f a) (f b)) ∧ (a > b ∨ a = b)` was refuted – the
    /// congruence-derived `f(a) = f(b)` carried `f(a)` as its reason, `f(a)` has
    /// no SAT variable, and the clause reduced to the unit `¬(f(a) > f(b))`,
    /// a level-0 conflict on a satisfiable formula.  Three cases exist, and each
    /// is now distinguished explicitly:
    ///
    /// 1. the term names an atom the SAT core still has assigned – emit its
    ///    currently-false literal;
    /// 2. the term tags an equality the theory layer *derived* and propagated
    ///    between theories – expand it into the EUF explanation recorded in
    ///    [`DerivedReasons`] and resolve those terms in turn;
    /// 3. the term is a registered theory tautology (`10 ≠ 20`, `true ≠ false`,
    ///    two term ids for the same constant) – it depends on no literal and
    ///    contributes nothing.
    ///
    /// Anything else is a bug in whichever caller injected the reason.  It trips
    /// a `debug_assert!` so the next occurrence is loud, and falls back to
    /// [`Self::full_assignment_conflict_clause`] – the negation of the whole
    /// current assignment, which is a valid (if maximally imprecise) lemma
    /// whenever the theories genuinely refute that assignment.
    ///
    /// # `None` is not "no conflict", it is "this conflict is unusable"
    ///
    /// The fallback itself can fail: with nothing assigned there is no literal
    /// to blame, and the negation of the empty assignment is the **empty
    /// clause** – an unconditional top-level refutation.  Emitting that would
    /// turn a lost-justification bug into a silent false `Unsat` in release
    /// builds, where the `debug_assert!`s above are compiled out.  So the
    /// fallback is fallible too, and `None` travels all the way out: see
    /// [`super::TheoryManager::conflict_from_terms`], which converts it into
    /// "abort this conflict and make the solver answer `Unknown`".
    pub(super) fn terms_to_conflict_clause(&self, terms: &[TermId]) -> Option<SmallVec<[Lit; 8]>> {
        let mut conflict: SmallVec<[Lit; 8]> = SmallVec::new();
        let mut emitted: FxHashSet<Var> = FxHashSet::default();
        let mut expanded: FxHashSet<TermId> = FxHashSet::default();
        let mut pending: Vec<TermId> = terms.to_vec();

        while let Some(term) = pending.pop() {
            // (1) The reason names a Boolean atom.
            //
            //     The same liveness requirement as case (2) applies, for a
            //     stronger reason: `analyze_theory_conflict` needs every literal
            //     of the clause to be *false*, and an atom the SAT core has not
            //     assigned has no false literal at all – `false_literal_of`
            //     would fall back to `¬var`, which is merely undefined.  A
            //     theory assertion whose reason atom is unassigned is one that
            //     outlived the trail entry that made it: a scope the manager
            //     could not reach (see `Solver::rebase_theory_state`) or an
            //     explanation read out of a tableau that has since been popped.
            //     Emitting it silently is how the task-#26 leak produced a
            //     false `unsat` without tripping a single net.
            if let Some(&var) = self.tables.term_to_var.get(&term) {
                if !self.reason_literal_is_live(term) {
                    debug_assert!(
                        false,
                        "theory conflict reason {term:?} names SAT variable {var:?}, \
                         which the core has not assigned: the assertion it justifies \
                         outlived the trail entry that made it"
                    );
                    return self.full_assignment_conflict_clause();
                }
                if emitted.insert(var) {
                    conflict.push(self.false_literal_of(var));
                }
                continue;
            }
            // (2) The reason tags a derived, propagated equality: replace it by
            //     the literals that justify it.  `expanded` bounds the walk, so
            //     a justification cycle cannot loop.
            //
            //     An explanation is only usable while every literal it names is
            //     still asserted.  The theory solvers outlive the manager that
            //     drove them (a fresh one is built per MBQI round), so an
            //     equality can survive in the tableau into a round whose trail
            //     no longer contains the literals that derived it.  Expanding
            //     such an explanation would put a literal that is *not* false
            //     into the clause, breaking the invariant
            //     `analyze_theory_conflict` relies on – the same class of bug
            //     as a missing explanation, and reported the same way.
            if let Some(mut justification) = self.accounting.derived_reasons.literals(term) {
                if let Some(stale) = justification.find(|&lit| !self.reason_literal_is_live(lit)) {
                    debug_assert!(
                        false,
                        "derived reason {term:?} is explained by {stale:?}, which is \
                         no longer asserted: the explanation outlived the assignment \
                         it was read out of"
                    );
                    return self.full_assignment_conflict_clause();
                }
                if expanded.insert(term)
                    && let Some(justification) = self.accounting.derived_reasons.literals(term)
                {
                    pending.extend(justification);
                }
                continue;
            }
            // (3) The reason is a theory tautology and depends on no literal.
            if self.tautological_reasons.contains(&term) {
                continue;
            }
            debug_assert!(
                false,
                "theory conflict reason term {term:?} has no SAT variable, no \
                 recorded explanation and is not a registered tautology: the \
                 conflict clause would silently omit part of its justification"
            );
            return self.full_assignment_conflict_clause();
        }

        // An empty clause is an unconditional top-level refutation.  Reaching
        // one from a non-empty reason set would mean the theory tautologies
        // alone are inconsistent, which they are not – so treat it as the same
        // class of bug and fall back to the conservative lemma.
        if conflict.is_empty() && !terms.is_empty() {
            debug_assert!(
                false,
                "theory conflict over {terms:?} produced an empty clause: that \
                 claims an unconditional refutation from tautologies alone"
            );
            return self.full_assignment_conflict_clause();
        }
        // Belt and braces for the remaining shape, `terms.is_empty()`: a theory
        // that reports a refutation blaming *nothing* has not justified it
        // either, and the clause built from it is again the empty clause.  It is
        // rejected here rather than assumed unreachable, because the cost of
        // being wrong is a refutation of every input.
        if conflict.is_empty() {
            debug_assert!(
                false,
                "theory reported a conflict with an empty reason set: the clause \
                 would be the empty clause, i.e. an unconditional refutation"
            );
            return None;
        }

        Some(conflict)
    }

    /// Is `term` a reason literal the SAT core currently has assigned?
    ///
    /// The single liveness authority for [`Self::terms_to_conflict_clause`]:
    /// both the atom case and the derived-equality expansion consult it, so a
    /// stale justification is reported the same way wherever it enters.
    ///
    /// A term that names no SAT variable at all is not a literal and cannot go
    /// stale – it resolves through the tautology / derived-equality cases
    /// instead, so it counts as live here.  `assigned_level` (not the polarity
    /// map) is the authority: it is the map pruned on backtrack,
    /// so an entry means the assignment still holds.  The polarity map is
    /// deliberately *not* pruned and therefore outlives the assignment it
    /// describes; reading it would call a retracted literal live.
    pub(super) fn reason_literal_is_live(&self, term: TermId) -> bool {
        match self.tables.term_to_var.get(&term) {
            Some(var) => self.is_level_assigned(*var),
            None => true,
        }
    }

    /// The literal of `var` that is **false** under the current assignment.
    ///
    /// `analyze_theory_conflict` (in `nixie-sat`) requires every literal of a
    /// theory conflict clause to be false, and a reason atom may hold either
    /// polarity: a disequality (`Eq` assigned false), a `~(a != b)`, or a Bool
    /// application assigned false all store their term as a theory reason.
    #[inline]
    fn false_literal_of(&self, var: Var) -> Lit {
        match self.assigned_pol_of(var) {
            // Atom currently true  → its false literal is ¬var.
            Some(true) => Lit::neg(var),
            // Atom currently false → its false literal is var.
            Some(false) => Lit::pos(var),
            // Polarity unknown.  Unreachable from `terms_to_conflict_clause`,
            // which now rejects any reason atom missing from `assigned_level`,
            // and `on_assignment` writes both maps together – so an entry in
            // `assigned_level` implies one in the polarity map.  Kept as a
            // total fallback for `full_assignment_conflict_clause`, matching
            // legacy behaviour rather than introducing a panic path.
            None => Lit::neg(var),
        }
    }

    /// The negation of every literal the SAT core currently has assigned, or
    /// `None` when there is no such literal.
    ///
    /// Every literal is false by construction, so the clause satisfies
    /// `analyze_theory_conflict`'s precondition, and it is entailed whenever the
    /// theories really do refute the current assignment.  It is the weakest
    /// possible lemma – the search makes minimal progress from it – which is
    /// exactly why it is reserved for the "cannot justify a reason" path that
    /// `debug_assert!` declares unreachable.  Ordered by variable index so the
    /// clause, and hence the whole search, stays deterministic.
    ///
    /// # Why it is fallible
    ///
    /// `assigned_level` empty means the SAT core has assigned nothing, and the
    /// negation of an empty assignment is the **empty clause**.  Handing that to
    /// `analyze_theory_conflict` is not a weak lemma, it is the strongest
    /// possible claim: the formula is refuted outright, in every context, no
    /// matter what was asserted.  Yet this function is only ever reached from a
    /// path that has just discovered it *cannot account for the justification*
    /// of a conflict – so the one thing that is certain there is that no
    /// refutation has been established.  In a debug build the `debug_assert!`s
    /// above fire first; in a release build they are gone, and returning the
    /// empty clause would convert a lost-justification bug into a silent false
    /// `Unsat`.
    ///
    /// `None` is therefore the honest answer: no literal can be blamed, so no
    /// lemma exists, and the caller must abort the conflict rather than refute.
    fn full_assignment_conflict_clause(&self) -> Option<SmallVec<[Lit; 8]>> {
        let mut vars: Vec<Var> = self
            .sat
            .assigned_level
            .iter()
            .enumerate()
            .filter_map(|(idx, &lvl)| (lvl != 0).then_some(Var::new(idx as u32)))
            .collect();
        if vars.is_empty() {
            return None;
        }
        vars.sort_unstable_by_key(|v| v.index());
        Some(vars.into_iter().map(|v| self.false_literal_of(v)).collect())
    }
}

/// Pins for the honesty net that keeps an **empty** conflict clause
/// unrepresentable.
///
/// An empty clause is not a weak lemma, it is the strongest possible claim:
/// "refuted, unconditionally, whatever was asserted".  Every code path that can
/// produce one here is a path that has just failed to justify a conflict, so
/// producing it would convert a lost-justification bug into a silent false
/// `Unsat` – in release builds, where the `debug_assert!`s are gone.  These
/// tests drive the fallback directly, with no assignment on the table.
#[cfg(test)]
mod tests;
