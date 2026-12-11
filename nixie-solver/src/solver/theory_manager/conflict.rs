//! `TheoryManager`: the conflict half of the implementation, split out of the
//! parent module so that file holds the struct, the configuration and
//! construction only (issue #64).

use super::*;

impl TheoryManager<'_> {
    /// Returns `true` once the check must stop on the caller's account: the
    /// caller's interrupt flag is raised, or the configured wall-clock
    /// deadline has passed.  `false` when neither is set, at the cost of the
    /// one branch a round without them always spent here.  The deadline half
    /// is always `false` in `no_std` builds (no clock); the flag's is not,
    /// since reading a flag needs no clock.
    #[inline]
    pub(crate) fn timed_out(&self) -> bool {
        let Some(limits) = self.round.limits.as_ref() else {
            return false;
        };
        if limits
            .interrupt
            .as_ref()
            .is_some_and(|flag| flag.load(core::sync::atomic::Ordering::Relaxed))
        {
            return true;
        }
        #[cfg(feature = "std")]
        {
            limits
                .deadline
                .is_some_and(|d| nixie_time::Instant::now() >= d)
        }
        #[cfg(not(feature = "std"))]
        {
            false
        }
    }

    /// Returns `true` if a real theory conflict was suppressed because the
    /// conflict limit was reached during this solve.  When set, the caller must
    /// treat any subsequent `Sat` as `Unknown`: the dropped conflict means the
    /// current assignment is not a verified model.
    pub(crate) fn resource_exhausted(&self) -> bool {
        self.resource_exhausted || self.bv_atom_unmodelled || self.bv_euf_undecided
    }

    /// Returns `true` if the exhaustion was recorded at the arith-ABSTENTION
    /// arm (the theory declined, nothing was suppressed).  See the field's
    /// doc comment; read by the LIA branch-lemma channel.
    pub(crate) fn abstention_exhausted(&self) -> bool {
        self.abstention_exhausted
    }

    /// Returns `true` if a theory conflict was dropped because its justification
    /// could not be accounted for.  Like [`Self::resource_exhausted`], the
    /// caller must then treat a `Sat` as `Unknown`.
    pub(crate) fn unjustified_conflict(&self) -> bool {
        self.unjustified_conflict
    }

    /// The single seam from "a theory refuted these reason terms" to a
    /// [`TheoryCheckResult`].
    ///
    /// Builds the conflict clause with [`Self::terms_to_conflict_clause`] and,
    /// when that cannot justify the conflict, **aborts the conflict** rather
    /// than emitting a clause: it flags [`Self::unjustified_conflict`] and
    /// reports `Sat`, which stops the SAT core from learning anything and makes
    /// the owning `Solver` answer `Unknown`.
    ///
    /// Routing every call site through here is what keeps the empty clause
    /// unrepresentable.  The alternative – returning "the negation of the empty
    /// assignment" – is the empty clause, i.e. a claim that the input is
    /// refuted unconditionally, produced by a code path whose whole premise is
    /// that it does not know why anything is refuted.  Answering `Unknown`
    /// loses a verdict; emitting that clause invents one.
    pub(crate) fn conflict_from_terms(&mut self, terms: &[TermId]) -> TheoryCheckResult {
        // `NIXIE_THEORY_CONFLICT_DUMP=1`: write every theory conflict's
        // antecedent set as a self-contained z3 check (`/tmp/theory_conflicts/`):
        // each antecedent asserted with its CURRENT polarity must be
        // unsatisfiable. A `sat` is an invalid theory conflict – the
        // false-`unsat` class. Diagnostic only (see `aprop_row_dump_clause`).
        #[cfg(feature = "std")]
        if self.theory_conflict_dump_enabled() {
            self.dump_theory_conflict(terms);
        }
        match self.terms_to_conflict_clause(terms) {
            Some(conflict) => TheoryCheckResult::Conflict(conflict),
            None => {
                self.unjustified_conflict = true;
                TheoryCheckResult::Sat
            }
        }
    }

    /// `NIXIE_THEORY_CONFLICT_DUMP`: one file per theory conflict, the
    /// antecedents asserted with their current polarity (derived-equality
    /// tags expanded through `derived_reasons`, tautologies dropped), the
    /// clause's variables declared over `QF_LIA`.
    #[cfg(feature = "std")]
    pub(crate) fn dump_theory_conflict(&self, terms: &[TermId]) {
        static N: std::sync::atomic::AtomicU32 = std::sync::atomic::AtomicU32::new(0);
        let Some(limit) = self.theory_conflict_dump_limit() else {
            return;
        };
        let n = N.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        if n >= limit {
            return;
        }
        use std::fmt::Write as _;
        let mut vars = std::collections::BTreeSet::new();
        let mut body = String::new();
        let mut pending: Vec<TermId> = terms.to_vec();
        let mut expanded: FxHashSet<TermId> = FxHashSet::default();
        let mut emitted: FxHashSet<TermId> = FxHashSet::default();
        while let Some(term) = pending.pop() {
            if !emitted.insert(term) {
                continue;
            }
            nixie_core::ast::pp::collect_var_names(self.manager, term, &mut vars);
            if let Some(var) = self.tables.term_to_var.get(&term).copied() {
                let ts = nixie_core::ast::pp::to_smt2(self.manager, term);
                match self.assigned_pol_of(var) {
                    Some(true) => {
                        let _ = writeln!(&mut body, "(assert {ts})");
                    }
                    Some(false) => {
                        let _ = writeln!(&mut body, "(assert (not {ts}))");
                    }
                    None => {
                        let _ = writeln!(&mut body, "; UNASSIGNED antecedent {ts}");
                    }
                }
                continue;
            }
            if self.accounting.derived_reasons.literals(term).is_some() {
                if expanded.insert(term)
                    && let Some(just) = self.accounting.derived_reasons.literals(term)
                {
                    pending.extend(just);
                }
                continue;
            }
            if self.tautological_reasons.contains(&term) {
                continue;
            }
            let _ = writeln!(
                &mut body,
                "; UNRESOLVED antecedent {}",
                nixie_core::ast::pp::to_smt2(self.manager, term)
            );
        }
        let _ = writeln!(&mut body, "(check-sat)");
        let mut file = String::from("(set-logic QF_LIA)\n");
        for v in &vars {
            let _ = writeln!(&mut file, "(declare-fun {v} () Int)");
        }
        file.push_str(&body);
        let _ = std::fs::create_dir_all("/tmp/theory_conflicts");
        let _ = std::fs::write(format!("/tmp/theory_conflicts/conflict{n:05}.smt2"), file);
    }
}
