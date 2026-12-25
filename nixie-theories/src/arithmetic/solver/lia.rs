//! `ArithSolver`: the lia half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;
use nixie_math::rational::r64;

impl ArithSolver {
    /// Cheap eager conflict probe for literal-assertion time: reports the
    /// bound-crossing conflicts only (see
    /// `Simplex::bound_crossing_conflict`).  O(variables), no pivoting, no
    /// branch-and-bound – the full LP/integer feasibility solve stays with
    /// [`Self::check`] at final-check time.  A `None` result proves nothing.
    pub fn check_bound_conflicts(&mut self) -> Result<TheoryResult> {
        // Row-driven schedule (NIXIE_ROWPROP=1): derive row consequences
        // HERE so crossings surface at ASSERTION time instead of
        // final-check.  Amortized by the derivation stamps – only rows
        // whose variables' bound versions changed re-derive – and it keeps
        // `check`'s discipline verbatim: discard any stale pending
        // crossing first, then tighten, then consume only what THIS
        // tighten planted (reason ids recycle across pops; no pop runs
        // between the tighten and the consume here).
        if self.knobs.rowprop {
            let _ = self.simplex.bound_crossing_conflict();
            self.tighten_tableau_bounds();
        }
        match self.simplex.bound_crossing_conflict() {
            None => Ok(TheoryResult::Sat),
            Some(reasons) => {
                // Map reason ids to terms WITHOUT truncating the reason
                // table (`reasons_from_ids` would cut it to `base`, but the
                // tableau rows still reference these ids).  A missing id
                // falls back to the full core, mirroring `check`'s contract
                // that a conflict explanation must never lose a cause.
                let mut terms: Vec<TermId> = Vec::with_capacity(reasons.len());
                for &r in &reasons {
                    match self.reasons.get(r as usize).copied() {
                        Some(term) => terms.push(term),
                        None => {
                            debug_assert!(
                                false,
                                "simplex reported reason id {r} with no recorded term"
                            );
                            return Ok(TheoryResult::Unsat(self.full_unsat_core()));
                        }
                    }
                }
                Ok(TheoryResult::Unsat(terms))
            }
        }
    }

    /// Issue #50: the **propagation tracker's** bounds on `term`'s variable –
    /// `(value, reason)` for the lower and the upper bound, each a direct
    /// consequence of the single atom that recorded it (`record_prop_bound`,
    /// [`ArithSolver::note_fixed_var`]), a strict bound keeping its
    /// infinitesimal (`+δ`: `x > value`).
    ///
    /// The simplex's own bounds cannot serve: a one-variable atom `x ◖ c`
    /// enters the tableau as a slack row `x − c ◖ 0`, and a row's
    /// consequence for `x` is visible only after a pivot or a row-driven
    /// tightening. So `(= k 2)` followed by `(not (> 1 k))` – a set witness
    /// pinned, then ordered below its pin – was refuted at the final check,
    /// one complete assignment later. The tracker is what the eager
    /// propagation reads instead.
    #[must_use]
    pub fn prop_bounds_of(
        &self,
        term: TermId,
    ) -> (
        Option<(DeltaRational, TermId)>,
        Option<(DeltaRational, TermId)>,
    ) {
        let Some(&var) = self.term_to_var.get(&term) else {
            return (None, None);
        };
        (
            self.prop_get_lower(var).map(|b| (b.value, b.reason)),
            self.prop_get_upper(var).map(|b| (b.value, b.reason)),
        )
    }

    /// simplex variable or either side is unbounded (no finite range).
    ///
    /// This is the difference-bound derivation that the per-variable interval
    /// fixpoint and simplex bound-propagation cannot do: a term like
    /// `D = fmt1 - fmt0 - 2`, bounded to `{0..4}` only through a bounded
    /// *difference* of free variables, gets its exact LP-implied range here.
    /// Mirrors z3's `opt_solver::maximize_objective` bound-inference path.
    ///
    /// **Sound** for integer case-splitting: the LP min ≤ every feasible value,
    /// so `ceil(min)` ≤ the least feasible integer; symmetrically `floor(max)`
    /// ≥ the greatest.  `[ceil(min), floor(max)]` is a superset of the true
    /// integer range, so the case-split `(or (= t lo) … (= t hi))` never
    /// excludes a value the term can take.
    #[must_use]
    pub fn lp_int_bounds(&mut self, term: TermId) -> Option<(i64, i64)> {
        let &var = self.term_to_var.get(&term)?;
        // Range over the ASSERTED (level-0) constraints only.  After a
        // satisfiable search the simplex still carries the model's
        // decision-level bounds (e.g. a decided `(= z -4)`); optimising over
        // that state returns the model's value as the range – a *subset* of
        // the true level-0 range – so the case-split `(t = lo ∨ … ∨ t = hi)`
        // would exclude reachable values and become an unsound permanent
        // clause (the `state_hygiene_audit` / `scope_rebase_adversarial`
        // inter-check `sat → unsat` regressions).  Popping to base leaves only
        // the asserted facts, which is the soundness criterion the case-split
        // needs.  Destructive, but `refine_int_case_split` is immediately
        // followed by a full `reset()`, so the discarded decision-level bounds
        // are re-derived by the re-solve.
        self.simplex.pop_to_base();
        let lo_real = match self.simplex.optimize_linexpr(&LinExpr::var(var)) {
            SimplexOptStatus::Optimal(v) => v,
            _ => return None,
        };
        let neg_max = match self.simplex.optimize_linexpr(&LinExpr {
            terms: smallvec::smallvec![(var, Rational64::from_integer(-1))],
            constant: Rational64::zero(),
        }) {
            SimplexOptStatus::Optimal(v) => v,
            _ => return None,
        };
        // `-neg_max` is CHECKED: at `neg_max = i64::MIN` the negation does
        // not fit, and a wrapped value would narrow the case-split range
        // (the false-`unsat` direction this helper's soundness note
        // exists for).
        let hi_real = checked_neg_r64(neg_max)?;
        Some((r64::ceil_i64(lo_real), r64::floor_i64(hi_real)))
    }

    /// Whether the CDCL-visible LIA branch channel is armed.
    ///
    /// **Default ON since the rung-3 campaign passed its pre-registered go
    /// bar** (12 seeds × 3 arms: 42 genuine recoveries, all 40 sat models
    /// z3-validated by binding + negation, zero wrong verdicts, the matched
    /// null dominated 42-vs-28, armed differentials clean – see
    /// `agent/memory/studies/2026-09-20-lia-branch-lemma-channel.md`).  Set
    /// `NIXIE_LIA_BRANCH_LEMMA=0` to restore the unarmed search (the
    /// pre-flip default).
    pub(crate) fn lia_branch_channel_on(&self) -> bool {
        TEST_FORCE_BRANCH_CHANNEL.load(core::sync::atomic::Ordering::Relaxed)
            || self.knobs.lia_branch_lemma
    }

    /// Record a CDCL-visible branch request at the internal search's
    /// budget decline (the ray signature – see `LiaBranchRequest`).
    /// Skipped unless the channel is armed, the fractional var's form is
    /// representable (integer coefficients over user terms, an
    /// i64-representable branch point, a non-`exact` row), or the queue is
    /// full.  This is a REQUEST, never a constraint: nothing changes about
    /// this check's verdict.
    pub(crate) fn note_lia_branch_request(&mut self, int_vars: &[VarId]) {
        if !self.lia_branch_channel_on()
            || self.lia_branch_requests.len() >= Self::MAX_LIA_BRANCH_REQUESTS
        {
            return;
        }
        let Some(FracVar::Branch { var, ceil, .. }) = self.find_fractional_int_var(int_vars) else {
            return;
        };
        // The branch point must be an i64 integer (the atom minter takes
        // `mk_int`; the wide-value class is a later rung).
        let k = ceil.to_integer();
        // The form: a user term's own variable (the atom is `(>= t k)`),
        // or an atom row's recorded slack form (`(>= sum(coef·term) rhs+k)`).
        // NOTE: `var_to_term` is push-ordered by TERM intern, not indexed by
        // var id (slack vars interleave in the same id space), so the var's
        // term is found through `term_to_var` – never by indexing.
        let term_of_var = self
            .var_to_term
            .iter()
            .find(|&&t| self.term_to_var.get(&t) == Some(&var))
            .copied();
        let (lhs, rhs) = if let Some(term) = term_of_var {
            (vec![(term, Rational64::one())], Rational64::zero())
        } else if let Some(form) = self.slack_forms.get(&var) {
            // `exact` rows are fine here: the minter builds an ATOM (a
            // manager term whose constant is an exact `IntConst`), never a
            // narrow re-intern – the `-rhs` wrap corner does not apply.
            (form.lhs.clone(), form.rhs)
        } else {
            return;
        };
        // Integer coefficients only: the minted atom must spell a linear
        // polynomial the parser can rebuild into the same row (fractional
        // coefficients would need `(/ c d)` spelling – a later rung).
        if lhs.iter().any(|(_, c)| c.denom() != &1) {
            return;
        }
        self.lia_branch_requests
            .push(LiaBranchRequest { lhs, rhs, k });
    }

    /// The pending (undrained) request count – diagnostics only.
    #[cfg(test)]
    pub(crate) fn lia_branch_requests(&self) -> &[LiaBranchRequest] {
        &self.lia_branch_requests
    }

    /// Drain the recorded CDCL-visible branch requests (the solver layer
    /// mints the atoms; see `LiaBranchRequest`).
    pub fn take_lia_branch_requests(&mut self) -> Vec<LiaBranchRequest> {
        core::mem::take(&mut self.lia_branch_requests)
    }

    pub(crate) fn find_fractional_int_var(&self, int_vars: &[VarId]) -> Option<FracVar> {
        let mut underivable: Option<VarId> = None;
        let mut best: Option<FracVar> = None;
        let mut best_range: Option<Rational64> = None;
        for &var in int_vars {
            // The value read must be WIDE-AWARE: a wide-basic integer
            // variable's raw `assignment` entry is exactly its exact value
            // only while that value narrows; otherwise it is stale and
            // reading it fabricates integrality (the false-`sat` class:
            // `(= (+ (* 27670116100584327436 v2) (* 9223372036854775808 v1))
            // -5)` with `v2 = 3` read `v1 = 0` and answered `sat` with an
            // invalid witness).  The exact un-narrowed value still yields
            // branch bounds when they fit `i64`.
            // The EXACT read (wide rows, wide points, narrow assignment
            // alike): a variable is RESOLVED exactly when its value is an
            // integer – integral real part AND no infinitesimal (an `Int`
            // variable resting at `r − δ` under a strict bound is NOT at
            // `r`; reading only the real part snapshot-published `r` as a
            // model value that violates the very bound – the wall cases
            // where the `k ± 1` tightening could not run).  Otherwise the
            // branch bounds are the exact floor/ceil at any width: the
            // `Underivable` class narrows to "no exact value at all".
            let branch = match self
                .simplex
                .narrow_point_value(var)
                .and_then(|narrow| narrow_floor_ceil(&narrow.real, &narrow.delta))
            {
                // NARROW FIRST (the #102 study: the scan below widens every
                // integer variable at every B&B node): on the narrow
                // channels the integrality test and the bounds are `i64`
                // arithmetic; a resolved variable `continue`s with no
                // allocation, a fractional one widens only its two bounds.
                // A `None` – a wide channel, a bound past `i64` – takes the
                // exact read, which decides the same way.
                Some(None) => continue,
                Some(Some((floor, ceil))) => FracVar::Branch {
                    var,
                    floor: num_rational::BigRational::from_integer(num_bigint::BigInt::from(floor)),
                    ceil: num_rational::BigRational::from_integer(num_bigint::BigInt::from(ceil)),
                },
                None => match self.simplex.point_value_exact(var) {
                    Some(exact) => {
                        if exact.real.fract().is_zero() && exact.delta.is_zero() {
                            continue;
                        }
                        let (floor, ceil) = super::super::simplex::Simplex::floor_ceil_big(
                            &exact.real,
                            &exact.delta,
                        );
                        FracVar::Branch { var, floor, ceil }
                    }
                    None => {
                        underivable = underivable.or(Some(var));
                        continue;
                    }
                },
            };
            let idx = var as usize;
            let lo = self.simplex.lower_real_at(idx);
            let hi = self.simplex.upper_real_at(idx);
            match (lo, hi) {
                (Some(lo), Some(hi)) => {
                    // CHECKED subtraction: on wide-literal instances the
                    // stored bounds straddle ±2^62, the difference leaves
                    // `i64` (num-rational's `sub` PANICS under
                    // debug-assertions and WRAPS in release – a wrapped
                    // range silently misranks the branch variable).  The
                    // range only RANKS candidates (any branch choice is
                    // sound), so a non-representable range ranks this
                    // candidate as worst-of-class instead of guessing: an
                    // unbounded-vars fallback ordering.  Found by the
                    // rehome canary's debug run after the derivation
                    // stamps changed which fractional variable the search
                    // visits first – the site is trajectory-independent
                    // (any B&B visit of a straddling pair hits it).
                    match num_traits::CheckedSub::checked_sub(&hi, &lo) {
                        Some(range) => {
                            if best_range.is_none_or(|r| range < r) {
                                best_range = Some(range);
                                best = Some(branch);
                            }
                        }
                        None => {
                            if best.is_none() {
                                best = Some(branch);
                            }
                        }
                    }
                }
                _ => {
                    if best.is_none() {
                        best = Some(branch);
                    }
                }
            }
        }
        best.or(if underivable.is_some() {
            Some(FracVar::Underivable)
        } else {
            None
        })
    }

    /// The branch-and-bound unsat core: the collected conflict atoms, falling
    /// back to the full reason set only when nothing was collected (defensive:
    /// an over-approximate core is sound, an empty one is not).
    ///
    /// The collection spans the WHOLE theory check – every conflict of every
    /// branch of the search, down to the free-variable sign splits – and is
    /// cleared once per check by [`Self::lia_branch_and_bound`], never by the
    /// nested calls.  A refutation is the union of its dead branches: an
    /// integer solution lies in one of them, and that branch's conflict
    /// refutes it.  A core that carried only the last branch's atoms would
    /// not be implied by the theory, and the clause learned from it would
    /// refute satisfiable assignments (the false `unsat` of two `div`/`mod`
    /// definitions, `nixie-solver/tests/false_unsat_lia_divmod.rs`).
    pub(crate) fn bnb_unsat_core(&self) -> Vec<TermId> {
        if self.bnb_used_reasons.is_empty() {
            return self.full_unsat_core();
        }
        let mut terms: Vec<TermId> = self
            .bnb_used_reasons
            .iter()
            .filter_map(|&r| self.reasons.get(r as usize).copied())
            .collect();
        terms.sort_unstable();
        terms.dedup();
        if terms.is_empty() {
            self.full_unsat_core()
        } else {
            terms
        }
    }

    /// Build a sound (over-approximate) unsat core: every assertion reason known
    /// to the solver.  When branch-and-bound proves integer-infeasibility, the
    /// full conjunction of asserted constraints is genuinely inconsistent, so
    /// returning all of them is a valid (if imprecise) conflict explanation.
    pub(crate) fn full_unsat_core(&self) -> Vec<TermId> {
        // Index 0 is the reserved \"no external reason\" dummy (see
        // [`Self::new`]); it names no atom and must never enter a core.
        let mut terms: Vec<TermId> = self
            .reasons
            .iter()
            .enumerate()
            .filter_map(|(i, &t)| if i == 0 { None } else { Some(t) })
            .collect();
        terms.sort_unstable();
        terms.dedup();
        terms
    }

    /// Snapshot the current (integral) LP assignment of every interned Int
    /// variable into `lia_model`.  Called at an integer-feasible leaf so that
    /// `value()` reports the integral model after branch-and-bound unwinds.
    /// The leaf tripwire's check, callable at any search point (env-gated;
    /// `tag` names the call site in the fire line).
    pub(crate) fn leaf_tripwire_check(&self, tag: &str) {
        // Leaf tripwire (env `NIXIE_LEAF_TRIPWIRE=1`, release-runnable –
        // the NIXIE_BOUND_TRIPWIRE precedent): at the dive's leaf, every
        // live atom row's slack entry must equal its KEY form evaluated at
        // the current exact points.  A divergence here is FORM CORRUPTION
        // (the definitional invariant holds – entry == own row – while the
        // row no longer entails the atom's constraint): the search's Sat
        // then rests on a system that silently dropped a committed
        // constraint, and the downstream gates catch it only as a
        // refuted-candidate `unknown` (item 93's proof chain: absent at
        // check() entry, present at the leaf – the corruption window is
        // the dive's branch-bound pushes and their re-feasibility pivots;
        // the victims include wide slacks).
        if tracing::enabled!(target: "nixie_theories::arith::lia", tracing::Level::DEBUG) {
            use core::fmt::Write as _;
            use num_rational::BigRational as BR;
            let mut broken = String::new();
            for ((key, reason), &slack) in self.atom_rows.iter() {
                if !self.simplex.has_live_bound(slack) {
                    continue;
                }
                // Class #4: a slack that left the basis (no defining row) or a
                // row whose exact evaluation declines cannot be compared – the
                // constraint is enforced by the bound plus the pivot's
                // (form-preserving, verified) reparametrization.
                if !self.simplex.has_defining_row(slack)
                    || self.simplex.row_eval_exact(slack).is_none()
                {
                    continue;
                }
                let mut floating = false;
                for &(term, _) in &key.terms {
                    if let Some(&v) = self.term_to_var.get(&term)
                        && self.simplex.is_wide_point(v)
                        && !self.simplex.has_live_bound(v)
                    {
                        floating = true;
                        break;
                    }
                }
                if floating {
                    continue;
                }
                let Some(sv) = self.simplex.point_value_exact(slack) else {
                    continue;
                };
                let mut want = BR::new(
                    num_bigint::BigInt::from(*key.constant.numer()),
                    num_bigint::BigInt::from(*key.constant.denom()),
                );
                let mut ok = true;
                for &(term, coef) in &key.terms {
                    let Some(&var) = self.term_to_var.get(&term) else {
                        ok = false;
                        break;
                    };
                    let Some(v) = self.simplex.point_value_exact(var) else {
                        ok = false;
                        break;
                    };
                    want += v.real
                        * BR::new(
                            num_bigint::BigInt::from(*coef.numer()),
                            num_bigint::BigInt::from(*coef.denom()),
                        );
                }
                if !ok || want.is_zero() {
                    continue;
                }
                let r = &sv.real / &want;
                let is_eq = self
                    .slack_forms
                    .get(&slack)
                    .is_some_and(|f| f.dir == SlackDir::Eq);
                let good = if is_eq { !r.is_zero() } else { r.is_positive() };
                if !good {
                    let own = self.simplex.row_eval_exact(slack);
                    let dir = self.slack_forms.get(&slack).map(|f| format!("{:?}", f.dir));
                    let _ = writeln!(
                        &mut broken,
                        "[{tag}] v{slack} reason={reason:?}: entry {:?} own-row {own:?} key-form {want:?} (r={r:?}, dir={dir:?})",
                        sv.real
                    );
                }
            }
            if !broken.is_empty() {
                tracing::debug!(
                target: "nixie_theories::arith::lia",
                    "[leaf-tripwire] atom rows detached at the leaf:
                {broken}"
                );
            }
        }
    }

    pub(crate) fn snapshot_lia_model(&mut self, int_vars: &[VarId]) {
        #[cfg(feature = "std")]
        if tracing::enabled!(target: "nixie_theories::arith::lia", tracing::Level::DEBUG)
            && let Some(v) = self.simplex.debug_verify_invariant()
        {
            let bt = std::backtrace::Backtrace::force_capture();
            tracing::debug!(target: "nixie_theories::arith::lia", "[inv-viol] at snapshot: {v}\n{bt}");
        }
        self.leaf_tripwire_check("snapshot");

        self.lia_model.clear();
        for &var in int_vars {
            // The honest NARROW integral value: the exact point value
            // rounded by the infinitesimal's sign (an `Int` variable at
            // `r ± δ` models at `r ± 1`), narrowed when representable.
            // The old body snapshotted the RAW real part – for a variable
            // resting on a strict bound that published `r` itself, a
            // witness violating the bound (the `i64::MIN`-corner class
            // where the `k ± 1` tightening cannot run).  A value beyond
            // width is left to the exact publication channel
            // (`value_exact`), never fabricated here.
            //
            // NARROW FIRST (the #102 study: this snapshot's `BigRational`
            // widening of every integer variable – two `BigInt`s and their
            // gcd each, then `fract`/`ceil`/`floor` and the ± 1 on them –
            // was 30 % of the growing script, every value a small
            // integer): a point on the narrow channels rounds in `i64`
            // ([`narrow_leaf_integer`]) and only the result widens.  A
            // `None` from it – a wide channel, an unresolved fractional
            // point, a shift past `i64` – takes the exact path below,
            // which publishes the same value or declines.
            if let Some(narrow) = self.simplex.narrow_point_value(var)
                && let Some(k) = narrow_leaf_integer(&narrow.real, &narrow.delta)
            {
                self.lia_model.insert(
                    var,
                    num_rational::BigRational::from_integer(num_bigint::BigInt::from(k)),
                );
                continue;
            }
            let Some(exact) = self.simplex.point_value_exact(var) else {
                continue;
            };
            let rounded = if exact.delta.is_positive() {
                if exact.real.fract().is_zero() {
                    exact.real.clone()
                        + num_rational::BigRational::from(num_bigint::BigInt::from(1))
                } else {
                    exact.real.ceil()
                }
            } else if exact.delta.is_negative() {
                if exact.real.fract().is_zero() {
                    exact.real.clone()
                        - num_rational::BigRational::from(num_bigint::BigInt::from(1))
                } else {
                    exact.real.floor()
                }
            } else {
                exact.real.clone()
            };
            if !rounded.fract().is_zero() {
                // Fractional exact value: unresolved – do not publish.
                continue;
            }
            // Store the integral leaf value EXACTLY (`BigRational`, any
            // width): the branch scopes pop right after this snapshot, and
            // the live reads would report the fractional pre-dive point.
            // The old narrow-only store left beyond-width leaf values to
            // `value_exact`'s live read – which declined on the popped
            // state, the model builder defaulted the variable to `0`, and
            // the evaluator refuted a genuine leaf model (the J5 class).
            self.lia_model.insert(var, rounded);
        }
        // The leaf's REAL values belong in the snapshot for the same
        // reason: the branch scopes pop right after, restoring a point
        // that may RE-VIOLATE strict bounds the leaf satisfied (a basic
        // resting at its strict bound's real part with no infinitesimal),
        // and the δ-instantiation computed over the popped state declines
        // – every real then published the sort default `0` and the
        // evaluator refuted the candidate (the J5 residual's real half).
        // Instantiating δ HERE, inside the leaf's scopes, yields the
        // concrete witness the leaf actually rests at.
        // δ₀ is computed on first use.  The exact instantiation is an O(k)
        // pass in `BigRational` over every variable and bound; a leaf whose
        // reals all rest on no strict bound – every LIA leaf bounded only
        // by atoms, the growing script's 1 000 checks – never needs it (the
        // #102 study profiled the pass at 6 % of that script).  `None`
        // outside: not computed; inside: the instantiation, or its decline.
        let mut d0: Option<Option<Rational64>> = None;
        let mut d0_exact: Option<Option<num_rational::BigRational>> = None;
        self.leaf_reals.clear();
        self.leaf_reals.resize(self.simplex.assignment_len(), None);
        // Every TERM's variable, wherever its id falls: variable ids are one
        // space with row slacks and constant columns, so a term interned
        // after a row (an incremental session asserting over time) sits
        // beyond `var_to_term.len()`.  The old `0..var_to_term.len()` range
        // skipped those, and the model then mixed this leaf's values (low
        // ids) with live reads (high ids) from wherever a later probe or
        // re-homing had moved the point – two terms the tableau held equal
        // published unequal, the model gate refuted the candidate, blocked
        // it, and a decidable `sat` came back `unknown`
        // (`agent/memory/studies/2026-12-12-fifteen-unknowns.md`).  A
        // one-shot solve interns every term before any row and never met it.
        for &var in self.term_to_var.values() {
            if self.lia_model.contains_key(&var) || self.int_vars.contains(&var) {
                continue; // integers are snapshotted above (rounded)
            }
            // NARROW: a real on the narrow channels is its `(real, δ)` point
            // entry; it is kept as such and instantiated when read.
            if let Some(narrow) = self.simplex.narrow_point_value(var)
                && let Some(slot) = self.leaf_reals.get_mut(var as usize)
            {
                if narrow.delta.is_zero() {
                    *slot = Some(narrow);
                    continue;
                }
                // The narrow `δ₀` is a `Rational64` pass; the exact one is a
                // `BigRational` pass over every variable and bound, and
                // with this loop covering every term it ran on every check
                // of the integer-heavy tasks – measured at 2.1x the time of
                // `LIA`'s small tasks.  The exact pass stays for the wide
                // states the narrow one declines (`Simplex::delta_instantiation`).
                if d0
                    .get_or_insert_with(|| self.simplex.delta_instantiation())
                    .is_some()
                {
                    *slot = Some(narrow);
                    continue;
                }
            }
            let Some(exact) = self.simplex.point_value_exact(var) else {
                continue;
            };
            let value = if exact.delta.is_zero() {
                exact.real
            } else {
                match d0_exact.get_or_insert_with(|| self.simplex.delta_instantiation_exact()) {
                    Some(d0) => exact.real + exact.delta * &*d0,
                    None => continue, // no positive instantiation at the leaf: leave unpublished
                }
            };
            self.lia_model.insert(var, value);
        }
        self.leaf_d0 = d0.unwrap_or(None);
    }

    /// Decide the recorded integer-equality subsystem *completely* via the
    /// Hermite (column-echelon) solve: `Infeasible` is a proof that the
    /// subsystem (and hence the whole problem) has no integer solution;
    /// `Incumbent` carries a concrete witness with free variables set to
    /// zero – lossless, because in column-echelon form the pivot variables
    /// are uniquely determined by their predecessors, so the witness exists
    /// iff any integer solution exists.
    ///
    /// This subsumes the historical GCD/fraction-free-Gaussian one-sided
    /// check: it resolves everything that check could (e.g.
    /// `y = 2x ∧ y = 2z + 1` ⇒ `2x − 2z = 1`) and additionally produces
    /// satisfying assignments for feasible systems – the class
    /// branch-and-bound cannot close (unbounded pure-equality systems such
    /// as the parity obligations; see
    /// `agent/memory/studies/2026-09-06-mixed-parity-lia-equality-gap.md`).
    ///
    /// A pure function of `int_equalities`; callers memoize via
    /// [`ArithSolver::int_eq_cache`].  Guards (system size,
    /// intermediate magnitude) return `GiveUp` – never a wrapped verdict.
    pub(crate) fn compute_int_eq_verdict(&self) -> IntEqVerdict {
        if self.int_equalities.is_empty() {
            return IntEqVerdict::GiveUp;
        }

        // Assign a dense column index to every variable that appears.
        let mut col_of: FxHashMap<VarId, usize> = FxHashMap::default();
        for eq in &self.int_equalities {
            for &(v, _) in &eq.terms {
                let next = col_of.len();
                col_of.entry(v).or_insert(next);
            }
        }
        let cols = col_of.len();
        let rows = self.int_equalities.len();
        if cols == 0 || rows.saturating_mul(cols) > 200_000 {
            return IntEqVerdict::GiveUp;
        }

        let mut mat: Vec<Vec<i128>> = vec![vec![0i128; cols]; rows];
        let mut rhs: Vec<i128> = vec![0i128; rows];
        for (r, eq) in self.int_equalities.iter().enumerate() {
            for &(v, c) in &eq.terms {
                if let Some(&col) = col_of.get(&v) {
                    mat[r][col] += i128::from(c);
                }
            }
            rhs[r] = i128::from(eq.rhs);
        }

        match super::super::lia::solve_integer_eq_system(&mat, &rhs) {
            // Map the row-lineage core to its reason terms; an unmappable
            // row (stale index – cannot happen while rows and reasons are
            // pushed/truncated in lockstep) falls back to the full core.
            super::super::lia::EqSolution::Infeasible(core) => {
                let terms: Option<Vec<TermId>> = core
                    .iter()
                    .map(|&r| self.int_equalities.get(r).map(|eq| eq.reason))
                    .collect();
                match terms {
                    Some(mut t) => {
                        t.sort_unstable();
                        t.dedup();
                        IntEqVerdict::Infeasible(t)
                    }
                    None => IntEqVerdict::Infeasible(self.full_unsat_core()),
                }
            }
            super::super::lia::EqSolution::GiveUp => IntEqVerdict::GiveUp,
            super::super::lia::EqSolution::Feasible(x) => {
                let mut witness = Vec::with_capacity(cols);
                for (var, &col) in &col_of {
                    let v = x[col];
                    let Ok(small) = i64::try_from(v) else {
                        return IntEqVerdict::GiveUp;
                    };
                    witness.push((*var, Rational64::from_integer(small)));
                }
                IntEqVerdict::Incumbent(witness)
            }
        }
    }

    /// Borrow the memoized verdict without copying its potentially large witness.
    /// Invalidated exactly when an equality is asserted or retracted by `pop`.
    pub(crate) fn int_eq_cache(&mut self) -> &IntEqCache {
        // The placeholder is ignored when the entry already exists. Compute
        // before borrowing the slot so the computation may read the equations.
        let verdict = if self.int_eq_verdict_cache.is_none() {
            self.compute_int_eq_verdict()
        } else {
            IntEqVerdict::GiveUp
        };
        self.int_eq_verdict_cache.get_or_insert(IntEqCache {
            verdict,
            rejected: false,
        })
    }

    /// Attempt the incumbent once per equality-set state; record rejection.
    pub(crate) fn try_cached_eq_incumbent(&mut self) -> bool {
        let c = self.int_eq_cache();
        if c.rejected {
            return false;
        }
        let IntEqVerdict::Incumbent(w) = &c.verdict else {
            return false;
        };
        // Only an actual attempt needs ownership across mutation of simplex.
        let w = w.clone();
        let ok = self.try_eq_incumbent(&w);
        if !ok && let Some(c) = self.int_eq_verdict_cache.as_mut() {
            c.rejected = true;
        }
        ok
    }

    /// Re-solve under a scoped pinning of an equality witness (`var = x*`
    /// for every covered variable, inside its own simplex scope, exactly
    /// like a branch bound).  If the LP accepts the pins and every integer
    /// variable lands integral, `lia_cuts_then_bnb` snapshots the model and
    /// reports `Sat` – a genuine model of *all* active rows (the pins
    /// enforce the witness; the LP enforces everything else).  Any other
    /// outcome pops the scope and the caller falls back honestly: the
    /// witness is one lattice point, not a characterization, when rows
    /// beyond the equalities exist.
    pub(crate) fn try_eq_incumbent(&mut self, witness: &[(VarId, Rational64)]) -> bool {
        self.simplex.push();
        for &(var, value) in witness {
            self.simplex.set_lower(var, value, BRANCH_REASON);
            self.simplex.set_upper(var, value, BRANCH_REASON);
        }
        // Lean probe – one LP re-solve plus an integrality scan, no cut
        // rounds: this runs at theory-check frequency during search, and a
        // doomed pinning (rows beyond the equalities reject the witness)
        // must cost one simplex pass, not a full cuts+B&B pipeline
        // (measured: the pipeline turned mixed-parity UNSAT from a fast
        // honest `unknown` into a timeout).
        let int_vars = self.interned_int_vars();
        let accepted = self.simplex.check().is_ok()
            && !self.simplex.resource_limit_reached()
            && self.find_fractional_int_var(&int_vars).is_none();
        if accepted {
            self.snapshot_lia_model(&int_vars);
        }
        self.simplex.pop();
        accepted
    }

    /// Entry point for the LIA integrality search (cuts + branch-and-bound).
    ///
    /// Precondition: the LP relaxation is feasible and not resource-limited.
    /// All live bounds are asserted-atom bounds at entry (branch bounds exist
    /// only inside [`Self::bnb_recurse`]'s scopes), so Gomory cuts derived
    /// here are valid for the entire search and their reasons are real atoms.
    /// Everything the search adds – cut rows and branch bounds – lives inside
    /// ONE simplex scope popped before returning, so nothing leaks past this
    /// theory check into a different atom assignment (where a cut would be
    /// unsound).
    pub(crate) fn lia_branch_and_bound(&mut self) -> Result<TheoryResult> {
        // Eager Diophantine refutation: when the Hermite solve of the
        // recorded equalities (assertion rows plus search-propagated
        // equality atoms – the cache invalidates on every assert_eq/pop)
        // already proves integer-infeasibility, return the conflict NOW.
        // This is the leaf-firing mechanism: at a search leaf the
        // propagated link equalities make the system parity-inconsistent,
        // and without this check the refutation only surfaces AFTER
        // branch-and-bound burns LIA_MAX_NODES at that check – which
        // starves CDCL of the fast conflict loop it needs to learn the
        // parity clauses (the mixed-parity study's honest-timeout class).
        // Only the Infeasible direction is eager: an accepted incumbent
        // eagerly changes theory verdicts from Unknown to Sat under
        // partial assignments and measurably steers searches badly; the
        // incumbent stays post-hoc.
        //
        // The conflict collection starts here, once per check: every
        // nested search below adds to it and none clears it, so the core
        // exported at any exit is the union over the whole tree (see
        // [`Self::bnb_unsat_core`]).
        self.bnb_used_reasons.clear();
        if let IntEqVerdict::Infeasible(core) = &self.int_eq_cache().verdict {
            return Ok(TheoryResult::Unsat(core.clone()));
        }
        self.simplex.push();
        let result = self.lia_cuts_then_bnb()?;
        self.simplex.pop();
        match result {
            TheoryResult::Unknown => {}
            other => return Ok(other),
        }
        // The search gave up (unbounded variables, or its node/depth budget).
        // The complete Diophantine verdict upgrades the historical one-sided
        // check: `Infeasible` is a proof (converting a would-be `Unknown`
        // into a proven `Unsat` – everything the old GCD-elimination fallback
        // resolved, e.g. `y = 2x ∧ y = 2z + 1`), and `Incumbent` is re-pinned
        // through a scoped LP re-solve that respects every other active row;
        // acceptance yields a genuine integral model where branch-and-bound
        // could not construct one (the unbounded pure-equality class).
        match &self.int_eq_cache().verdict {
            IntEqVerdict::Infeasible(core) => Ok(TheoryResult::Unsat(core.clone())),
            IntEqVerdict::Incumbent(_) => {
                if self.try_cached_eq_incumbent() {
                    Ok(TheoryResult::Sat)
                } else {
                    Ok(TheoryResult::Unknown)
                }
            }
            IntEqVerdict::GiveUp => Ok(TheoryResult::Unknown),
        }
    }

    /// Gomory-cut rounds, then branch-and-bound, inside the caller's scope.
    pub(crate) fn lia_cuts_then_bnb(&mut self) -> Result<TheoryResult> {
        nixie_core::stack_guard!(Ok(TheoryResult::Unknown));
        // The conflict collection is NOT cleared here: this runs once per
        // branch of a sign split, and the union of the branches' conflicts
        // is the core (`lia_branch_and_bound` clears it, once per check).
        for round in 0..Self::LIA_MAX_CUT_ROUNDS {
            // Re-solve after the previous round's cuts.
            match self.simplex.check() {
                Ok(()) => {
                    if self.simplex.resource_limit_reached() {
                        return Ok(TheoryResult::Unknown);
                    }
                }
                // The cuts alone refuted the current atom assignment.  The
                // conflict's reasons (which include the cut's own reason
                // sets) are the precise core.
                Err(reasons) => {
                    self.note_bnb_conflict_reasons(&reasons);
                    return Ok(TheoryResult::Unsat(self.bnb_unsat_core()));
                }
            }
            let int_vars = self.interned_int_vars();
            // Z3 `patch_basic_columns` – the cheap integrality move FIRST
            // (before any cut/branch): move nonbasic integer columns so
            // fractional integer basics land on integers, bounds kept, no
            // pivots.  On the equality-chain / random-LP families this
            // finds the integral point outright where cut rounds + internal
            // B&B would grind hundreds of re-feasibilizations (the measured
            // `problem__022` shape: 285 make_feasible invocations, rational
            // entries compounding to the wide store's gcd storm).
            if round == 0
                && self
                    .simplex
                    .patch_int_columns(&|v| self.int_vars.contains(&v))
            {
                self.snapshot_lia_model(&int_vars);
                return Ok(TheoryResult::Sat);
            }
            if self.find_fractional_int_var(&int_vars).is_none() {
                // Cuts closed the integrality gap outright – every integer
                // variable's value is derivably integral (the tri-state
                // read treats an underivable wide-basic value as NOT
                // integral, so this acceptance never rests on a fabricated
                // entry).
                self.snapshot_lia_model(&int_vars);
                return Ok(TheoryResult::Sat);
            }
            // The tight rhombus (issue #140): two boxed rows, nearly
            // parallel, resting at their bounds, with no integer point
            // though every LP vertex is feasible – refuted by their
            // shortest integer combination, before the cuts and the search
            // that cannot see it.  Once per call: the rows do not change
            // within the cut rounds.
            if round == 0
                && let Some(terms) = self.two_row_combination_conflict()
            {
                return Ok(TheoryResult::Unsat(terms));
            }
            // Derive cuts from fractional integer basic rows.
            let mut candidates: Vec<VarId> = self
                .simplex
                .tableau_keys()
                .filter(|v| self.int_vars.contains(v) && !self.simplex.value(*v).is_integer())
                .collect();
            candidates.sort_unstable();
            let mut added = 0usize;
            for var in candidates {
                if added >= Self::LIA_MAX_CUTS_PER_ROUND {
                    break;
                }
                if let Some((cut, reasons)) = self.gomory_cut(var)
                    && self.simplex.add_le_with_reasons(cut, reasons).is_some()
                {
                    added += 1;
                }
            }
            if added == 0 {
                break; // no (more) derivable cuts: fall through to B&B
            }
        }
        // Branch-and-bound over the (cut-tightened) relaxation.  It is the
        // common exit on saturated integer inputs: the LP optimum is already
        // integral and B&B stops at its first node.
        let int_vars = self.interned_int_vars();
        let mut nodes: usize = 0;

        // Free-variable sign splits (Z3's `constrain_free_vars`,
        // theory_arith_int.h) – but only when the cut loop actually *failed
        // because of* free nonbasics: a fractional integer row that still
        // has unbounded variables keeps `gomory_cut` from firing, and plain
        // B&B then diverges on the unbounded ray while the integer conflict
        // is global (k7: `r = 2S - 2q`, `r in [0,1]`, `q < S`).  Z3
        // internalizes `v >= 0` case-split atoms so the DPLL layer bounds
        // them; here the split happens inside the theory: branch
        // `u >= 0` / `u <= -1` per free variable and re-run the whole
        // cuts-then-B&B inside each side, where the variable rests at its
        // new bound, the cut machinery applies (see
        // [`Self::cuts_in_split_scope`]), and the parity conflicts close.
        // Exhaustive (the two branches cover every integer of `u`), depth
        // bounded by the free-variable count, capped.
        let free_vars = self.uncuttable_free_vars();
        if !free_vars.is_empty() {
            return self.close_free_vars_then_bnb(&free_vars);
        }
        self.bnb_search(&int_vars, &mut nodes)
    }

    /// The free integer variables that keep the cut machinery from firing:
    /// nonbasics (bounded on neither side) of rows whose integer basic is
    /// fractional – exactly the rows `gomory_cut` had to refuse – plus free
    /// fractional integer basics, which plain B&B diverges on and which
    /// appear in no row (a basic is defined *by* its row, so the row walk
    /// alone misses them).  Z3's collection is the row-local part; the
    /// basics are the divergers this exists to stop.  Capped: more free
    /// variables than the cap falls back to the ordinary search
    /// (completeness only).
    pub(crate) fn uncuttable_free_vars(&self) -> Vec<VarId> {
        /// A handful of sign splits is plenty for the parity shapes this
        /// exists for; the cap bounds the 2^k recursion.
        const MAX_FREE_SPLITS: usize = 8;
        let mut out: Vec<VarId> = Vec::new();
        let is_free = |v: VarId| {
            let j = v as usize;
            self.simplex.bound_lower_at(j).is_none() && self.simplex.bound_upper_at(j).is_none()
        };
        for (var, row) in self.simplex.tableau_iter() {
            if !self.int_vars.contains(&var) || self.simplex.value(var).is_integer() {
                continue;
            }
            if self.simplex.is_basic(var as usize) {
                if is_free(var) && !out.contains(&var) {
                    out.push(var);
                }
                continue;
            }
            for (xj, a_j) in &row.terms {
                let xj = *xj;
                let j = xj as usize;
                if a_j.is_zero()
                    || !self.int_vars.contains(&xj)
                    || self.simplex.is_basic(j)
                    || !is_free(xj)
                    || out.contains(&xj)
                {
                    continue;
                }
                out.push(xj);
                if out.len() >= MAX_FREE_SPLITS {
                    return out;
                }
            }
        }
        out
    }

    /// Z3's `constrain_free_vars` analogue: sign-split each free integer
    /// variable (`u >= 0` / `u <= -1`) and re-run the full
    /// cuts-then-branch-and-bound inside each side, where `u` rests at its
    /// new bound and Gomory cuts apply ([`Self::cuts_in_split_scope`] is
    /// set for the recursion).  Both branches together cover every integer
    /// value of `u`, so an all-`Unsat` outcome is a proof; a `Sat` leaf is
    /// a found model; `Unknown` propagates honestly.
    pub(crate) fn close_free_vars_then_bnb(&mut self, free_vars: &[VarId]) -> Result<TheoryResult> {
        nixie_core::stack_guard!(Ok(TheoryResult::Unknown));
        let Some((&u, _rest)) = free_vars.split_first() else {
            // Leaf: every previously-free variable is bounded on one side
            // now, so nonbasics rest at bounds and the Gomory cut machinery
            // applies – re-run the whole cuts-then-B&B.  Well-founded: the
            // free list inside this scope is a strict subset (every split
            // variable gained a bound), so the re-entry reaches the cut
            // loop, not another split of the same variables.
            let saved = self.cuts_in_split_scope;
            self.cuts_in_split_scope = true;
            let r = self.lia_cuts_then_bnb();
            self.cuts_in_split_scope = saved;
            return r;
        };
        let mut saw_unknown = false;
        for (bound, upper) in [
            (Rational64::zero(), false),
            (Rational64::from_integer(-1), true),
        ] {
            self.simplex.push();
            if upper {
                self.simplex.set_upper(u, bound, BRANCH_REASON);
            } else {
                self.simplex.set_lower(u, bound, BRANCH_REASON);
            }
            let saved = self.cuts_in_split_scope;
            self.cuts_in_split_scope = true;
            let child = match self.simplex.check() {
                Ok(()) if !self.simplex.resource_limit_reached() => {
                    let inner_free = self.uncuttable_free_vars();
                    if inner_free.is_empty() {
                        self.lia_cuts_then_bnb()
                    } else {
                        self.close_free_vars_then_bnb(&inner_free)
                    }
                }
                Ok(()) => {
                    // Pivot budget exhausted: Unknown, never a fabricated Sat.
                    Ok(TheoryResult::Unknown)
                }
                Err(reasons) => {
                    self.note_bnb_conflict_reasons(&reasons);
                    Ok(TheoryResult::Unsat(self.bnb_unsat_core()))
                }
            };
            self.cuts_in_split_scope = saved;
            self.simplex.pop();
            match child? {
                TheoryResult::Sat => return Ok(TheoryResult::Sat),
                TheoryResult::Unknown => saw_unknown = true,
                TheoryResult::Unsat(_) | TheoryResult::Propagate(_) => {}
            }
        }
        if saw_unknown {
            Ok(TheoryResult::Unknown)
        } else {
            Ok(TheoryResult::Unsat(self.bnb_unsat_core()))
        }
    }

    /// Generate a Gomory mixed-integer (GMI) cut from the tableau row of the
    /// fractional integer basic variable `var`.
    ///
    /// Port of Z3 `theory_arith_int::mk_gomory_cut` (and this crate's
    /// `lia::cuts::tableau_row_cut`, which documents the same derivation):
    /// rewrite the row
    ///
    /// ```text
    /// x_B = x̄_B + Σ_j â_j · y_j ,   y_j = x_j − l_j ≥ 0 (resting at a lower bound)
    ///                                  y_j = u_j − x_j ≥ 0 (resting at an upper bound)
    /// ```
    ///
    /// with `f0 = frac(x̄_B) ∈ (0,1)` and emit the valid inequality
    /// `Σ_j γ_j·y_j ≥ 1`: for integer `y_j` (integer variable resting at an
    /// integer bound) with `f_j = frac(−â_j)`, `γ_j = f_j/f0` if `f_j ≤ f0`
    /// else `γ_j = (1−f_j)/(1−f0)`; for continuous `y_j` with `ā_j = −â_j`,
    /// `γ_j = −ā_j/f0` if `ā_j ≥ 0` else `γ_j = ā_j/(1−f0)`.  The returned
    /// `LinExpr` encodes the cut in the `C ≤ 0` convention of
    /// [`Simplex::add_le_with_reasons`], together with the reason ids of
    /// every bound the derivation consumed – the cut is a consequence of
    /// exactly those asserted atoms (the row itself is a slack *definition*
    /// and carries no assertion).
    ///
    /// Returns `None` when no sound root-scoped cut is derivable: `var` not
    /// a fractional integer basic variable; a row variable resting at no
    /// finite bound; any involved bound being a branch bound (reason 0 –
    /// such a cut is only valid inside that branch); a coefficient exceeding
    /// [`Self::LIA_CUT_MAX_DENOM`]; or an empty polynomial.
    pub(crate) fn gomory_cut(&self, var: VarId) -> Option<(LinExpr, SmallVec<[u32; 4]>)> {
        if !self.int_vars.contains(&var) {
            return None;
        }
        if !self.simplex.is_basic(var as usize) {
            return None;
        }
        let bar = self.simplex.value(var);
        let f0 = r64::frac(bar);
        if f0.is_zero() {
            return None; // integral value: nothing to cut
        }

        let row = self
            .simplex
            .tableau_iter()
            .into_iter()
            .find(|(v, _)| *v == var)
            .map(|(_, e)| e.into_owned())?;
        if row.terms.is_empty() {
            return None;
        }

        let one = Rational64::one();
        let one_minus_f0 = one - f0;
        let mut reasons: SmallVec<[u32; 4]> = SmallVec::new();
        let mut cut = LinExpr::new();
        // `Σ γ_j y_j ≥ 1`  ⟺  `R − Σ c_j x_j ≤ 0` with `c_j = ±γ_j` (sign per
        // resting side) and `R = 1 + Σ γ_j·(± bound)`.
        let mut rhs = one;

        for (xj, a_j) in &row.terms {
            let xj = *xj;
            let a_j = *a_j;
            if a_j.is_zero() {
                continue;
            }
            let j = xj as usize;
            let vj = self.simplex.value(xj);
            let lo = self.simplex.bound_lower_at(j);
            let hi = self.simplex.bound_upper_at(j);
            // Which finite bound the non-basic rests at (needed to form the
            // non-negative slack y_j).  Resting at none ⇒ no sound cut.
            // A WIDE resting bound has no `i64` algebra for the GMI
            // formulas below – the cut is declined (an optimization;
            // branch-and-bound stays complete).
            let narrow_real = |b: &super::super::simplex::Bound| b.value.narrow().map(|v| v.real);
            let (at_lower, bound) = if lo.is_some_and(|b| narrow_real(b) == Some(vj)) {
                (true, lo)
            } else if hi.is_some_and(|b| narrow_real(b) == Some(vj)) {
                (false, hi)
            } else {
                return None;
            };
            let bound = bound?;
            // Branch bounds carry [`BRANCH_REASON`] (no external
            // justification): a cut using one is only valid inside that
            // branch, never at the root where cuts are asserted.  Inside a
            // free-variable split scope the cut *is* scoped to the branch
            // (the simplex scope pops with it), so the bound is usable; the
            // sentinel itself never enters the reason list either way –
            // `note_bnb_conflict_reasons` filters it before any core is
            // exported.
            if bound.reason == BRANCH_REASON && !self.cuts_in_split_scope {
                return None;
            }
            for r in bound.all_reasons() {
                if r == BRANCH_REASON {
                    if !self.cuts_in_split_scope {
                        return None;
                    }
                    continue;
                }
                if !reasons.contains(&r) {
                    reasons.push(r);
                }
            }

            // Stored row orientation: x_B = x̄_B + Σ â_j y_j with â_j = a_j at
            // a lower bound and â_j = −a_j at an upper bound; the canonical
            // GMI coefficient formulas use ā_j = −â_j.
            let hat_a = if at_lower { a_j } else { -a_j };
            let bar_a = -hat_a;

            let is_int_here = self.int_vars.contains(&xj)
                && bound.value.narrow().is_some_and(|b| b.real.is_integer());
            // CHECKED GMI coefficient arithmetic: `fj / f0` (and the
            // siblings below) PANICKED in debug and silently WRAPPED in
            // release on the dillig wide-bound family – and a wrapped
            // coefficient is not merely a bad cut, it is an UNSOUND LEMMA
            // asserted into the tableau. Declining the cut is always sound
            // (cuts are an optimization; branch-and-bound remains
            // complete).
            let gamma = if is_int_here {
                let fj = r64::frac(bar_a);
                if fj.is_zero() {
                    continue; // γ_j = 0: the term drops out of the cut
                }
                if fj <= f0 {
                    checked_div_r64(fj, f0)?
                } else {
                    checked_div_r64(one - fj, one_minus_f0)?
                }
            // GMI continuous-variable coefficient for `ā_j ≥ 0` (with the
            // `x_B = b̄ − Σ ā_j y_j` textbook orientation `bar_a` carries):
            // `γ_j = ā_j / f0 ≥ 0`.  The previous `-bar_a / f0` here flipped
            // the sign for every non-negative coefficient, emitting a
            // negative γ – the derived cut then excluded genuine integer
            // points (a satisfiable four-constraint QF_LIA system was
            // refuted `unsat` once a second cut round used the first round's
            // continuous cut slacks; caught by the arith incremental-vs-
            // replay differential fuzzer).
            } else if bar_a >= Rational64::zero() {
                checked_div_r64(bar_a, f0)?
            } else {
                checked_div_r64(hat_a, one_minus_f0)?
            };
            if gamma.is_zero() {
                continue;
            }
            // Coefficient guard: huge cut coefficients poison every later
            // pivot on the cut row.
            if gamma.denom().abs() > Self::LIA_CUT_MAX_DENOM
                || gamma.numer().abs() > Self::LIA_CUT_MAX_DENOM
            {
                return None;
            }

            // The `γ_j·bound` accumulation is checked for the same reason:
            // a wrapped `rhs` publishes a cut that is not implied by its
            // reasons.
            let contrib = checked_mul_r64(gamma, bound.value.narrow()?.real)?;
            if at_lower {
                cut.add_term(xj, -gamma);
                rhs = checked_add_r64(rhs, contrib)?;
            } else {
                cut.add_term(xj, gamma);
                rhs = checked_sub_r64(rhs, contrib)?;
            }
        }

        if cut.terms.is_empty() {
            return None;
        }
        cut.add_constant(rhs);
        Some((cut, reasons))
    }

    /// Recursive branch-and-bound over integer variables.
    ///
    /// Uses balanced simplex push/pop so no branch constraint leaks into the
    /// caller's decision level.  The satisfying integral assignment is captured
    /// into `lia_model` at the feasible leaf (before the pushes unwind), so
    /// `value()` can report it afterwards.
    ///
    /// Returns:
    /// - `Sat` if an integral assignment is found;
    /// - `Unsat(core)` if BOTH branches on the fractional variable are
    ///   infeasible (integer-infeasible);
    /// - `Unknown` if the depth/node budget is exhausted, or a sub-solve hit the
    ///   simplex pivot limit – never a fabricated Sat/Unsat.
    ///
    /// Branch-and-bound over integer variables, as an EXPLICIT heap stack.
    ///
    /// Two-child DFS: at each node pick a fractional integer variable, explore
    /// `x ≤ ⌊x̄⌋` then `x ≥ ⌈x̄⌉`, short-circuit on the first integral leaf
    /// (`Sat`), and conclude `Unsat` only when every branch is a *proven*
    /// dead end (any unresolved branch downgrades the verdict to `Unknown`).
    /// One simplex scope per live branch, pushed before descending and popped
    /// when the subtree under it finishes, so no branch bound leaks into a
    /// sibling; the satisfying assignment is snapshotted at the leaf, inside
    /// all open scopes.
    ///
    /// The recursion is a `Vec` of node frames rather than native calls: tree
    /// depth is bounded only by [`Self::LIA_MAX_DEPTH`] and the instance, and
    /// native recursion over user-controlled depth overflows the thread stack
    /// (observed as SIGABRT on WiSA inputs around depth 4k).  A frame
    /// `{var, up_done, saw_unknown}` is the node whose DOWN (or UP) branch
    /// scope is currently open on top of the simplex scope stack; the scope
    /// and the frame are pushed and popped together, so
    /// `simplex scopes open == stack.len()` holds at every node body.
    /// Depth-first integral dive for the B&B root (see the call site).
    ///
    /// At each level, pin the first fractional integer variable to its
    /// floor (then ceil) via scoped equal bounds and recurse; accept the
    /// first feasible fully-integral leaf as the model.  Equalities cannot
    /// drift, so recursion depth is bounded by `int_vars.len()`; the node
    /// cap bounds the worst case (2^depth) and merely falls back to the
    /// ordinary search.
    pub(crate) fn integral_dive(&mut self, int_vars: &[VarId], nodes: &mut usize) -> bool {
        nixie_core::stack_guard!(false);
        /// Probe budget: beyond this the dive declines (the ordinary
        /// branch-and-bound takes over); the dive is a heuristic repair for
        /// the free-nonbasic divergence, not a decision procedure.
        const MAX_DIVE_NODES: usize = 512;
        if *nodes >= MAX_DIVE_NODES {
            return false;
        }
        *nodes += 1;

        let (var, floor, ceil) = match self.find_fractional_int_var(int_vars) {
            Some(FracVar::Branch { var, floor, ceil }) => (var, floor, ceil),
            // No honest value and no representable branch bounds: the dive
            // cannot proceed soundly – decline (the ordinary search will
            // surface the decline as `Unknown`).
            Some(FracVar::Underivable) => return false,
            None => {
                // Fully integral – and FEASIBLE: the dive's base case can run
                // right after a failed sibling's scope pop, whose persisted
                // pivots left basic values outside their (restored, wider)
                // windows.  Snapshotting that state publishes a model that
                // violates asserted atoms, so gate on a fresh feasibility
                // probe (re-derives the stale assignment first); an infeasible
                // state declines the dive and lets the ordinary branch-and-
                // bound – whose every node re-solves – handle it.
                if !self.simplex.state_feasible() {
                    return false;
                }
                // Re-scan at the post-`state_feasible` state: the probe's
                // `crash_basis` re-derivation may have replaced the very
                // entries the scan read (a stale integral-looking entry
                // whose row-true value is fractional).  The snapshot
                // publishes the re-derived values, so integrality must be
                // established for THOSE – the same
                // re-scan-after-the-feasibility-probe discipline the B&B
                // leaf and `try_eq_incumbent` apply.
                if self.find_fractional_int_var(int_vars).is_some() {
                    return false;
                }
                self.snapshot_lia_model(int_vars);
                return true;
            }
        };
        self.leaf_tripwire_check("dive-pre");
        for k in [floor, ceil] {
            let k = super::super::delta::BigDeltaRational::real_only(k);
            self.simplex.push();
            self.simplex
                .set_lower_exact(var, k.clone(), smallvec::smallvec![BRANCH_REASON]);
            self.simplex
                .set_upper_exact(var, k, smallvec::smallvec![BRANCH_REASON]);
            let feasible =
                matches!(self.simplex.check(), Ok(())) && !self.simplex.resource_limit_reached();
            if feasible {
                self.leaf_tripwire_check("dive-post");
            }

            if feasible && self.integral_dive(int_vars, nodes) {
                self.simplex.pop();
                return true;
            }
            self.simplex.pop();
        }
        false
    }

    pub(crate) fn bnb_search(
        &mut self,
        int_vars: &[VarId],
        nodes: &mut usize,
    ) -> Result<TheoryResult> {
        struct Node {
            var: VarId,
            /// The node's exact up-branch bound (`ceil` of the exact
            /// fractional value, captured at node creation – see the
            /// unwind loop for why it is not re-read from the assignment).
            /// An integral `BigRational`: the exact channel at any width.
            ceil: num_rational::BigRational,
            up_done: bool,
            saw_unknown: bool,
        }
        /// Take one branch of `var`; on a feasible, unresolved LP return
        /// `true` with the branch scope left OPEN (the caller descends),
        /// otherwise pop the scope and return `false` (with `unknown` set
        /// when the failure was a resource limit rather than infeasibility).
        fn take_branch(
            s: &mut ArithSolver,
            var: VarId,
            bound: num_rational::BigRational,
            upper: bool,
            unknown: &mut bool,
        ) -> bool {
            // The EXACT branch bound (an integral `BigRational`): the
            // widened store takes it at any width – the `Underivable`
            // decline exists now only for a value with no exact read.
            let bound = super::super::delta::BigDeltaRational::real_only(bound);
            s.simplex.push();
            if upper {
                s.simplex
                    .set_upper_exact(var, bound, smallvec::smallvec![BRANCH_REASON]);
            } else {
                s.simplex
                    .set_lower_exact(var, bound, smallvec::smallvec![BRANCH_REASON]);
            }
            match s.simplex.check() {
                Ok(()) if !s.simplex.resource_limit_reached() => true,
                Ok(()) => {
                    // Pivot budget exhausted: Unknown, never a fabricated Sat.
                    s.simplex.pop();
                    *unknown = true;
                    false
                }
                Err(reasons) => {
                    // LP infeasible: a proven dead end; its atom reasons feed
                    // the tree-level unsat core.
                    s.note_bnb_conflict_reasons(&reasons);
                    s.simplex.pop();
                    false
                }
            }
        }

        let mut stack: Vec<Node> = Vec::new();
        loop {
            // ======== one node body ========
            if stack.is_empty() {
                // Integral dive (once per bnb_search, at the root).  The
                // LP's fractional vertex sits on rays whose endpoints are
                // integers of the fractional variables: free nonbasic
                // integer variables rest at arbitrary values (the crash
                // basis defaults them to zero), which makes Gomory cuts
                // inapplicable (their derivation assumes bound-resting
                // nonbasics) and plain inequality branching divergent – the
                // LP re-optimizes to the next half-integral point forever
                // (`y = 2a + 1` walked a := -1/2, -3/2, -5/2 … to the depth
                // cap; the jain/Ultimate `unknown`s).  Pinning each
                // fractional variable to `floor`/`ceil` *equalities* under
                // scoped bounds cannot drift, so the dive is at most
                // #int-vars deep; a leaf that is feasible and fully
                // integral is a *found model*, accepted only as such.
                let mut dive_nodes = 0usize;
                if self.integral_dive(int_vars, &mut dive_nodes) {
                    return Ok(TheoryResult::Sat);
                }
            }
            // The branch REQUEST's node budget: with the channel ARMED the
            // request fires after a SHORT walk (Z3's shape –
            // `branch_infeasible_int_var` internalizes one case-split
            // lemma per fractional vertex and returns to CDCL; the case
            // exploration belongs to CDCL, not to an internal tree).  The
            // measured ray-walk class (the residual `i202`/`i445` members:
            // branch bounds advancing +1/+3 per node along an LP ray,
            // 4,000-deep linear trees, the node budget burned every CDCL
            // round) makes the long walk strictly worse: requesting early
            // is −53% median corpus cost (10 seeds × 600: 77.5s → 36.7s
            // per seed, timeouts 39 → 15) and recovers the ray members the
            // walk never closes.  With the channel OFF (the
            // `NIXIE_LIA_BRANCH_LEMMA=0` opt-out) the request does
            // nothing, so the budget stays at the full walk – the opt-out
            // must keep the unarmed search's strength.
            let node_budget = if self.lia_branch_channel_on() {
                Self::LIA_REQUEST_NODES
            } else {
                Self::LIA_MAX_NODES
            };
            if stack.len() > Self::LIA_MAX_DEPTH || *nodes > node_budget {
                // Item 96's ray class: the internal walk cannot close this
                // search (measured budget-immune).  Hand the fractional
                // variable to the CDCL-visible branch channel – a REQUEST,
                // not a constraint; the verdict is still `Unknown` for
                // THIS check either way.
                self.note_lia_branch_request(int_vars);
                for _ in 0..stack.len() {
                    self.simplex.pop();
                }
                return Ok(TheoryResult::Unknown);
            }
            *nodes += 1;
            let mut dead_leaf = false;
            let (var, floor_v, ceil_v) = match self.find_fractional_int_var(int_vars) {
                Some(FracVar::Branch { var, floor, ceil }) => (var, floor, ceil),
                Some(FracVar::Underivable) => {
                    // An integer variable with no honest value AND no exact
                    // floor/ceil (a wide-basic whose row cannot even be
                    // evaluated exactly – a stale reference): no sound
                    // acceptance and no sound branch exist – the search
                    // declines honestly rather than snapshot a fabricated
                    // value.
                    for _ in 0..stack.len() {
                        self.simplex.pop();
                    }
                    return Ok(TheoryResult::Unknown);
                }
                None => {
                    // A fully integral candidate – see the dive's base case
                    // for why a fresh feasibility pass is required before a
                    // snapshot is trusted: sibling pops leave the flag down,
                    // and `state_feasible`'s re-derivation (a bound-snap
                    // `crash_basis`, a CRUDE point – not the search's
                    // feasible vertex) can land outside the windows even
                    // though the LP this node branched into was feasible.
                    // The old code read that crude point's violation as
                    // "infeasible leaf" and unwound the WHOLE search to
                    // `Unknown`; the honest reading is "the leaf needs a
                    // repair": re-solve (the repair from the crude point
                    // converges when the node's LP is feasible), and treat a
                    // refutation as a DEAD BRANCH – the backtrack loop then
                    // tries the siblings, and an all-dead tree is `Unsat`
                    // (the `11·xi = 7` gap class: three-disjunct div/mod
                    // unsat-side members answered `unknown` here).
                    match self.simplex.check() {
                        Ok(()) if !self.simplex.resource_limit_reached() => {
                            // RE-SCAN INTEGRality AT THE RE-SOLVED VERTEX.
                            // `check()` is a full `make_feasible` solve:
                            // repairing the crude point re-optimizes the LP
                            // onto a possibly DIFFERENT vertex than the one
                            // `find_fractional_int_var` scanned.  Accepting
                            // on feasibility alone certified the crude
                            // point's integrality, not the snapshot's –
                            // the wide-constant mod false-`sat` (2026-09-19,
                            // mixed fuzz 20262113 instance 41: with
                            // `mod(−2y + 2^62, 4) > 2` committed, the re-solve
                            // left `q = (2^62−1)/4` at the accepted vertex
                            // while the scan had seen it integral).  The
                            // same re-scan-after-check discipline
                            // `try_eq_incumbent` already applies.  A newly
                            // fractional vertex branches HERE (the loop
                            // continues with it); a newly underivable one
                            // declines; only a still-integral vertex is a
                            // model.
                            match self.find_fractional_int_var(int_vars) {
                                Some(FracVar::Branch { var, floor, ceil }) => (var, floor, ceil),
                                Some(FracVar::Underivable) => {
                                    for _ in 0..stack.len() {
                                        self.simplex.pop();
                                    }
                                    return Ok(TheoryResult::Unknown);
                                }
                                None => {
                                    self.snapshot_lia_model(int_vars);
                                    for _ in 0..stack.len() {
                                        self.simplex.pop();
                                    }
                                    return Ok(TheoryResult::Sat);
                                }
                            }
                        }
                        Ok(()) => {
                            // Pivot budget: honest Unknown, never a Sat.
                            for _ in 0..stack.len() {
                                self.simplex.pop();
                            }
                            return Ok(TheoryResult::Unknown);
                        }
                        Err(reasons) => {
                            // Genuinely dead leaf: fall into the unwind
                            // loop (it pops this node's scope and tries the
                            // ancestors' siblings; an exhausted tree
                            // answers Unsat).  Its reasons join the
                            // collection like every other conflict's – the
                            // tree's core is the union of its dead leaves,
                            // and this leaf's atoms are part of it.
                            self.note_bnb_conflict_reasons(&reasons);
                            dead_leaf = true;
                            (
                                0,
                                num_rational::BigRational::from_integer(num_bigint::BigInt::from(
                                    0,
                                )),
                                num_rational::BigRational::from_integer(num_bigint::BigInt::from(
                                    0,
                                )),
                            )
                        }
                    }
                }
            };
            if dead_leaf {
                // The leaf took no branches: deliver the all-dead outcome
                // for THIS subtree straight to the unwind loop (identical
                // to both branches having been tried and refuted).
                let mut outcome = TheoryResult::Unsat(self.bnb_unsat_core());
                loop {
                    let Some(mut frame) = stack.pop() else {
                        return Ok(outcome);
                    };
                    self.simplex.pop();
                    frame.saw_unknown |= matches!(outcome, TheoryResult::Unknown);
                    if !frame.up_done {
                        let ceil_v = frame.ceil.clone();
                        let mut saw = frame.saw_unknown;
                        if take_branch(self, frame.var, ceil_v, false, &mut saw) {
                            frame.up_done = true;
                            frame.saw_unknown = saw;
                            stack.push(frame);
                            break;
                        }
                        frame.saw_unknown = saw;
                    }
                    outcome = if frame.saw_unknown {
                        TheoryResult::Unknown
                    } else {
                        TheoryResult::Unsat(self.bnb_unsat_core())
                    };
                }
                continue;
            }
            let mut saw_unknown = false;

            // Branch down: var <= floor(value).
            if take_branch(self, var, floor_v, true, &mut saw_unknown) {
                stack.push(Node {
                    var,
                    ceil: ceil_v,
                    up_done: false,
                    saw_unknown,
                });
                continue; // descend into the down subtree
            }
            // Branch up: var >= ceil(value).
            if take_branch(self, var, ceil_v.clone(), false, &mut saw_unknown) {
                stack.push(Node {
                    var,
                    ceil: ceil_v,
                    up_done: true,
                    saw_unknown,
                });
                continue; // descend into the up subtree
            }
            // Both branches concluded at this node without descending.
            let mut outcome = if saw_unknown {
                TheoryResult::Unknown
            } else {
                TheoryResult::Unsat(self.bnb_unsat_core())
            };

            // ======== deliver `outcome` up through the ancestor frames ========
            loop {
                let Some(mut frame) = stack.pop() else {
                    return Ok(outcome); // root concluded
                };
                // The scope of the branch this subtree ran under.
                self.simplex.pop();
                frame.saw_unknown |= matches!(outcome, TheoryResult::Unknown);
                if !frame.up_done {
                    // Try this node's up branch.  Its down-branch scope was
                    // just popped, so the LP state is the node's own again.
                    // The branch bound is the EXACT ceil captured when the
                    // node was created (re-reading `value(var)` here would
                    // consult the raw assignment entry, which for a
                    // wide-basic variable is only its exact value while
                    // that value narrows – a fabricated re-read otherwise).
                    let ceil_v = frame.ceil.clone();
                    let mut saw = frame.saw_unknown;
                    if take_branch(self, frame.var, ceil_v, false, &mut saw) {
                        frame.up_done = true;
                        frame.saw_unknown = saw;
                        stack.push(frame);
                        break; // descend into the up subtree (node body next)
                    }
                    frame.saw_unknown = saw;
                }
                outcome = if frame.saw_unknown {
                    TheoryResult::Unknown
                } else {
                    TheoryResult::Unsat(self.bnb_unsat_core())
                };
                // Continue delivering this frame's outcome to ITS parent.
            }
        }
    }
}

/// The leaf value of an `Int` variable at the NARROW point `r + δ·d`, in
/// `i64` arithmetic: [`ArithSolver::snapshot_lia_model`]'s rounding – an
/// integral `r` shifts by the infinitesimal's sign (`r ± 1`), a fractional
/// `r` takes `ceil` under a positive infinitesimal and `floor` under a
/// negative one, with none `r` itself – when the result fits.  `None` when
/// the point is fractional with no infinitesimal (unresolved: nothing
/// publishes) or a shift leaves `i64` (the exact path publishes the wide
/// value); the caller cannot tell the two apart and must not: both take
/// the exact path, which publishes the same value or declines.  Correct
/// for an unreduced or sign-unnormalized `Ratio` too: the test is the
/// remainder, not the denominator.
pub(super) fn narrow_leaf_integer(real: &Rational64, delta: &Rational64) -> Option<i64> {
    let (mut n, mut d) = (*real.numer(), *real.denom());
    if d < 0 {
        n = n.checked_neg()?;
        d = d.checked_neg()?;
    }
    let q = n.checked_div(d)?;
    let fractional = n.checked_rem(d)? != 0;
    if delta.is_positive() {
        return Some(if fractional && n < 0 {
            q
        } else {
            q.checked_add(1)?
        });
    }
    if delta.is_negative() {
        return Some(if fractional && n > 0 {
            q
        } else {
            q.checked_sub(1)?
        });
    }
    if fractional { None } else { Some(q) }
}

/// The branch bounds of the NARROW point `r + δ·d` – `floor_ceil_big` in
/// `i64`: `Some(None)` for a RESOLVED variable (an integral `r`, no
/// infinitesimal: nothing to branch on), `Some(Some((floor, ceil)))` for a
/// fractional one (the bounds are integral and differ: a fractional `r`
/// floors below its ceiling, an integral one shifts one of them by the
/// infinitesimal's sign), `None` when the arithmetic leaves `i64` – the
/// caller takes the exact read, which decides the same way.
pub(super) fn narrow_floor_ceil(
    real: &Rational64,
    delta: &Rational64,
) -> Option<Option<(i64, i64)>> {
    let (mut n, mut d) = (*real.numer(), *real.denom());
    if d < 0 {
        n = n.checked_neg()?;
        d = d.checked_neg()?;
    }
    let q = n.checked_div(d)?;
    if n.checked_rem(d)? != 0 {
        if n < 0 {
            return Some(Some((q.checked_sub(1)?, q)));
        }
        return Some(Some((q, q.checked_add(1)?)));
    }
    if delta.is_positive() {
        Some(Some((q, q.checked_add(1)?)))
    } else if delta.is_negative() {
        Some(Some((q.checked_sub(1)?, q)))
    } else {
        Some(None)
    }
}

/// A narrow rational as a `BigRational` in lowest terms, without the
/// `BigInt` gcd `BigRational::new` runs: the gcd is taken in `u64` and the
/// result built raw.  A negative denominator (a `new_raw` site's
/// unnormalized form) is normalized on the way.
pub(super) fn big_from_narrow(r: &Rational64) -> num_rational::BigRational {
    use num_integer::Integer as _;
    let (n, d) = (*r.numer(), *r.denom());
    let negative = (n < 0) != (d < 0);
    let (gn, gd) = (n.unsigned_abs(), d.unsigned_abs());
    let g = gn.gcd(&gd).max(1);
    let numer = num_bigint::BigInt::from(gn / g);
    num_rational::BigRational::new_raw(
        if negative { -numer } else { numer },
        num_bigint::BigInt::from(gd / g),
    )
}
