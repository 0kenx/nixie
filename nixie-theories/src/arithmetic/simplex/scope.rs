//! `Simplex`: the scope half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

impl Simplex {
    /// Reset the solver
    pub fn reset(&mut self) {
        self.num_vars = 0;
        self.num_slack = 0;
        self.assignment.clear();
        self.lower.clear();
        self.upper.clear();
        self.tableau.clear();
        self.basic_list.clear();
        self.basic_pos.clear();
        self.wide_rows.clear();
        self.wide_points.clear();
        self.wide_pending = false;
        self.columns.clear();
        self.column_slots.clear();
        self.row_ids.clear();
        self.row_scope_trail.clear();
        self.row_scope_marks = vec![0];
        self.basic.clear();
        self.infeasible = None;
        self.propagated.clear();
        self.trail.clear();
        self.trail_limits.clear();
        self.trail_limits.push(0);
        self.resource_limit = false;
        self.assignment_current = true;
        self.bound_ver.clear();
        self.aprop_dirty_rows.clear();
        self.aprop_row_marked.clear();
        self.violation_marked.clear();
        self.violation_todo.clear();
        self.bound_check_marked.clear();
        self.bound_check_todo.clear();
        self.rows_ver = self.rows_ver.wrapping_add(1);
        self.cross_ver = self.cross_ver.wrapping_add(1);
        self.s6_mark.clear();
        self.s6_all = true;
        self.s6_last_globals = None;
        self.s6_any_marked = false;
    }

    /// Current decision-level depth of the bound trail (number of live push
    /// scopes); `0` at the assertion/base level.
    #[must_use]
    pub fn scope_depth(&self) -> usize {
        self.trail_limits.len().saturating_sub(1)
    }

    /// Pop the bound trail back to the assertion/base level (scope 0),
    /// discarding every decision-level bound.  Used by optimisation queries
    /// that must range over the *asserted* constraints alone (see
    /// `ArithSolver::lp_int_bounds`).
    pub fn pop_to_base(&mut self) {
        while self.scope_depth() > 0 {
            self.pop();
        }
    }

    /// Push a new decision level
    pub fn push(&mut self) {
        self.trail_limits.push(self.trail.len());
    }

    /// Pop to previous decision level.
    ///
    /// With search-global rows/variables (see `register_var`/`new_slack`),
    /// a pop only has to replay the BOUND undo trail: rows constrain
    /// nothing without their bounds, the basis is free to remain pivoted
    /// (any basis spanning the row space is valid), and the assignment is
    /// conservatively marked stale (`assignment_current = false`) so the
    /// next `check` re-derives it via `crash_basis`.  This is the
    /// Dutertre–de Moura backtracking contract: bounds are the only
    /// backtrackable state.
    pub fn pop(&mut self) {
        // A pending crossing was recorded under the scope being popped: its
        // asserting literals are gone, so blaming them in a later probe would
        // cite literals the SAT core no longer holds assigned.
        if self.pending_crossing.take().is_some() {
            // Consumption-equivalent: re-arm the derivation (see
            // `bound_crossing_conflict`).
            self.cross_ver = self.cross_ver.wrapping_add(1);
        }
        // Dutertre–de-Moura backtracking contract: ONLY bounds are
        // backtrackable.  Rows are permanent, content-addressed definitions
        // (`intern_row_cached`) – a row without bounds constrains nothing, so
        // its bounds dying at this pop fully retracts the scope's
        // assertions.  The basis is free to stay pivoted (any basis spanning
        // the row space is valid).
        //
        // The assignment is NOT restored either: every assignment mutation
        // (bound snaps in `on_nonbasic_bound_change`, pivot re-derivations)
        // maintains the invariant "nonbasics inside their bound window,
        // basics equal to their row over the current nonbasics", and a pop
        // only ever RELAXES bounds (assertions tighten monotonically within
        // a scope), so the invariant survives the pop untouched.  This used
        // to snapshot+restore the whole tableau, `basic` flags, `columns`
        // and the assignment vector per scope – O(tableau) clones that also
        // shared every column `Arc`, turning each in-scope column edit into
        // a full column clone (`Arc::make_mut`), which dominated once the
        // tableau persisted across the search (see the restart-resync note
        // in `TheoryManager::on_backtrack` and
        // agent/memory/studies/2026-09-10-per-final-check-resync.md).  The
        // incremental-vs-replay differential fuzzers guard the contract.
        if let Some(limit) = self.trail_limits.pop() {
            let mut restored: SmallVec<[VarId; 4]> = SmallVec::new();
            while self.trail.len() > limit {
                if let Some(undo) = self.trail.pop() {
                    let var = match undo {
                        BoundUndo::LowerWasNone(var) => {
                            self.lower[var as usize] = None;
                            var
                        }
                        BoundUndo::LowerWasSome(var, old) => {
                            self.lower[var as usize] = Some(old);
                            var
                        }
                        BoundUndo::UpperWasNone(var) => {
                            self.upper[var as usize] = None;
                            var
                        }
                        BoundUndo::UpperWasSome(var, old) => {
                            self.upper[var as usize] = Some(old);
                            var
                        }
                    };
                    // Restoring a bound changes the derivation inputs:
                    // bump the variable's bound version (the incremental
                    // skip in `propagate_bounds_in` must not survive a pop).
                    let vi = var as usize;
                    if vi >= self.bound_ver.len() {
                        self.bound_ver.resize(vi + 1, 0);
                    }
                    self.bound_ver[vi] = self.bound_ver[vi].wrapping_add(1);
                    self.s6_mark_rows_of(var);
                    // A restored bound is weaker than the one it replaces:
                    // it can neither violate a basic variable nor cross the
                    // other bound, so the todos take no mark from a pop.
                    if restored.last() != Some(&var) {
                        restored.push(var);
                    }
                }
            }
            // Note on the assignment vector: no wholesale restore – but a
            // NON-BASIC can be left outside its restored window.  The old
            // argument ("a non-basic only ever moves by a snap into the
            // then-current window, and pops only relax") misses one shape:
            // a scoped probe may tighten a bound PAST the opposite one (a
            // crossed window is the probe's infeasibility signal), and the
            // snap-into-window then parks the variable at a point only the
            // TIGHTENED side justified; restoring that side widens the
            // window away from the point (the NLA interval probes build
            // exactly this shape – found by the strengthened definitional
            // invariant).  Re-snap every non-basic the undo left outside
            // its window (an empty window parks at the lower – `check`'s
            // crossing scan reports it); each snap moves a non-basic, so
            // its dependents go stale with it (one flag for the full
            // re-derivation – no flag when nothing moved, keeping the
            // incremental maintenance for the common relax-only pop).
            let mut moved = false;
            for &var in &restored {
                let idx = var as usize;
                if idx >= self.assignment.len() || self.is_basic(idx) {
                    continue;
                }
                let val = self.assignment[idx];
                let lo = self.lower[idx].as_ref().map(|b| b.value.clone());
                let hi = self.upper[idx].as_ref().map(|b| b.value.clone());
                let snapped = if lo
                    .as_ref()
                    .is_some_and(|b| b.cmp_narrow(&val) == core::cmp::Ordering::Greater)
                {
                    lo
                } else if hi
                    .as_ref()
                    .is_some_and(|b| b.cmp_narrow(&val) == core::cmp::Ordering::Less)
                {
                    hi
                } else {
                    continue;
                };
                if let Some(v) = snapped {
                    // A WIDE target lands in the exact point store (the
                    // staleness flag below already covers the moved set).
                    self.snap_point_to(idx, &v);
                    moved = true;
                }
            }
            if moved {
                self.assignment_current = false;
            }
            self.infeasible = None;
        }
    }

    /// Get the current decision level
    #[must_use]
    /// TEMP debug invariant check: every basic variable's assignment equals
    /// its row evaluated over the current nonbasic assignments, and every
    /// nonbasic sits inside its bound window.  Returns the first violation.
    /// Compiled wherever a caller is: the `std` diagnostic in
    /// `ArithSolver::snapshot_lia_model` (`NIXIE_INV_TRACE`) or the
    /// `debug_assertions` gate of [`Simplex::check`].
    #[cfg(any(feature = "std", debug_assertions))]
    pub fn debug_verify_invariant(&self) -> Option<String> {
        for i in 0..self.assignment.len() {
            // WIDE basics are certified against their EXACT row evaluation
            // in the wide loop below: an unrepresentable exact value leaves
            // the stored entry stale BY DESIGN (`wide_pending`'s contract –
            // the convergence classification certifies the exact value), so
            // the entry is not a sound witness here.
            if self.wide_rows.contains_key(&(i as VarId)) {
                continue;
            }
            let lb = self
                .lower
                .get(i)
                .and_then(|b| b.as_ref().map(|x| x.value.clone()));
            let ub = self
                .upper
                .get(i)
                .and_then(|b| b.as_ref().map(|x| x.value.clone()));
            // A WIDE POINT's narrow entry is stale BY DESIGN (the exact
            // value lives in the point store) – the window check runs on
            // the EXACT value, like the wide-basic loop below.
            if let Some(w) = self.wide_points.get(&(i as VarId)) {
                if let Some(lo) = &lb
                    && lo.cmp_value(&BoundValue::Wide(Arc::new(w.clone())))
                        == core::cmp::Ordering::Greater
                {
                    return Some(format!(
                        "var {i} (wide point) = ({:?}, {:?}) below lower {:?}",
                        w.real, w.delta, lo
                    ));
                }
                if let Some(hi) = &ub
                    && hi.cmp_value(&BoundValue::Wide(Arc::new(w.clone())))
                        == core::cmp::Ordering::Less
                {
                    return Some(format!(
                        "var {i} (wide point) = ({:?}, {:?}) above upper {:?}",
                        w.real, w.delta, hi
                    ));
                }
                continue;
            }
            let val = self.assignment[i];
            if let Some(lo) = lb
                && lo.cmp_narrow(&val) == core::cmp::Ordering::Greater
            {
                let (reason, aux) = match &self.lower[i] {
                    Some(b) => (b.reason, b.aux_reasons.clone()),
                    None => (0, smallvec::SmallVec::new()),
                };
                return Some(format!(
                    "var {i} (basic={}) = {val:?} below lower {lo:?} (reason {reason}, aux {aux:?})",
                    i < self.basic.len() && self.basic[i]
                ));
            }
            if let Some(hi) = ub
                && hi.cmp_narrow(&val) == core::cmp::Ordering::Less
            {
                return Some(format!(
                    "var {i} (basic={}, has_row={}) = {val:?} above upper {hi:?}",
                    i < self.basic.len() && self.basic[i],
                    self.tableau.contains_key(&(i as VarId))
                ));
            }
        }
        for b in self.tableau.keys() {
            // CHECKED evaluation: the invariant runs on wide trajectories
            // whose row products legitimately leave `i64` width – an
            // overflowing row is unverifiable cheaply here, not a panic
            // (the pre-existing inline `+=`/`*` aborted the debug build).
            let row_v = self.row_lin_view(*b)?;
            let eval = self.eval_expr(row_v.as_ref());
            for (t, _) in row_v.terms.iter() {
                let ti = *t as usize;
                if ti >= self.assignment.len() {
                    return Some(format!("row of {b:?} references unassigned var {t:?}"));
                }
                // The definitional-equation invariant: every row references
                // only NONBASIC variables.  A basic in a row's terms would
                // make the one-level substitutions (`intern_row`'s exact
                // path, the pivot machinery's "rows reference only
                // nonbasics" contract) unsound – the property the whole
                // core-completeness argument rests on.
                if self.tableau.contains_key(t) || self.wide_rows.contains_key(t) {
                    return Some(format!(
                        "row of {b:?} references BASIC var {t:?} (definitional invariant broken)"
                    ));
                }
            }
            let bi = *b as usize;
            if bi < self.assignment.len()
                && let Some(eval) = eval
                && self.assignment[bi] != eval
            {
                return Some(format!(
                    "basic {b:?}: assignment {:?} != row eval {eval:?}",
                    self.assignment[bi]
                ));
            }
        }
        for (b, wexpr) in self.wide_rows.iter() {
            for (t, _) in &wexpr.terms {
                if self.tableau.contains_key(t) || self.wide_rows.contains_key(t) {
                    return Some(format!(
                        "wide row of {b:?} references BASIC var {t:?} (definitional invariant broken)"
                    ));
                }
            }
            let bi = *b as usize;
            if bi >= self.assignment.len() {
                continue;
            }
            if let Some(eval) = self.eval_big_expr(wexpr)
                && self.assignment[bi] != eval
            {
                return Some(format!(
                    "wide basic {b:?}: assignment {:?} != exact row eval {eval:?}",
                    self.assignment[bi]
                ));
            }
            // Bounds checks for a WIDE basic read the EXACT row evaluation.
            if let Some((real, delta)) = self.eval_big_raw(wexpr) {
                let lex = |bnd: &BoundValue| match real.cmp(&bnd.real_big()) {
                    core::cmp::Ordering::Equal => delta.cmp(&bnd.delta_big()),
                    ord => ord,
                };
                if let Some(lo) = self.lower.get(bi).and_then(|o| o.as_ref())
                    && lex(&lo.value) == core::cmp::Ordering::Less
                {
                    return Some(format!(
                        "wide basic {b:?}: exact value ({real:?}, {delta:?}) below lower {:?}",
                        lo.value
                    ));
                }
                if let Some(hi) = self.upper.get(bi).and_then(|o| o.as_ref())
                    && lex(&hi.value) == core::cmp::Ordering::Greater
                {
                    return Some(format!(
                        "wide basic {b:?}: exact value ({real:?}, {delta:?}) above upper {:?}",
                        hi.value
                    ));
                }
            }
        }
        None
    }

    /// Get the current decision level
    pub fn decision_level(&self) -> usize {
        self.trail_limits.len().saturating_sub(1)
    }
}
