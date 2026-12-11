//! The violation and bound-conflict todos.
//!
//! `check()` used to scan every variable's bounds against each other and
//! every basic variable's assignment against its bounds after every
//! assertion – O(rows) per check, O(n²) over a goal of n arithmetic
//! assertions that makes no conflict (19.8 M row visits, a third of the
//! 2 560-point goal of issue #126).  A violation can only appear where
//! something moved since the last check: a basic variable's assignment
//! (written through [`Simplex::set_assignment`]), a bound (`note_bound_change`,
//! and a pop's restorations), or the basis (`basic_list_insert`); a bound
//! conflict (`lower > upper`) only where a bound moved.  Those sites mark
//! the variable – and, for a non-basic variable, the basic variables of its
//! column, whose assignments follow it – and the checks visit the marked
//! ones.  Both selections are those of the full scans (the smallest
//! violating variable id, the first bound conflict in id order), checked
//! against the scans in debug builds.

use super::*;

impl Simplex {
    /// An assignment written: a basic variable's may now violate a bound.
    /// A rewrite of the value already there marks nothing – `crash_basis`
    /// and `update_assignment` rewrite every basic variable's assignment
    /// after a pivot that deferred its recompute, and the unchanged ones
    /// need no look.
    #[inline]
    pub(crate) fn set_assignment(&mut self, idx: usize, value: DeltaRational) {
        if !self.is_basic(idx) {
            self.assignment[idx] = value;
            return;
        }
        if self.assignment[idx] == value {
            return;
        }
        self.assignment[idx] = value;
        self.mark_violation(idx as VarId);
    }

    #[inline]
    pub(crate) fn mark_violation(&mut self, var: VarId) {
        Self::push_mark(&mut self.violation_marked, &mut self.violation_todo, var);
    }

    #[inline]
    fn push_mark(marked: &mut Vec<bool>, todo: &mut Vec<VarId>, var: VarId) {
        let i = var as usize;
        if i >= marked.len() {
            marked.resize(i + 1, false);
        }
        if !marked[i] {
            marked[i] = true;
            todo.push(var);
        }
    }

    /// A variable's bound moved: its own row, when it is basic.  A
    /// non-basic variable's dependents need no mark here – when its bound
    /// moves it is snapped to it and their assignments are rewritten
    /// through `set_assignment` (`on_nonbasic_bound_change`), or the
    /// recompute is deferred to `crash_basis`, which rewrites them the
    /// same way – and a rewrite that changes nothing marks nothing.
    pub(crate) fn mark_violation_rows_of(&mut self, var: VarId) {
        if self.tableau.contains_key(&var) {
            self.mark_violation(var);
        }
    }

    /// Every basic variable: after an assignment restored wholesale.
    pub(crate) fn mark_all_basic_violations(&mut self) {
        for var in self.basic_list.clone() {
            self.mark_violation(var);
        }
    }

    #[inline]
    pub(crate) fn mark_bound_check(&mut self, var: VarId) {
        let i = var as usize;
        if i >= self.bound_check_marked.len() {
            self.bound_check_marked.resize(i + 1, false);
        }
        if !self.bound_check_marked[i] {
            self.bound_check_marked[i] = true;
            self.bound_check_todo.push(var);
        }
    }

    /// The smallest marked basic variable whose assignment violates one of
    /// its bounds, with that bound.  Every entry is visited: those within
    /// their bounds are unmarked, those still violating stay marked – the
    /// caller repairs one per call (its assignment or basis moves, and it
    /// is marked again) or declines (a row with no entering column: the
    /// conflict is reported and the state stays infeasible until a pop; the
    /// next scan must still find every one of them).
    pub(crate) fn find_violating(&mut self) -> Option<(VarId, Bound)> {
        // In place: the entries still violating are compacted to the front
        // and stay marked, the rest are spent.  No allocation per call.
        let mut keep = 0;
        let mut winner: Option<(VarId, bool)> = None;
        for at in 0..self.violation_todo.len() {
            let var = self.violation_todo[at];
            self.violation_marked[var as usize] = false;
            if !self.tableau.contains_key(&var) {
                continue;
            }
            let idx = var as usize;
            let val = &self.assignment[idx];
            let side = if let Some(lo) = &self.lower[idx]
                && lo.value.cmp_narrow(val) == core::cmp::Ordering::Greater
            {
                true
            } else if let Some(hi) = &self.upper[idx]
                && hi.value.cmp_narrow(val) == core::cmp::Ordering::Less
            {
                false
            } else {
                continue;
            };
            // Still violating: stays marked until a visit finds it within
            // bounds (its repair moves its assignment or basis, and marks
            // it again; a repair declined leaves it for the next scan).
            self.violation_todo[keep] = var;
            keep += 1;
            self.violation_marked[idx] = true;
            if winner.as_ref().is_none_or(|(v, _)| var < *v) {
                winner = Some((var, side));
            }
        }
        self.violation_todo.truncate(keep);
        #[cfg(debug_assertions)]
        self.debug_check_violating_choice(winner.map(|(var, _)| var));
        let (var, is_lower) = winner?;
        let bound = if is_lower {
            self.lower[var as usize].as_ref()
        } else {
            self.upper[var as usize].as_ref()
        };
        bound.map(|b| (var, b.clone()))
    }

    /// The full scan the todo replaces: every basic variable, the smallest
    /// violating id.  Kept for `state_feasible` and for the debug check.
    pub(crate) fn find_violating_full(&mut self) -> Option<(VarId, bool)> {
        if self.basic_list.len() != self.tableau.len() {
            self.basic_list_rebuild();
        }
        let mut winner: Option<(VarId, bool)> = None;
        for &var in &self.basic_list {
            let idx = var as usize;
            let val = &self.assignment[idx];
            let side = if let Some(lo) = &self.lower[idx]
                && lo.value.cmp_narrow(val) == core::cmp::Ordering::Greater
            {
                true
            } else if let Some(hi) = &self.upper[idx]
                && hi.value.cmp_narrow(val) == core::cmp::Ordering::Less
            {
                false
            } else {
                continue;
            };
            if winner.as_ref().is_none_or(|(v, _)| var < *v) {
                winner = Some((var, side));
            }
        }
        winner
    }

    #[cfg(debug_assertions)]
    fn column_of_len(&self, var: VarId) -> usize {
        self.columns.get(&var).map_or(0, |c| c.len())
    }

    /// In debug builds, the todo's choice is the full scan's: a violation
    /// outside the todo means a site that moves an assignment or a bound
    /// without marking, and a `sat` on an infeasible tableau.
    #[cfg(debug_assertions)]
    fn debug_check_violating_choice(&mut self, chosen: Option<VarId>) {
        let full = self.find_violating_full();
        let same = match (chosen, full) {
            (None, None) => true,
            (Some(a), Some((b, _))) => a == b,
            _ => false,
        };
        if !same {
            let describe = |var: VarId| {
                let idx = var as usize;
                (
                    var,
                    self.is_basic(idx),
                    self.assignment.get(idx).cloned(),
                    self.lower
                        .get(idx)
                        .and_then(|b| b.as_ref().map(|b| b.value.clone())),
                    self.upper
                        .get(idx)
                        .and_then(|b| b.as_ref().map(|b| b.value.clone())),
                )
            };
            let missed = full.map(|(v, _)| {
                (
                    v,
                    self.violation_marked.get(v as usize).copied(),
                    self.column_of_len(v),
                    self.lower
                        .get(v as usize)
                        .and_then(|b| b.as_ref().map(|b| (b.value.clone(), b.reason))),
                )
            });
            panic!(
                "violation todo missed a violation: the todo chose {:?}, the full scan found {:?}; missed (var, marked, column_len, bound) = {:?}; basic_list={:?} tableau_len={} todo_len={}",
                chosen.map(describe),
                full.map(|(v, _)| describe(v)),
                missed,
                self.basic_list,
                self.tableau.len(),
                self.violation_todo.len(),
            );
        }
    }

    /// The first bound conflict (`lower > upper`) among the variables whose
    /// bounds moved since the last look, in id order.  Every entry is
    /// visited: those without a conflict are unmarked, those still in
    /// conflict stay marked until a later look finds them resolved.
    pub(crate) fn bound_conflict_among_marked(&mut self) -> Option<Vec<u32>> {
        let mut winner: Option<(VarId, Vec<u32>)> = None;
        let mut keep = 0;
        for at in 0..self.bound_check_todo.len() {
            let var = self.bound_check_todo[at];
            self.bound_check_marked[var as usize] = false;
            let idx = var as usize;
            let (Some(lo), Some(hi)) = (
                self.lower.get(idx).and_then(|b| b.as_ref()),
                self.upper.get(idx).and_then(|b| b.as_ref()),
            ) else {
                continue;
            };
            if lo.value.cmp_value(&hi.value) != core::cmp::Ordering::Greater {
                continue;
            }
            self.bound_check_todo[keep] = var;
            keep += 1;
            self.bound_check_marked[idx] = true;
            if winner.as_ref().is_none_or(|(v, _)| var < *v) {
                let mut conflict: Vec<u32> = Vec::new();
                for r in lo.all_reasons().chain(hi.all_reasons()) {
                    if !conflict.contains(&r) {
                        conflict.push(r);
                    }
                }
                winner = Some((var, conflict));
            }
        }
        self.bound_check_todo.truncate(keep);
        #[cfg(debug_assertions)]
        if let Some((var, _)) = &winner {
            self.debug_check_bound_conflict_choice(*var);
        }
        winner.map(|(_, conflict)| conflict)
    }

    /// In debug builds, no variable outside the marked ones has
    /// `lower > upper` either (the first conflict in id order is the one
    /// the full scan would return).
    #[cfg(debug_assertions)]
    fn debug_check_bound_conflict_choice(&self, chosen: VarId) {
        for i in 0..self.assignment.len() {
            if let (Some(lo), Some(hi)) = (&self.lower[i], &self.upper[i])
                && lo.value.cmp_value(&hi.value) == core::cmp::Ordering::Greater
                && (i as VarId) < chosen
            {
                panic!(
                    "bound-conflict todo missed variable {i}: lower > upper before the chosen {chosen}"
                );
            }
        }
    }
}
