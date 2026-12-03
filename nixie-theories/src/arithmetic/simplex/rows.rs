//! `Simplex`: the rows half of the implementation, split out of the parent
//! module so that file holds the struct, the configuration and construction only
//! (issue #64).

use super::*;

/// From these lengths on (the row, and the entering row whose terms arrive
/// one at a time), a substitution indexes the destination row instead of
/// scanning it for every arriving term.  The scan costs the product of the
/// two lengths and the index its sum, so a short entering row is served
/// faster by the scan: at an entering row of one to three terms the index
/// was pure overhead (a QF_ANIA probe cell grew 1.5×).
const INDEXED_ROW: usize = 16;
const INDEXED_ENTERING_ROW: usize = 8;

impl Simplex {
    /// Record that `row`'s tableau row now references `var`.
    ///
    /// Column lists are `Arc`-shared with scope snapshots (copy-on-write):
    /// an edit clones exactly the one list it touches, so the snapshot a
    /// Unchecked variants for call sites that PROVE membership (or its
    /// absence) from the column-exactness invariant: the position scan is
    /// replaced by the `column_slots` back-pointer (Z3 `static_matrix`
    /// discipline – see that field's doc).  The slot is verified against
    /// the vector before use; any disagreement falls back to the
    /// authoritative scan, and the one entry `swap_remove` displaces gets
    /// its slot fixed up.  The resulting vector is identical to the
    /// scan-based removal, so every column iteration order is unchanged.
    pub(crate) fn column_drop_known(&mut self, var: VarId, row: VarId) {
        let slot = self.column_slots.remove(&(var, row));
        // The slot fixup for the displaced entry (computed under the
        // `columns` borrow, applied after it ends).
        let mut fixup: Option<((VarId, VarId), u32)> = None;
        if let Some(col_arc) = self.columns.get_mut(&var) {
            let col = Arc::make_mut(col_arc);
            let trusted = slot.is_some_and(|s| {
                let p = s as usize;
                p < col.len() && col[p] == row
            });
            let pos = if trusted {
                slot.map_or(0, |s| s as usize)
            } else {
                // Slot absent (row not present – the common proven-absent
                // case) or desynced: the scan is the authority.  A desync
                // is impossible by the maintenance discipline (every
                // mutation of `columns` records slots in lockstep); the
                // scan keeps a drop correct regardless.
                match col.iter().position(|&r| r == row) {
                    Some(p) => p,
                    None => {
                        // Row absent: restore any removed slot so a later
                        // drop of the same pair still finds nothing.
                        if let Some(s) = slot {
                            self.column_slots.insert((var, row), s);
                        }
                        return;
                    }
                }
            };
            let last = col.pop();
            if let Some(last) = last
                && pos < col.len()
            {
                col[pos] = last;
                if last == row {
                    // Defensive duplicate handling: exactness excludes
                    // duplicates, but if one ever slipped through, keep a
                    // slot for the REMAINING occurrence instead of losing
                    // it (losing it would make a later drop a silent no-op
                    // and leave a stale column entry).
                    fixup = Some(((var, row), pos as u32));
                } else {
                    fixup = Some(((var, last), pos as u32));
                }
            }
        }
        if let Some((key, s)) = fixup {
            self.column_slots.insert(key, s);
        }
    }

    pub(crate) fn column_push_known(&mut self, var: VarId, row: VarId) {
        // The new slot (computed under the `columns` borrow, recorded after
        // it ends).
        let mut slot: Option<u32> = None;
        if let Some(col_arc) = self.columns.get_mut(&var) {
            let col = Arc::make_mut(col_arc);
            debug_assert!(
                !col.contains(&row),
                "column exactness: {row} pushed twice into columns[{var}]"
            );
            col.push(row);
            slot = Some(col.len() as u32 - 1);
        }
        match slot {
            Some(s) => {
                self.column_slots.insert((var, row), s);
            }
            None => {
                self.columns
                    .insert(var, Arc::new(SmallVec::from_slice(&[row])));
                self.column_slots.insert((var, row), 0);
            }
        }
    }

    /// Whether `var` currently has a defining row (the tripwire's
    /// rowless-skip gate).
    pub fn has_defining_row(&self, var: VarId) -> bool {
        self.tableau.contains_key(&var) || self.wide_rows.contains_key(&var)
    }

    /// A basic's own row evaluated exactly over the current point (the
    /// leaf tripwire's discriminator: entry vs own-row vs key-form
    /// separates staleness from form corruption).
    pub fn row_eval_exact(&self, var: VarId) -> Option<num_rational::BigRational> {
        if let Some(w) = self.wide_rows.get(&var) {
            let (r, _d) = self.eval_big_raw(w)?;
            return Some(r);
        }
        let row = self.row_lin_view(var)?;
        let row = row.as_ref();
        let mut acc =
            num_rational::BigRational::from(num_bigint::BigInt::from(*row.constant.numer()))
                / num_bigint::BigInt::from(*row.constant.denom());
        for (v, c) in &row.terms {
            let p = self.point_value_exact(*v)?;
            acc += p.real
                * num_rational::BigRational::new(
                    num_bigint::BigInt::from(*c.numer()),
                    num_bigint::BigInt::from(*c.denom()),
                );
        }
        Some(acc)
    }

    /// A slack's narrow defining row (the atom-row canary).  A row still
    /// in its integer form is materialized for the caller (unmemoized –
    /// the canary path is cold).
    pub fn row_of(&self, slack: VarId) -> Option<Arc<LinExpr>> {
        Some(Arc::new(match self.tableau.get(&slack)? {
            TableRow::Lin(arc) | TableRow::LinNoInt(arc) => arc.as_ref().clone(),
            TableRow::Int(int_row) => materialize_lin(int_row),
        }))
    }

    /// A slack's wide defining row (the atom-row canary).
    pub fn wide_row_of(&self, slack: VarId) -> Option<BigLinExpr> {
        self.wide_rows.get(&slack).cloned()
    }

    /// Add a constraint: expr <= 0
    pub fn add_le(&mut self, expr: LinExpr, reason: u32) {
        // Content-addressed slack (`slack = expr`); the constraint is the
        // bound `slack <= 0`.
        let slack = self.intern_row_cached(&expr);
        self.set_upper(slack, Rational64::zero(), reason);
    }

    /// Add a constraint `expr <= 0` justified by a *set* of reasons (the
    /// antecedent atoms whose conjunction implies it – e.g. a Gomory cut
    /// derived from several asserted bounds).  Any conflict the constraint
    /// participates in explains back to the full set, never to just one.
    pub fn add_le_with_reasons(
        &mut self,
        expr: LinExpr,
        reasons: SmallVec<[u32; 4]>,
    ) -> Option<VarId> {
        if reasons.is_empty() {
            return None;
        }
        let slack = self.intern_row_cached(&expr);
        self.set_upper_delta(slack, DeltaRational::zero(), reasons);
        Some(slack)
    }

    /// [`Self::intern_row`] with content addressing: two calls with the same
    /// canonical linear form return the SAME slack.  See `row_ids`.
    pub(crate) fn intern_row_cached(&mut self, expr: &LinExpr) -> VarId {
        let mut key_terms: Vec<(VarId, Rational64)> = Vec::with_capacity(expr.terms.len());
        for &(var, coef) in &expr.terms {
            if coef.is_zero() {
                continue;
            }
            match key_terms.binary_search_by_key(&var, |(v, _)| *v) {
                Ok(i) => key_terms[i].1 += coef,
                Err(i) => key_terms.insert(i, (var, coef)),
            }
        }
        key_terms.retain(|(_, c)| !c.is_zero());
        let mut constant = expr.constant;
        // Canonical integer rescaling BEFORE the key, so two atoms that
        // differ only by a positive rational multiple (`2x+2y ≤ 4` and
        // `x+y ≤ 2`) content-address the SAME row – and so large-constant
        // assertions (all coefficients multiples of 10⁹, say) enter the
        // tableau as small integers instead of overflowing exact-rational
        // pivots (see `canonicalize_lin_form`).
        canonicalize_lin_form(&mut key_terms, &mut constant);
        let key = LinKey {
            terms: key_terms,
            constant,
        };
        if let Some(&slack) = self.row_ids.get(&key)
            && self.tableau.contains_key(&slack)
        {
            return slack;
        }
        let slack = self.intern_row(LinExpr {
            terms: key.terms.iter().copied().collect(),
            constant: key.constant,
        });
        self.row_ids.insert(key, slack);
        slack
    }

    /// Intern a slack variable whose tableau row defines it as exactly
    /// `expr` (i.e. a row `slack - expr = 0` in reduced form), with no
    /// constraint attached, and return its id.
    ///
    /// This is the Dutertre–de Moura / Z3 `lar_solver` constraint
    /// representation: one stable row per distinct linear form, and every
    /// assertion of an atom over that form – at any polarity, at any
    /// decision level, however often the SAT core re-sends it – is just a
    /// *bound update* on the shared slack (O(1), trailed, popped with the
    /// scope that set it).  The pre-existing alternative (a fresh
    /// slack+row per assertion event) made the tableau grow with the number
    /// of literal assignments rather than with the number of distinct
    /// constraints: QF_AUFLIA/swap pushed it past 100k rows for a problem
    /// with ~90 atoms.
    ///
    /// Basic variables are substituted out so the new row references only
    /// non-basic variables, and the slack's assignment is computed
    /// incrementally from its row (Dutertre–de-Ma) instead of forcing the
    /// next `check()` into a full `crash_basis` re-derivation.
    pub fn intern_row(&mut self, expr: LinExpr) -> VarId {
        self.intern_row_reported(expr).0
    }

    /// [`Self::intern_row`] reporting HOW the interned row's slack relates
    /// to the requested form – the datum every integrality-sensitive caller
    /// needs (see [`RowInternMode`]).
    pub(crate) fn intern_row_reported(&mut self, mut expr: LinExpr) -> (VarId, RowInternMode) {
        // Canonical integer rescaling at the single choke point every row
        // passes through (content-addressed callers pre-normalize for the
        // key; direct callers land here) – see `canonicalize_lin_form`.
        canonicalize_lin_form(&mut expr.terms, &mut expr.constant);
        // Substitute basic variables out of the row. The old body used the
        // UNCHECKED `Ratio` operators: a `coef · basic-constant` product
        // past `i64` panicked in debug and WRAPPED in release – a silently
        // wrong row that every later decision trusted (observed on the
        // wide-literal differential: `2^62 · 2` intermediates with a final
        // that fits). Checked fixed-width first; exact `BigRational`
        // accumulation on overflow, narrowing each final; only a genuinely
        // unrepresentable row declines through `resource_limit` (the
        // intern is idempotent, so a declined row simply never lands).
        // The substitution is the identity when no term of the row names a
        // basic or a wide variable and the terms are pairwise distinct:
        // nothing to substitute, nothing to merge, and no coefficient to
        // add.  The loop below was the only path, and it rebuilt the row
        // one linear search per term – a row of n distinct terms (a wide
        // cardinality sum, a flow-conservation row) cost n² of them (issue
        // #80, the half the equality solve did not own).
        let identity = {
            let mut seen: FxHashSet<VarId> = FxHashSet::default();
            expr.terms.iter().all(|(var, _)| {
                !self.wide_rows.contains_key(var)
                    && !self.tableau.contains_key(var)
                    && seen.insert(*var)
            })
        };
        let (mut substituted_expr, overflowed, mut rescaled) = if identity {
            (
                LinExpr {
                    constant: expr.constant,
                    terms: expr
                        .terms
                        .iter()
                        .copied()
                        .filter(|(_, coef)| !coef.is_zero())
                        .collect(),
                },
                false,
                false,
            )
        } else {
            let mut substituted_expr = LinExpr::constant(expr.constant);
            let mut overflowed = false;
            let rescaled = false;
            'subst: for (var, coef) in &expr.terms {
                // A WIDE basic variable must be substituted exactly like a
                // narrow one – treating it as nonbasic (the tableau lookup
                // misses it) would leak its term into the new row and break the
                // "rows reference only nonbasics" invariant every pivot trusts
                // (the debug column check caught exactly that: a stale columns
                // entry and an entering choice of a basic variable). Route to
                // the exact path, whose `intern_substitute_big` substitutes
                // through wide rows.
                if self.wide_rows.contains_key(var) {
                    overflowed = true;
                    break 'subst;
                }
                if let Some(basic_expr) = self.row_lin(*var) {
                    let Some(dc) = checked_mul_r64(*coef, basic_expr.constant) else {
                        overflowed = true;
                        break 'subst;
                    };
                    let Some(sum) = checked_add_r64(substituted_expr.constant, dc) else {
                        overflowed = true;
                        break 'subst;
                    };
                    substituted_expr.constant = sum;
                    for (inner_var, inner_coef) in &basic_expr.terms {
                        let Some(p) = checked_mul_r64(*coef, *inner_coef) else {
                            overflowed = true;
                            break 'subst;
                        };
                        // `add_term` is unchecked; route through `try_add_term`.
                        if !substituted_expr.try_add_term(*inner_var, p) {
                            overflowed = true;
                            break 'subst;
                        }
                    }
                } else if !substituted_expr.try_add_term(*var, *coef) {
                    overflowed = true;
                    break 'subst;
                }
            }
            (substituted_expr, overflowed, rescaled)
        };
        if overflowed {
            // Exact retry: accumulate per-variable in `BigRational`, narrow
            // each final. A final that still does not fit does NOT drop the
            // row – the row keeps its exact meaning in `wide_rows` (the
            // wide-LP side table): no wrapping, no global decline, pivoting
            // and propagation simply never go through it. This is what
            // keeps a wide formula's *other* constraints decidable (the
            // pins-crossing conflict, for instance, needs no rows at all).
            match self.intern_substitute_exact(&expr) {
                Some(exact) => substituted_expr = exact,
                None => {
                    // The finals do not fit even exactly – but a POSITIVE
                    // rescaling of the whole row may: every constraint
                    // bound in this encoding is ZERO, which a positive
                    // multiple preserves, so the scaled row carries the
                    // same constraints while its coefficients fit
                    // `Rational64` and the FULL narrow machinery (pivots,
                    // propagation, conflicts) applies. Only a row beyond
                    // any representable scaling lands in the wide store.
                    // The rescale changes the slack's DEFINING FORM (the
                    // slack is `form / λ`, not `form`): bound semantics are
                    // preserved, integrality is NOT – reported as
                    // [`RowInternMode::Rescaled`] for the integer-marking
                    // callers.
                    match Self::scale_big_to_narrow(&self.intern_substitute_big(&expr)) {
                        Some(scaled) => {
                            substituted_expr = scaled;
                            rescaled = true;
                        }
                        None => return (self.intern_wide_row(expr), RowInternMode::Exact),
                    }
                }
            }
        }
        // Register every variable the (substituted) expression references
        // BEFORE allocating the slack, so (a) no tableau row can reference an
        // index past the bounds arrays and (b) the slack's id is guaranteed
        // fresh rather than colliding with an as-yet-unregistered variable.
        if let Some(max_var) = substituted_expr.terms.iter().map(|(v, _)| *v).max() {
            self.ensure_var(max_var as usize);
        }
        let slack = self.new_slack();
        // Row: `slack = expr`.  The tableau row for the basic variable
        // `slack` holds the *right-hand side* it equals, so it must not
        // reference `slack` itself; the substituted expression already
        // excludes every other basic variable, which keeps the row reduced.
        // The same term-for-term row: copied when its terms are pairwise
        // distinct (then `add_term` would merge nothing), built through
        // `add_term` otherwise, as before.
        let distinct = identity
            || (substituted_expr.terms.len() >= 16 && {
                let mut seen: FxHashSet<VarId> = FxHashSet::default();
                substituted_expr
                    .terms
                    .iter()
                    .all(|(var, _)| seen.insert(*var))
            });
        let mut slack_expr = LinExpr::constant(substituted_expr.constant);
        if distinct {
            slack_expr.terms = substituted_expr.terms.clone();
        } else {
            for (var, coef) in &substituted_expr.terms {
                slack_expr.add_term(*var, *coef);
            }
        }
        self.rows_ver = self.rows_ver.wrapping_add(1);
        // Column index bookkeeping for the new row (from the expr in hand –
        // the inserted row is this exact content).
        let terms: SmallVec<[(VarId, Rational64); 4]> = slack_expr.terms.iter().copied().collect();
        self.tableau
            .insert(slack, TableRow::Lin(Arc::new(slack_expr.clone())));
        self.basic_list_insert(slack);
        if slack as usize >= self.basic.len() {
            self.basic.resize(slack as usize + 1, false);
        }
        self.basic[slack as usize] = true;
        for (v, _) in terms {
            self.column_push_known(v, slack);
        }
        // Dutertre–de-Ma incremental assignment: the new basic slack's row
        // references only non-basic variables (basic vars were substituted
        // out above), whose assignments are current, so compute the slack's
        // assignment from its row in O(row) instead of forcing `check()` to
        // re-derive the whole tableau via `crash_basis`.
        if self.assignment_current {
            // Checked evaluation (with the exact fallback): the old inline
            // `v += assignment * c` used the UNCHECKED `Ratio` operators –
            // the same release-wrap class `eval_expr` was fixed for.
            if let Some(val) = self.eval_expr(&slack_expr) {
                self.set_assignment(slack as usize, val);
            } else {
                // The interned row's value does not fit the assignment
                // vector.  Item 28's migration discipline applies here too
                // (the intern path was the last holdout): the row's meaning
                // survives exactly, the staleness flag routes the next
                // derivation through `crash_basis`/`update_assignment`,
                // which MIGRATES such a row to the wide store, and the
                // convergence classification owns the verdict.  Setting the
                // global `resource_limit` here (the old behavior) declined
                // every mid-check intern of a wide-valued row – the S1
                // slice of the gap survey (~37 members at 010f0e7e).
                self.assignment_current = false;
            }
        }
        (
            slack,
            if rescaled {
                RowInternMode::Rescaled
            } else {
                RowInternMode::Exact
            },
        )
    }

    /// Intern a row whose exact substituted content does not fit
    /// `Rational64`: allocate the slack, store the EXACT row in
    /// `wide_rows`, maintain the column index, and derive the slack's
    /// initial value exactly (narrowing it; a value that does not fit sets
    /// the honest limit). The slack is basic-but-unpivable: every
    /// `tableau.get`-shaped consumer reads it as absent, which is exactly
    /// the skip semantics wide rows want.
    pub(crate) fn intern_wide_row(&mut self, expr: LinExpr) -> VarId {
        let big = self.intern_substitute_big(&expr);
        // Content addressing: an identical EXACT row already in the wide
        // store IS the row – return its slack (the bounds on it carry
        // every constraint ever asserted over this form).  Without this,
        // every rebuild round's re-assert minted a duplicate (item 91's
        // ~150-row zoo), each one pivoted and classified forever after.
        let key = BigLinKey::of(&big);
        if let Some(&slack) = self.wide_row_ids.get(&key)
            && self.wide_rows.contains_key(&slack)
        {
            // The hit slack is BASIC with its defining row – a wide point
            // parked from an earlier nonbasic life would shadow it.
            self.retire_wide_point(slack);
            return slack;
        }
        for (v, _) in &big.terms {
            self.ensure_var(*v as usize);
        }
        let slack = self.new_slack();
        if slack as usize >= self.basic.len() {
            self.basic.resize(slack as usize + 1, false);
        }
        self.basic[slack as usize] = true;
        for (v, _) in &big.terms {
            self.column_push_known(*v, slack);
        }
        if self.assignment_current {
            match self.eval_big_expr(&big) {
                Some(val) => self.set_assignment(slack as usize, val),
                None => {
                    // The exact VALUE of the row does not fit the
                    // assignment vector.  The row is ALREADY in the wide
                    // store – its meaning survives exactly, its stored
                    // assignment entry is stale on purpose (the wide store
                    // never maintained it), and the convergence
                    // classification evaluates it exactly.  Only the
                    // staleness flag is needed; the global `resource_limit`
                    // here declined every mid-check intern of a wide row –
                    // the S2 slice of the gap survey (~52 members at
                    // 010f0e7e), the survey's single largest decline site.
                    self.assignment_current = false;
                }
            }
        }
        self.rows_ver = self.rows_ver.wrapping_add(1);
        self.wide_row_ids.insert(key, slack);
        self.retire_wide_point(slack);
        self.wide_rows.insert(slack, big);
        slack
    }

    /// [`Self::intern_substitute_big`] for a row already given exactly
    /// (the `i64::MIN`-corner assert entries, whose `-rhs` constant leaves
    /// `Rational64` width before any substitution starts).
    pub(crate) fn intern_substitute_big_from(&self, expr: BigLinExpr) -> BigLinExpr {
        let mut constant = expr.constant;
        let mut terms: Vec<(VarId, num_rational::BigRational)> = Vec::new();
        let add = |var: VarId,
                   coef: num_rational::BigRational,
                   terms: &mut Vec<(VarId, num_rational::BigRational)>| {
            if coef.is_zero() {
                return;
            }
            match terms.iter_mut().find(|(tv, _)| *tv == var) {
                Some(slot) => slot.1 += coef,
                None => terms.push((var, coef)),
            }
        };
        for (var, coef) in &expr.terms {
            if let Some(basic_expr) = self.row_lin_view(*var) {
                constant += coef * big_r64(&basic_expr.constant);
                for (inner_var, inner_coef) in &basic_expr.terms {
                    add(*inner_var, coef * big_r64(inner_coef), &mut terms);
                }
            } else if let Some(wide) = self.wide_rows.get(var) {
                // Substitute through another WIDE row exactly – width
                // propagates, which is fine: the result stays exact.
                constant += coef * wide.constant.clone();
                for (inner_var, inner_coef) in &wide.terms {
                    add(*inner_var, coef * inner_coef, &mut terms);
                }
            } else {
                add(*var, coef.clone(), &mut terms);
            }
        }
        terms.retain(|(_, c)| !c.is_zero());
        BigLinExpr { terms, constant }
    }

    /// Intern a row given EXACTLY: the shared rescale-or-capture
    /// discipline of [`Self::intern_row_reported`]'s overflow arm, exposed
    /// for callers whose row is wide BEFORE any fixed-width arithmetic
    /// runs (the `assert_*` entries at `rhs = i64::MIN`, whose `-rhs`
    /// constant is exactly `+2^63`).  A positive rescale into width gets
    /// the FULL narrow machinery (reported as
    /// [`RowInternMode::Rescaled`] – the slack is `form / λ`, so
    /// integrality is re-derived from the actual row); a row beyond any
    /// representable scaling is captured exactly in the wide store (its
    /// zero-bound constraint survives; the wide classification owns the
    /// verdict).
    pub(crate) fn intern_row_big_reported(&mut self, expr: BigLinExpr) -> (VarId, RowInternMode) {
        let substituted = self.intern_substitute_big_from(expr);
        if let Some(scaled) = Self::scale_big_to_narrow(&substituted) {
            // The narrow intern runs its own substitution again over the
            // already-substituted (nonbasic-only) row – a no-op by
            // construction – plus canonicalization and registration.
            let (slack, _mode) = self.intern_row_reported(scaled);
            return (slack, RowInternMode::Rescaled);
        }
        for (v, _) in &substituted.terms {
            self.ensure_var(*v as usize);
        }
        let slack = self.new_slack();
        if slack as usize >= self.basic.len() {
            self.basic.resize(slack as usize + 1, false);
        }
        self.basic[slack as usize] = true;
        for (v, _) in &substituted.terms {
            self.column_push_known(*v, slack);
        }
        if self.assignment_current
            && let Some(val) = self.eval_big_expr(&substituted)
        {
            self.set_assignment(slack as usize, val);
        }
        self.wide_rows.insert(slack, substituted);
        (slack, RowInternMode::Exact)
    }

    /// Add a constraint: expr >= 0
    pub fn add_ge(&mut self, expr: LinExpr, reason: u32) {
        // expr >= 0  <=>  slack(expr) >= 0.
        let slack = self.intern_row_cached(&expr);
        self.set_lower(slack, Rational64::zero(), reason);
    }

    /// Add a constraint: expr = 0
    pub fn add_eq(&mut self, expr: LinExpr, reason: u32) {
        // expr = 0 as TWO bounds on ONE shared row (not two rows): the row
        // is keyed by the linear form, so both polarities and every
        // re-assertion reuse it.
        let slack = self.intern_row_cached(&expr);
        self.set_lower(slack, Rational64::zero(), reason);
        self.set_upper(slack, Rational64::zero(), reason);
    }

    /// Add a strict constraint: expr < 0
    /// Uses infinitesimals: expr + s = 0 with s > 0
    pub fn add_strict_lt(&mut self, expr: LinExpr, reason: u32) {
        // expr < 0  <=>  slack(expr) < 0 (delta-strict upper bound).
        let slack = self.intern_row_cached(&expr);
        self.set_strict_upper(slack, Rational64::zero(), reason);
    }

    /// Add a strict constraint: expr > 0
    /// Uses infinitesimals: -expr < 0
    pub fn add_strict_gt(&mut self, expr: LinExpr, reason: u32) {
        // expr > 0  <=>  slack(expr) > 0 (delta-strict lower bound).
        let slack = self.intern_row_cached(&expr);
        self.set_strict_lower(slack, Rational64::zero(), reason);
    }

    /// Snapshot the entry assignment and basis for the current decision level
    /// immediately before an operation that may mutate them.  Bounds, fresh
    /// variables and fresh slack rows have explicit undo records, so `push()`
    /// itself remains O(1); only a level that actually runs simplex pays for a
    /// full snapshot, at most once.
    /// Eager bound-crossing conflict probe: O(variables), no pivoting.
    ///
    /// Detects a variable whose lower bound exceeds its upper bound
    /// (`x >= a` asserted together with `x <= b`, `a > b`) and returns every
    /// reason backing both bounds.  This is the cheap eager-conflict class
    /// Z3/cvc5 detect at literal-assertion time (asserted-bounds conflict);
    /// the full LP feasibility solve (pivot-based) stays deferred to the
    /// theory `check` at final-check time.  A `Some` result is a sound
    /// refutation of the current bound set; `None` proves nothing (the LP
    /// may still be infeasible – only `check` can tell).
    /// Record a lower>upper crossing on `idx` (if one exists now) with the
    /// FULL antecedents of both bounds, for the next
    /// [`Self::bound_crossing_conflict`] to consume.  See the
    /// `pending_crossing` field's doc for why this is recorded here rather
    /// than scanned for later.
    pub(crate) fn record_crossing(&mut self, idx: usize) {
        if let (Some(lo), Some(hi)) = (&self.lower[idx], &self.upper[idx])
            && lo.value.cmp_value(&hi.value) == core::cmp::Ordering::Greater
        {
            let mut conflict: Vec<u32> = Vec::new();
            for r in lo.all_reasons().chain(hi.all_reasons()) {
                if !conflict.contains(&r) {
                    conflict.push(r);
                }
            }
            self.pending_crossing.get_or_insert(conflict);
        }
    }

    /// The pending bound-crossing conflict, if the most recent bound
    /// assertions created one (see the `pending_crossing` field).  O(1).
    pub fn bound_crossing_conflict(&mut self) -> Option<Vec<u32>> {
        let taken = self.pending_crossing.take();
        if taken.is_some() {
            // Re-arm every row: a crossing that would re-fire at unchanged
            // inputs must re-fire (the consumer exported it once and may
            // need it again after the search moves on).
            self.cross_ver = self.cross_ver.wrapping_add(1);
        }
        taken
    }

    /// TEMP DIAG (item 51 hunt): peek the pending crossing without consuming.
    pub fn debug_peek_crossing(&self) -> Option<&Vec<u32>> {
        self.pending_crossing.as_ref()
    }

    /// `var` joined the narrow tableau's basics (idempotent).
    pub(crate) fn basic_list_insert(&mut self, var: VarId) {
        let i = var as usize;
        if i >= self.basic_pos.len() {
            self.basic_pos.resize(i + 1, u32::MAX);
        }
        if self.basic_pos[i] == u32::MAX {
            self.basic_pos[i] = self.basic_list.len() as u32;
            self.basic_list.push(var);
            self.mark_violation(var);
        }
    }

    /// `var` left the narrow tableau's basics (swap-removal; the list order
    /// is arbitrary and never read).
    pub(crate) fn basic_list_remove(&mut self, var: VarId) {
        let i = var as usize;
        if let Some(&p) = self.basic_pos.get(i)
            && p != u32::MAX
        {
            self.basic_pos[i] = u32::MAX;
            let last = self.basic_list.len() - 1;
            if p as usize != last {
                let moved = self.basic_list[last];
                self.basic_list.swap(p as usize, last);
                self.basic_pos[moved as usize] = p;
            }
            self.basic_list.pop();
        }
    }

    /// Rebuild the compact basic list from the tableau's key set – the
    /// self-healing path when a direct `tableau` write bypassed the
    /// membership sites (the test scaffolding constructs rows that way);
    /// correctness never rests on the incremental maintenance alone.
    pub(crate) fn basic_list_rebuild(&mut self) {
        self.basic_list.clear();
        self.basic_pos.clear();
        let keys: Vec<VarId> = self.tableau.keys().copied().collect();
        for k in keys {
            self.basic_list_insert(k);
        }
    }

    /// Find the entering (non-basic) variable for one feasibility pivot.
    ///
    /// Z3's `find_beneficial_entering_tableau_rows`
    /// (`lp_primal_core_solver.h`): among the eligible non-basic variables in
    /// the leaving variable's row, prefer the one that keeps the tableau
    /// sparse – score by (number of *non-free* basic dependents, column
    /// length), minimum wins, ties broken by the smaller variable id.  Short
    /// columns make every later pivot touch fewer rows, and non-free (bounded)
    /// dependents cannot absorb arbitrary value changes, so entering a column
    /// full of them immediately recreates infeasibility elsewhere.
    /// The violated basic's row as (variable, sign) pairs – the entering
    /// rules' only coefficient input.  Reads EITHER stored form with no
    /// materialization and no gcd (the sign of `N_v` under `D > 0` is the
    /// sign of the canonical coefficient); the term order is the same in
    /// both forms, so the iteration (and every tie-break) is identical to
    /// the historical canonical walk.
    pub(crate) fn row_term_signs(&self, var: VarId) -> Option<SmallVec<[(VarId, i8); 4]>> {
        Some(match self.tableau.get(&var)? {
            TableRow::Lin(row) | TableRow::LinNoInt(row) => row
                .terms
                .iter()
                .map(|(v, c)| {
                    (
                        *v,
                        if c.is_positive() {
                            1
                        } else if c.is_negative() {
                            -1
                        } else {
                            0
                        },
                    )
                })
                .collect(),
            TableRow::Int(row) => row
                .terms
                .iter()
                .map(|(v, n)| (*v, n.signum() as i8))
                .collect(),
        })
    }

    /// Fast (checked `i64`) pivot substitution of one row: drop the entering
    /// variable's term and add `sc · new_expr` (the entering variable's
    /// defining row). `None` on any intermediate overflow – retry with
    /// [`Self::substitute_row_exact`].
    pub(crate) fn substitute_row_fast(
        row: &LinExpr,
        sc: Rational64,
        new_expr: &LinExpr,
        nonbasic_var: VarId,
    ) -> Option<LinExpr> {
        let mut new_row = row.clone();
        new_row.terms.retain(|(v, _)| *v != nonbasic_var);
        new_row.constant =
            checked_add_r64(new_row.constant, checked_mul_r64(sc, new_expr.constant)?)?;
        if row.terms.len() < INDEXED_ROW || new_expr.terms.len() < INDEXED_ENTERING_ROW {
            for (v, c) in &new_expr.terms {
                if !new_row.try_add_term_mul(*v, sc, *c) {
                    return None;
                }
            }
            return Some(new_row);
        }
        // A long row: the destination is indexed, so each arriving term
        // finds its slot in one lookup instead of a scan of the row –
        // `try_add_term_mul` searched it per term, and a pivot on rows of
        // length L cost L of them times the entering row's length (issue
        // #73: the dense-tableau term).  The arithmetic, the order of the
        // terms and the dropping of a cancelled one are the scan's: a
        // cancelled term leaves the index at once (a later term for the
        // same variable is appended, as it would be) and its slot is
        // dropped at the end.
        let mut index: FxHashMap<VarId, usize> = FxHashMap::default();
        for (at, (v, _)) in new_row.terms.iter().enumerate() {
            index.entry(*v).or_insert(at);
        }
        let mut cancelled = false;
        for (v, c) in &new_expr.terms {
            if c.is_zero() {
                continue;
            }
            match index.get(v).copied() {
                Some(at) => {
                    let sum = checked_mul_add_r64(new_row.terms[at].1, sc, *c)?;
                    new_row.terms[at].1 = sum;
                    if sum.is_zero() {
                        index.remove(v);
                        cancelled = true;
                    }
                }
                None => {
                    let prod = checked_mul_r64(sc, *c)?;
                    index.insert(*v, new_row.terms.len());
                    new_row.terms.push((*v, prod));
                }
            }
        }
        if cancelled {
            new_row.terms.retain(|(_, c)| !c.is_zero());
        }
        Some(new_row)
    }

    /// Exact (`BigRational`) pivot substitution of one NARROW row (see
    /// [`Self::substitute_row_fast`]), producing the exact row without
    /// narrowing: per-variable accumulation, cancellation exact. Used by
    /// the narrowing retry ([`Self::substitute_row_exact`]) and by the
    /// pivot's wide capture (a substituted row whose finals do not fit
    /// `Rational64` lands in `wide_rows` instead of declining the pivot).
    pub(crate) fn substitute_row_big(
        row: &LinExpr,
        sc: Rational64,
        entering: &BigLinExpr,
        nonbasic_var: VarId,
    ) -> BigLinExpr {
        let sc_b = big_r64(&sc);
        let constant = big_r64(&row.constant) + &sc_b * &entering.constant;
        // Linear per-variable accumulation (rows are short; no map needed).
        let mut terms: Vec<(VarId, num_rational::BigRational)> =
            Vec::with_capacity(row.terms.len() + entering.terms.len());
        for (v, c) in &row.terms {
            if *v == nonbasic_var || c.is_zero() {
                continue;
            }
            match terms.iter_mut().find(|(tv, _)| tv == v) {
                Some(slot) => slot.1 += big_r64(c),
                None => terms.push((*v, big_r64(c))),
            }
        }
        for (v, c) in &entering.terms {
            let add = &sc_b * c;
            match terms.iter_mut().find(|(tv, _)| tv == v) {
                Some(slot) => slot.1 += add,
                None => terms.push((*v, add)),
            }
        }
        terms.retain(|(_, c)| !c.is_zero());
        BigLinExpr { terms, constant }
    }

    /// Exact (`BigRational`) basic-variable substitution for `intern_row`'s
    /// exact retry: per-variable accumulation with basic rows substituted
    /// exactly, each final narrowed; `None` when a final does not fit
    /// `Rational64`.
    /// Scale an exact row back into `Rational64` width by a POSITIVE
    /// factor: normalize to integer coefficients (multiply by the
    /// denominators' LCM), then divide by a common denominator chosen so
    /// that every REDUCED fraction fits – a power of two sized from the
    /// maximum magnitude, extended with SMALL ODD PRIME factors stripped
    /// from that maximum (an odd numerator beyond `i64::MAX` is not fixed
    /// by any power of two: the fraction is irreducible, so `3·i64::MAX`
    /// needs the factor 3).
    ///
    /// The result is the same linear form up to a positive scalar
    /// multiple – and a positive multiple of a row preserves every ZERO
    /// bound (`slack = 0`, `slack ≤ 0`, `slack ≥ 0`), which is exactly
    /// how the constraint sites encode atoms (constants live in the row,
    /// bounds are zero). The scaled row therefore carries the same
    /// constraints while its coefficients fit, and the FULL narrow
    /// machinery (pivots, propagation, conflicts) applies. `None` when no
    /// such scale exists (a magnitude with no small odd factors left –
    /// or a denominator beyond `i64`): the caller falls back to the
    /// wide-row store.
    pub(crate) fn scale_big_to_narrow(expr: &BigLinExpr) -> Option<LinExpr> {
        let (terms, constant) = scale_exact_row(&expr.terms, &expr.constant)?;
        let mut out = LinExpr::new();
        out.constant = constant;
        out.terms = terms.into_iter().collect();
        Some(out)
    }

    pub(crate) fn intern_substitute_exact(&self, expr: &LinExpr) -> Option<LinExpr> {
        Self::narrow_big_lin(&self.intern_substitute_big(expr))
    }

    /// Exact (`BigRational`) basic-variable substitution for `intern_row`'s
    /// wide capture (see [`Self::intern_wide_row`]): identical accumulation
    /// to [`Self::intern_substitute_exact`] without the narrowing step.
    pub(crate) fn intern_substitute_big(&self, expr: &LinExpr) -> BigLinExpr {
        let mut constant = big_r64(&expr.constant);
        let mut terms: Vec<(VarId, num_rational::BigRational)> = Vec::new();
        let add = |var: VarId,
                   coef: num_rational::BigRational,
                   terms: &mut Vec<(VarId, num_rational::BigRational)>| {
            if coef.is_zero() {
                return;
            }
            match terms.iter_mut().find(|(tv, _)| *tv == var) {
                Some(slot) => slot.1 += coef,
                None => terms.push((var, coef)),
            }
        };
        for (var, coef) in &expr.terms {
            let coef_b = big_r64(coef);
            if let Some(basic_expr) = self.row_lin_view(*var) {
                constant += &coef_b * big_r64(&basic_expr.constant);
                for (inner_var, inner_coef) in &basic_expr.terms {
                    add(*inner_var, &coef_b * big_r64(inner_coef), &mut terms);
                }
            } else if let Some(wide) = self.wide_rows.get(var) {
                // Substitute through another WIDE row exactly – width
                // propagates, which is fine: the result stays exact.
                constant += &coef_b * wide.constant.clone();
                for (inner_var, inner_coef) in &wide.terms {
                    add(*inner_var, &coef_b * inner_coef, &mut terms);
                }
            } else {
                add(*var, coef_b, &mut terms);
            }
        }
        terms.retain(|(_, c)| !c.is_zero());
        BigLinExpr { terms, constant }
    }

    /// Evaluate a wide row exactly under the current assignment, keeping
    /// the exact components: `None` only on a stale variable reference.
    pub(crate) fn eval_big_raw(
        &self,
        expr: &BigLinExpr,
    ) -> Option<(num_rational::BigRational, num_rational::BigRational)> {
        let num_vars = self.assignment.len();
        let mut real = expr.constant.clone();
        let mut delta = num_rational::BigRational::zero();
        for (v, c) in &expr.terms {
            let vi = *v as usize;
            if vi >= num_vars {
                return None;
            }
            // Wide-point terms contribute their EXACT value; the stale
            // narrow entry is not a stand-in.
            let (ar, ad) = match self.wide_points.get(v) {
                Some(w) => (w.real.clone(), w.delta.clone()),
                None => {
                    let a = &self.assignment[vi];
                    (big_r64(&a.real), big_r64(&a.delta))
                }
            };
            real += ar * c;
            delta += ad * c;
        }
        Some((real, delta))
    }

    /// Evaluate a wide row exactly and narrow; `None` when the exact value
    /// does not fit `Rational64` (the assignment vector is
    /// `Rational64`-width) or on a stale reference.
    pub(crate) fn eval_big_expr(&self, expr: &BigLinExpr) -> Option<DeltaRational> {
        let (real, delta) = self.eval_big_raw(expr)?;
        Some(DeltaRational {
            real: narrow_big_r64(&real)?,
            delta: narrow_big_r64(&delta)?,
        })
    }

    /// Evaluate a linear expression under the current assignment.
    ///
    /// Checked fixed-width accumulation with an exact (`BigRational`)
    /// retry: the old body used the *unchecked* `Ratio` operators, whose
    /// release behaviour on an intermediate outside `i64` is a silent wrap
    /// – a wrong `Some` that every consumer would trust (assignment
    /// snapshots, the pivot's entering value). Intermediates legitimately
    /// overflow while the final fits (magnitudes cancel), so the retry
    /// recovers the exact value and only a genuinely unrepresentable final
    /// declines to `None`.
    /// Evaluate an integer-form row over the current assignment:
    /// `(Σ Nᵢ·aᵢ + N_c)/D` – the born-integer entering row's value
    /// (Phase 3).  INTEGRAL-ASSIGNMENT FAST PATH: when every referenced
    /// value's real and delta parts carry denominator 1 (the common
    /// tableau state), the sum is pure `i128` accumulation (products
    /// ≤ 2^125 by the budget invariant) with ONE final
    /// `checked_ratio_i128` – zero gcds.  A fractional assignment falls
    /// back to the canonical evaluation (the mixed case only).
    /// Semantically identical to `eval_expr(&materialize_lin(row))` –
    /// exact arithmetic under a common denominator.
    pub(crate) fn eval_int_expr(&self, row: &IntRow) -> Option<DeltaRational> {
        let d = row.denom as i128;
        let mut real_num: i128 = row.const_num;
        let mut delta_num: i128 = 0;
        for (v, n) in &row.terms {
            let vi = *v as usize;
            let a = self.assignment.get(vi)?;
            if a.real.denom() != &1 || a.delta.denom() != &1 {
                // Fractional assignment: evaluate the canonical form (per
                // the common-denominator identity, the same value).
                return self.eval_expr(&materialize_lin(row));
            }
            real_num = real_num.checked_add((*n).checked_mul(*a.real.numer() as i128)?)?;
            if a.delta.numer() != &0 {
                delta_num = delta_num.checked_add((*n).checked_mul(*a.delta.numer() as i128)?)?;
            }
        }
        let real = checked_ratio_i128(real_num, d)?;
        let delta = if delta_num == 0 {
            Rational64::zero()
        } else {
            checked_ratio_i128(delta_num, d)?
        };
        Some(DeltaRational { real, delta })
    }

    pub(crate) fn eval_expr(&self, expr: &LinExpr) -> Option<DeltaRational> {
        let num_vars = self.assignment.len();
        // A term referencing a WIDE-POINT non-basic must contribute its
        // EXACT value: the narrow entry is stale by design and the checked
        // fast path would otherwise produce a PLAUSIBLE but wrong value
        // with no overflow to catch (the strengthened definitional
        // invariant caught exactly that at the first wide branch).  The
        // emptiness guard keeps wide-free states on the untouched fast
        // path.
        if !self.wide_points.is_empty()
            && expr
                .terms
                .iter()
                .any(|(v, _)| self.wide_points.contains_key(v))
        {
            return self.update_row_exact(expr, num_vars);
        }
        let mut val = DeltaRational::from_rational(expr.constant);
        for (v, c) in &expr.terms {
            let idx = *v as usize;
            if idx >= num_vars {
                return None;
            }
            match checked_mul_delta(self.assignment[idx], *c)
                .and_then(|d| checked_add_delta(val, d))
            {
                Some(next) => val = next,
                None => return self.update_row_exact(expr, num_vars),
            }
        }
        Some(val)
    }

    /// Whether `var` currently carries a defining row in the tableau.
    ///
    /// A slack is basic exactly while its defining row exists: pivoting it
    /// out REMOVES the row.  Content-addressed row caches must consult this
    /// before reusing a slack – a cached slack that left the basis no longer
    /// equals its linear form, and a bound set on it would constrain a
    /// free-floating variable instead of the form (silently dropping the
    /// constraint).
    #[inline]
    #[must_use]
    pub fn row_defines_var(&self, var: VarId) -> bool {
        self.tableau.contains_key(&var)
    }

    /// The tableau row defining `var` (its right-hand side), for callers
    /// that must reason about the slack's actual defining form – e.g. the
    /// integrality re-check after a *rescaled* intern (see the private
    /// `RowInternMode`). A wide-store basic has no narrow row; `None` then.
    pub fn defining_row(&self, var: VarId) -> Option<Cow<'_, LinExpr>> {
        self.row_lin_view(var)
    }

    /// The row of `var` in its CANONICAL rational form – the single
    /// materialization choke point of the integer tableau.  A row stored
    /// as [`TableRow::Int`] (a pivot's fresh output) is materialized here
    /// on first coefficient access (the per-term write-back, one gcd per
    /// term) and the entry is upgraded in place, so the cost is paid once
    /// per row content; already-materialized and intern-time rows return
    /// their `Arc` clone directly.  `None` when `var` owns no narrow row
    /// (absent, or in the wide store).
    pub(crate) fn row_lin(&mut self, var: VarId) -> Option<Arc<LinExpr>> {
        let entry = self.tableau.get_mut(&var)?;
        match entry {
            TableRow::Lin(arc) | TableRow::LinNoInt(arc) => Some(arc.clone()),
            TableRow::Int(int_row) => {
                let lin = materialize_lin(int_row);
                let arc = Arc::new(lin);
                *entry = TableRow::Lin(arc.clone());
                Some(arc)
            }
        }
    }

    /// The row of `var` in canonical form WITHOUT materializing (the
    /// `&self` readers' view): a `TableRow::Lin` borrows its `Arc`; an
    /// `Int` row constructs the canonical form on the fly (the write-back
    /// cost, discarded – no memoization possible behind `&self`).  The
    /// `&mut` hot paths use [`Self::row_lin`] (memoizing); a profile that
    /// shows an `&self` reader paying repeatedly on `Int` rows is the
    /// signal to migrate that reader to `&mut`.
    pub(crate) fn row_lin_view(&self, var: VarId) -> Option<Cow<'_, LinExpr>> {
        match self.tableau.get(&var)? {
            TableRow::Lin(arc) | TableRow::LinNoInt(arc) => Some(Cow::Borrowed(arc.as_ref())),
            TableRow::Int(int_row) => Some(Cow::Owned(materialize_lin(int_row))),
        }
    }

    /// Iterate `(basic_var, canonical row)` pairs.  Integer-form rows are
    /// materialized on the fly (unmemoized – `&self`): the cut/propagation
    /// readers this serves are cold relative to the pivot loop.
    pub(crate) fn tableau_iter(&self) -> Vec<(VarId, Cow<'_, LinExpr>)> {
        self.tableau_rows().collect()
    }

    /// The same pairs with every row shared through its `Arc` (an integer
    /// form is materialized into a fresh one), so a reader can keep the
    /// rows it selected past the next `&mut` pivot – a borrowing view ends
    /// at the pivot.
    pub(crate) fn tableau_rows_arcs(&self) -> impl Iterator<Item = (VarId, Arc<LinExpr>)> + '_ {
        self.tableau.iter().map(|(v, entry)| {
            let arc = match entry {
                TableRow::Lin(arc) | TableRow::LinNoInt(arc) => Arc::clone(arc),
                TableRow::Int(int_row) => Arc::new(materialize_lin(int_row)),
            };
            (*v, arc)
        })
    }

    /// The same pairs, one at a time and nothing allocated: a reader that
    /// looks for one row, or that runs inside a loop, materializes the
    /// tableau only as far as it reads ([`Self::tableau_iter`] collects all
    /// of it first, which a per-candidate caller paid once per candidate –
    /// issue #74).
    pub(crate) fn tableau_rows(&self) -> impl Iterator<Item = (VarId, Cow<'_, LinExpr>)> + '_ {
        self.tableau.iter().map(|(v, entry)| {
            let cow = match entry {
                TableRow::Lin(arc) | TableRow::LinNoInt(arc) => Cow::Borrowed(arc.as_ref()),
                TableRow::Int(int_row) => Cow::Owned(materialize_lin(int_row)),
            };
            (*v, cow)
        })
    }

    /// Iterate over basic variable IDs in the tableau.
    pub(crate) fn tableau_keys(&self) -> impl Iterator<Item = VarId> + '_ {
        self.tableau.keys().copied()
    }

    /// Return the coefficient of `nonbasic` in the row of `basic`, or `None`.
    pub(crate) fn tableau_coef_of(&self, basic: VarId, nonbasic: VarId) -> Option<Rational64> {
        self.row_lin_view(basic).and_then(|row| {
            row.terms
                .iter()
                .find(|(v, _)| *v == nonbasic)
                .map(|(_, c)| *c)
        })
    }
}
