//! XOR clause detection and Gaussian elimination
//!
//! This module implements detection of XOR constraints from CNF clauses
//! and uses Gaussian elimination to simplify them. Features include:
//! - GF(2) matrix representation for efficient Gaussian elimination
//! - Incremental XOR propagation with watched literals
//! - Conflict reason generation for CDCL integration
//! - XOR subsumption and strengthening

use crate::clause::ClauseId;
use crate::literal::{Lit, Var};
use crate::prelude::*;

/// GF(2) row representation using bit vectors for efficient XOR operations
#[derive(Debug, Clone)]
pub struct GF2Row {
    /// Bit vector representing variables (1 = present, 0 = absent)
    bits: Vec<u64>,
    /// Number of variables (bits)
    num_vars: usize,
    /// Right-hand side value
    rhs: bool,
    /// Original clause/constraint IDs
    sources: Vec<usize>,
    /// Literals folded into this row so far, as (column, value), in fold
    /// order – the material for reason clauses (2026-09-05 in-search
    /// integration: a row that becomes single-var implies its last
    /// variable; the entailed reason clause is the negated folded
    /// literals plus the implied literal).
    folded: Vec<(usize, bool)>,
}

impl GF2Row {
    /// Create a new empty row for given number of variables
    pub fn new(num_vars: usize) -> Self {
        let num_words = num_vars.div_ceil(64);
        Self {
            bits: vec![0; num_words],
            num_vars,
            rhs: false,
            sources: Vec::new(),
            folded: Vec::new(),
        }
    }

    /// Set a variable (1-indexed) in this row
    #[inline]
    pub fn set(&mut self, var_idx: usize) {
        if var_idx < self.num_vars {
            let word = var_idx / 64;
            let bit = var_idx % 64;
            self.bits[word] |= 1u64 << bit;
        }
    }

    /// Clear a variable from this row
    #[inline]
    pub fn clear(&mut self, var_idx: usize) {
        if var_idx < self.num_vars {
            let word = var_idx / 64;
            let bit = var_idx % 64;
            self.bits[word] &= !(1u64 << bit);
        }
    }

    /// Check if a variable is set
    #[inline]
    pub fn is_set(&self, var_idx: usize) -> bool {
        if var_idx < self.num_vars {
            let word = var_idx / 64;
            let bit = var_idx % 64;
            (self.bits[word] & (1u64 << bit)) != 0
        } else {
            false
        }
    }

    /// XOR this row with another row
    pub(crate) fn xor_with(&mut self, other: &GF2Row) {
        for (a, b) in self.bits.iter_mut().zip(other.bits.iter()) {
            *a ^= *b;
        }
        self.rhs ^= other.rhs;
        // Source tracking is capped: through Gaussian reduce chains the
        // accumulated lists grow Fibonacci-exponentially (measured
        // 2026-09-05: a 373-constraint build spent 7.8 s in these copies –
        // the row bit-ops themselves are nanoseconds).  Nothing consumes
        // `sources` today (this module is newly wired); when a reason
        // consumer lands it must either derive reasons from the row ids
        // directly or grow this cap deliberately.
        const SOURCE_CAP: usize = 64;
        if self.sources.len() < SOURCE_CAP {
            let room = SOURCE_CAP - self.sources.len();
            self.sources
                .extend_from_slice(&other.sources[..room.min(other.sources.len())]);
        }
    }

    /// Check if this row is all zeros (empty constraint)
    pub fn is_zero(&self) -> bool {
        self.bits.iter().all(|&w| w == 0)
    }

    /// Count number of variables (popcount)
    pub(crate) fn popcount(&self) -> usize {
        self.bits.iter().map(|w| w.count_ones() as usize).sum()
    }

    /// Find the first (lowest index) set variable
    pub fn first_set(&self) -> Option<usize> {
        for (word_idx, &word) in self.bits.iter().enumerate() {
            if word != 0 {
                return Some(word_idx * 64 + word.trailing_zeros() as usize);
            }
        }
        None
    }

    /// Get all set variable indices
    pub fn get_vars(&self) -> Vec<usize> {
        let mut vars = Vec::new();
        for (word_idx, &word) in self.bits.iter().enumerate() {
            let mut w = word;
            let base = word_idx * 64;
            while w != 0 {
                let bit = w.trailing_zeros() as usize;
                vars.push(base + bit);
                w &= w - 1; // Clear lowest bit
            }
        }
        vars
    }
}

/// Record of a single `GF2Matrix::propagate` call's mutations, needed to
/// undo them when the corresponding assignment is later retracted
/// (backtracked) by the SAT solver.
#[derive(Debug, Clone)]
struct PropagateUndo {
    /// The variable that was propagated.
    var: Var,
    /// The value it was propagated to (needed to know whether `rhs` was
    /// flipped and must be flipped back).
    value: bool,
    /// Row indices that had `var`'s column cleared by this call. Rows are
    /// never removed or reordered once pushed, so these indices remain
    /// valid for the lifetime of the matrix.
    touched_rows: Vec<usize>,
}

/// GF(2) matrix for efficient Gaussian elimination
#[derive(Debug, Clone)]
pub(crate) struct GF2Matrix {
    /// Rows of the matrix
    rows: Vec<GF2Row>,
    /// Number of variables
    num_vars: usize,
    /// Variable to column index mapping
    var_to_col: HashMap<Var, usize>,
    /// Column index to variable mapping
    col_to_var: Vec<Var>,
    /// Pivot row for each column (-1 if none)
    pivots: Vec<Option<usize>>,
    /// Row occurrence lists per column: which stored rows contain the
    /// column (built at row insertion).  `propagate` touches exactly
    /// these instead of scanning every row – measured 2026-09-05: with a
    /// 17k-row matrix the full scan made every assigned literal O(rows)
    /// and the in-search integration wall-bound (summle/mp TO'd at the
    /// cap with *fewer* conflicts than their baselines).
    col_rows: Vec<Vec<usize>>,
    /// Undo trail for `propagate`, one entry per call, in call order.
    /// `undo_propagate` pops it LIFO, mirroring how the SAT solver
    /// backtracks its own assignment trail.
    undo_stack: Vec<PropagateUndo>,
}

impl GF2Matrix {
    /// Create a new GF(2) matrix
    pub fn new() -> Self {
        Self {
            rows: Vec::new(),
            num_vars: 0,
            var_to_col: HashMap::new(),
            col_to_var: Vec::new(),
            pivots: Vec::new(),
            col_rows: Vec::new(),
            undo_stack: Vec::new(),
        }
    }

    /// Whether `var` participates in any constraint of the matrix.
    pub fn contains_var(&self, var: Var) -> bool {
        self.var_to_col.contains_key(&var)
    }

    /// Register a variable and get its column index
    pub fn register_var(&mut self, var: Var) -> usize {
        if let Some(&col) = self.var_to_col.get(&var) {
            return col;
        }
        let col = self.num_vars;
        self.var_to_col.insert(var, col);
        self.col_to_var.push(var);
        self.pivots.push(None);
        self.col_rows.push(Vec::new());
        self.num_vars += 1;
        col
    }

    /// Add a constraint to the matrix
    pub fn add_constraint(&mut self, vars: &[Var], rhs: bool, source_id: usize) -> XorAddResult {
        // First ensure all variables are registered
        for &var in vars {
            self.register_var(var);
        }

        // Create row
        let mut row = GF2Row::new(self.num_vars);
        for &var in vars {
            if let Some(&col) = self.var_to_col.get(&var) {
                row.set(col);
            }
        }
        row.rhs = rhs;
        row.sources.push(source_id);

        // Reduce with existing rows
        self.reduce_row(&mut row)
    }

    /// Reduce a row using existing pivots
    fn reduce_row(&mut self, row: &mut GF2Row) -> XorAddResult {
        // Extend row if needed
        if row.bits.len() < self.num_vars.div_ceil(64) {
            row.bits.resize(self.num_vars.div_ceil(64), 0);
            row.num_vars = self.num_vars;
        }

        let pivot_col = loop {
            let first = match row.first_set() {
                Some(f) => f,
                None => {
                    // Row became zero
                    if row.rhs {
                        return XorAddResult::Conflict {
                            #[cfg(test)]
                            sources: row.sources.clone(),
                            folded: Vec::new(),
                        };
                    }
                    return XorAddResult::Redundant;
                }
            };

            if let Some(pivot_row) = self.pivots.get(first).and_then(|p| *p) {
                row.xor_with(&self.rows[pivot_row]);
            } else {
                // Found a new pivot
                break first;
            }
        };

        // Check for unit constraint
        if row.popcount() == 1 {
            let var = self.col_to_var[pivot_col];
            let value = row.rhs;
            return XorAddResult::Unit {
                var,
                value,
                #[cfg(test)]
                sources: row.sources.clone(),
                folded: Vec::new(),
            };
        }

        // Add as new row with pivot
        let row_idx = self.rows.len();
        self.pivots[pivot_col] = Some(row_idx);
        for c in row.get_vars() {
            self.col_rows[c].push(row_idx);
        }
        self.rows.push(row.clone());

        XorAddResult::Added
    }

    /// Back-substitute an assignment to find implied units.
    ///
    /// This destructively folds `var`'s value into every row that mentions
    /// it (clearing the column and, if `value` is true, flipping `rhs`).
    /// That mutation is only valid for as long as `var` stays assigned to
    /// `value` on the live SAT trail; when the solver later backtracks past
    /// this assignment, [`Self::undo_propagate`] must be called (once, in
    /// exact LIFO order relative to other `propagate` calls) to restore the
    /// affected rows – otherwise the matrix silently keeps reasoning as if
    /// a retracted (or now differently-valued) assignment still held,
    /// producing wrong unit/conflict results for the rest of the search.
    /// Every call – even one for an unregistered variable that touches no
    /// rows – pushes an undo-trail entry, so `undo_propagate` calls stay in
    /// 1:1 lockstep with `propagate` calls regardless of how many rows (if
    /// any) were actually touched.
    pub fn propagate(&mut self, var: Var, value: bool) -> Vec<XorAddResult> {
        let mut results = Vec::new();

        let Some(&col) = self.var_to_col.get(&var) else {
            self.undo_stack.push(PropagateUndo {
                var,
                value,
                touched_rows: Vec::new(),
            });
            return results;
        };

        let mut touched_rows = Vec::new();

        // Update all rows containing this variable (occurrence-indexed –
        // stored rows never change after insertion, so `col_rows` stays
        // exact; folds clear bits transiently, but the undo restores them
        // before any new insertion could observe a stale list).
        let row_idxs: Vec<usize> = self.col_rows[col].clone();
        for row_idx in row_idxs {
            let row = &mut self.rows[row_idx];
            {
                touched_rows.push(row_idx);
                row.clear(col);
                if value {
                    row.rhs = !row.rhs;
                }
                row.folded.push((col, value));

                // Read the first column once; None is exactly a zero row.
                match row.first_set() {
                    None if row.rhs => {
                        let folded = row
                            .folded
                            .iter()
                            .map(|&(c, v)| (self.col_to_var[c], v))
                            .collect();
                        results.push(XorAddResult::Conflict {
                            #[cfg(test)]
                            sources: row.sources.clone(),
                            folded,
                        });
                    }
                    Some(var_idx) if row.popcount() == 1 => {
                        let implied_var = self.col_to_var[var_idx];
                        let implied_value = row.rhs;
                        let folded = row
                            .folded
                            .iter()
                            .map(|&(c, v)| (self.col_to_var[c], v))
                            .collect();
                        results.push(XorAddResult::Unit {
                            var: implied_var,
                            value: implied_value,
                            #[cfg(test)]
                            sources: row.sources.clone(),
                            folded,
                        });
                    }
                    None | Some(_) => {}
                }
            }
        }

        self.undo_stack.push(PropagateUndo {
            var,
            value,
            touched_rows,
        });

        results
    }

    /// Undo the most recently applied `propagate` call, restoring the rows
    /// it touched to their pre-propagation state: re-setting the
    /// propagated variable's column bit in each affected row and, if the
    /// propagated value was `true`, flipping `rhs` back.
    ///
    /// Must be called in the same LIFO order the SAT solver backtracks its
    /// trail (undo the most recently propagated assignment first, mirroring
    /// `Solver`'s own phase-saving backtrack) – `propagate` destructively
    /// folds each assignment's effect into the matrix rows, so calling this
    /// out of order (or skipping an entry) would leave rows reflecting a
    /// mix of assignments that never coexisted on the trail.
    ///
    /// Returns the `(Var, bool)` that was undone, or `None` if the undo
    /// trail is empty.
    pub(crate) fn undo_propagate(&mut self) -> Option<(Var, bool)> {
        let entry = self.undo_stack.pop()?;

        if let Some(&col) = self.var_to_col.get(&entry.var) {
            for &row_idx in entry.touched_rows.iter().rev() {
                let row = &mut self.rows[row_idx];
                if entry.value {
                    row.rhs = !row.rhs;
                }
                row.set(col);
                // Pop this call's fold record (one push per touched row).
                row.folded.pop();
            }
        }

        Some((entry.var, entry.value))
    }

    /// Number of `propagate` calls that can currently be undone.
    #[must_use]
    #[cfg(test)]
    pub(crate) fn undo_depth(&self) -> usize {
        self.undo_stack.len()
    }

    /// Get the number of rows
    #[cfg(test)]
    pub fn num_rows(&self) -> usize {
        self.rows.len()
    }

    /// Get the number of variables
    #[cfg(test)]
    pub fn num_vars(&self) -> usize {
        self.num_vars
    }
}

impl Default for GF2Matrix {
    fn default() -> Self {
        Self::new()
    }
}

/// Result of adding an XOR constraint
#[derive(Debug, Clone)]
pub(crate) enum XorAddResult {
    /// Constraint was added successfully
    Added,
    /// Constraint was redundant
    Redundant,
    /// Found a unit implication (variable, value, reason sources, and
    /// the row's folded literals as (variable, assigned-value) – the
    /// material for the entailed reason clause).  The reason sources are
    /// read by the crate's tests alone (`XorPropagator`, behind
    /// `cfg(test)`): the solver's own XOR driver builds its reasons
    /// elsewhere, so they are kept for the tests only.
    Unit {
        /// The implied variable.
        var: Var,
        /// Its implied value.
        value: bool,
        /// The row's reason sources.
        #[cfg(test)]
        sources: Vec<usize>,
        /// The row's folded literals as (variable, assigned-value).
        folded: Vec<(Var, bool)>,
    },
    /// Found a conflict (reason sources, and the row's folded literals –
    /// a falsified row is fully folded, so these are exactly the trail
    /// literals whose negation forms the entailed conflict clause).
    Conflict {
        /// The row's reason sources (read by the tests alone).
        #[cfg(test)]
        sources: Vec<usize>,
        /// The trail literals whose negation forms the conflict clause.
        folded: Vec<(Var, bool)>,
    },
}

/// Represents an XOR constraint: x1 ⊕ x2 ⊕ ... ⊕ xn = rhs
#[derive(Debug, Clone)]
pub(crate) struct XorConstraint {
    /// Variables in the XOR constraint
    pub vars: Vec<Var>,
    /// Right-hand side (true or false)
    pub rhs: bool,
    /// Original clause IDs that form this XOR constraint
    pub source_clauses: Vec<ClauseId>,
}

impl XorConstraint {
    /// Create a new XOR constraint
    pub fn new(vars: Vec<Var>, rhs: bool) -> Self {
        Self {
            vars,
            rhs,
            source_clauses: Vec::new(),
        }
    }

    /// Get the number of variables
    #[cfg(test)]
    pub fn len(&self) -> usize {
        self.vars.len()
    }

    /// Check if empty
    #[cfg(test)]
    pub fn is_empty(&self) -> bool {
        self.vars.is_empty()
    }

    /// Substitute a variable with a value
    #[cfg(test)]
    pub fn substitute(&mut self, var: Var, value: bool) {
        if let Some(pos) = self.vars.iter().position(|&v| v == var) {
            self.vars.remove(pos);
            if value {
                self.rhs = !self.rhs;
            }
        }
    }

    /// Add (XOR) another constraint to this one
    #[cfg(test)]
    pub(crate) fn xor_with(&mut self, other: &XorConstraint) {
        // XOR the RHS
        self.rhs ^= other.rhs;

        // XOR the variables (symmetric difference)
        let mut var_set: HashSet<Var> = self.vars.iter().copied().collect();
        for &var in &other.vars {
            if var_set.contains(&var) {
                var_set.remove(&var);
            } else {
                var_set.insert(var);
            }
        }

        self.vars = var_set.into_iter().collect();
        self.vars.sort_unstable();

        // Merge source clauses
        self.source_clauses.extend_from_slice(&other.source_clauses);
    }

    /// Normalize the constraint (ensure first variable has positive polarity)
    #[cfg(test)]
    pub fn normalize(&mut self) {
        if !self.vars.is_empty() {
            // Sort variables for canonical form
            self.vars.sort_unstable();
        }
    }
}

/// XOR constraint manager with Gaussian elimination
#[cfg(test)]
pub(crate) struct XorManager {
    /// XOR constraints
    constraints: Vec<XorConstraint>,
    /// Variable to constraint mapping
    var_to_constraints: HashMap<Var, Vec<usize>>,
    /// Detected unit XOR constraints
    units: Vec<(Var, bool)>,
    /// Detected conflicts
    has_conflict: bool,
}

#[cfg(test)]
impl XorManager {
    /// Create a new XOR manager
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            constraints: Vec::new(),
            var_to_constraints: HashMap::new(),
            units: Vec::new(),
            has_conflict: false,
        }
    }

    /// Add an XOR constraint
    #[cfg(test)]
    pub fn add_constraint(&mut self, mut constraint: XorConstraint) {
        constraint.normalize();

        // Check for trivial cases
        if constraint.is_empty() {
            if constraint.rhs {
                // 0 = 1, conflict
                self.has_conflict = true;
            }
            // 0 = 0 is trivially satisfied
            return;
        }

        if constraint.len() == 1 {
            // Unit constraint
            self.units.push((constraint.vars[0], constraint.rhs));
            return;
        }

        // Add to var mapping
        for &var in &constraint.vars {
            self.var_to_constraints
                .entry(var)
                .or_default()
                .push(self.constraints.len());
        }

        self.constraints.push(constraint);
    }

    /// Perform Gaussian elimination
    #[cfg(test)]
    pub fn eliminate(&mut self) {
        let mut row = 0;
        let mut col = 0;

        // Collect all variables
        let mut all_vars: HashSet<Var> = HashSet::new();
        for constraint in &self.constraints {
            all_vars.extend(constraint.vars.iter().copied());
        }
        let mut vars: Vec<Var> = all_vars.into_iter().collect();
        vars.sort_unstable();

        while row < self.constraints.len() && col < vars.len() {
            let var = vars[col];

            // Find pivot row
            let pivot = self.find_pivot(row, var);

            if let Some(pivot_row) = pivot {
                // Swap rows if needed
                if pivot_row != row {
                    self.constraints.swap(row, pivot_row);
                }

                // Eliminate variable from other rows
                let pivot_constraint = self.constraints[row].clone();
                for i in 0..self.constraints.len() {
                    if i != row && self.constraints[i].vars.contains(&var) {
                        self.constraints[i].xor_with(&pivot_constraint);
                        self.constraints[i].normalize();

                        // Check for new units or conflicts
                        if self.constraints[i].is_empty() {
                            if self.constraints[i].rhs {
                                self.has_conflict = true;
                                return;
                            }
                        } else if self.constraints[i].len() == 1 {
                            self.units
                                .push((self.constraints[i].vars[0], self.constraints[i].rhs));
                        }
                    }
                }

                row += 1;
            }

            col += 1;
        }

        // Remove trivial constraints
        self.constraints.retain(|c| !c.is_empty() && c.len() > 1);
    }

    /// Find a pivot row for the given variable
    #[cfg(test)]
    fn find_pivot(&self, start_row: usize, var: Var) -> Option<usize> {
        (start_row..self.constraints.len()).find(|&i| self.constraints[i].vars.contains(&var))
    }

    /// Get unit constraints
    #[cfg(test)]
    pub(crate) fn get_units(&self) -> &[(Var, bool)] {
        &self.units
    }

    /// Check if there's a conflict
    #[cfg(test)]
    pub fn has_conflict(&self) -> bool {
        self.has_conflict
    }
}

#[cfg(test)]
impl Default for XorManager {
    fn default() -> Self {
        Self::new()
    }
}

/// Smallest XOR arity a [`XorDetector`] can recognize.
///
/// The CNF encoding of an XOR over `n` variables consists of `2^(n-1)`
/// clauses. `n == 0` makes that exponent underflow, and `n == 1` describes a
/// unit clause rather than an XOR, so 2 is the smallest meaningful arity.
pub(crate) const MIN_XOR_SIZE: usize = 2;

/// Largest XOR arity a [`XorDetector`] can recognize.
///
/// `2^(n-1)` must be a representable clause count, so `n - 1` has to stay
/// below the width of `usize`; 32 keeps `1usize << (n - 1)` well-defined on
/// 32-bit targets as well. An XOR over 32 variables already implies 2^31
/// clauses, far beyond anything a detector will encounter.
pub(crate) const MAX_XOR_SIZE: usize = 32;

/// XOR clause detector
pub(crate) struct XorDetector {
    /// Minimum XOR size to detect, always within
    /// `MIN_XOR_SIZE..=MAX_XOR_SIZE`
    min_xor_size: usize,
    /// Maximum XOR size to detect, always within
    /// `MIN_XOR_SIZE..=MAX_XOR_SIZE`
    max_xor_size: usize,
}

impl XorDetector {
    /// Create a new XOR detector, clamping the sizes to the supported range
    ///
    /// Sizes outside `MIN_XOR_SIZE..=MAX_XOR_SIZE` are clamped rather than
    /// accepted verbatim: a size of 0 used to underflow `size - 1` and a size
    /// above 64 used to overflow the `1 << (size - 1)` shift, both reachable
    /// from this public constructor. Use [`XorDetector::try_new`] when the
    /// caller wants the out-of-range request reported instead of adjusted.
    pub fn new(min_size: usize, max_size: usize) -> Self {
        Self {
            min_xor_size: min_size.clamp(MIN_XOR_SIZE, MAX_XOR_SIZE),
            max_xor_size: max_size.clamp(MIN_XOR_SIZE, MAX_XOR_SIZE),
        }
    }

    /// Create a new XOR detector, rejecting unsupported sizes
    ///
    /// Returns `None` when either bound falls outside
    /// `MIN_XOR_SIZE..=MAX_XOR_SIZE`, or when `min_size > max_size` (which
    /// would silently detect nothing at all).
    #[cfg(test)]
    pub fn try_new(min_size: usize, max_size: usize) -> Option<Self> {
        let supported = MIN_XOR_SIZE..=MAX_XOR_SIZE;
        if !supported.contains(&min_size) || !supported.contains(&max_size) || min_size > max_size {
            return None;
        }
        Some(Self {
            min_xor_size: min_size,
            max_xor_size: max_size,
        })
    }

    /// The smallest XOR arity this detector looks for
    #[cfg(test)]
    pub fn min_size(&self) -> usize {
        self.min_xor_size
    }

    /// The largest XOR arity this detector looks for
    #[cfg(test)]
    pub fn max_size(&self) -> usize {
        self.max_xor_size
    }

    /// Number of clauses a CNF encoding of an `size`-ary XOR must have
    ///
    /// `None` for a size this detector does not support, which is what keeps
    /// the `1 << (size - 1)` shift below in range.
    fn expected_clause_count(size: usize) -> Option<usize> {
        if !(MIN_XOR_SIZE..=MAX_XOR_SIZE).contains(&size) {
            return None;
        }
        Some(1usize << (size - 1))
    }

    /// Detect XOR constraints from clauses
    /// An XOR constraint x1 ⊕ x2 ⊕ ... ⊕ xn = rhs is represented as 2^(n-1) clauses
    /// whose negative-literal parity encodes the rhs: every clause of the encoding
    /// has the same parity of negative literals, equal to `1 - rhs`.
    /// For example, x1 ⊕ x2 = 1 is represented as:
    ///   (x1 ∨ x2) ∧ (¬x1 ∨ ¬x2)
    /// (each clause has an even number of negatives ⇒ parity 0 ⇒ rhs = 1), while
    /// x1 ⊕ x2 = 0 is represented as (¬x1 ∨ x2) ∧ (x1 ∨ ¬x2) (odd parity ⇒ rhs = 0).
    pub(crate) fn detect_xor(&self, clauses: &[(Vec<Lit>, ClauseId)]) -> Vec<XorConstraint> {
        let mut xor_constraints = Vec::new();
        let mut used_clauses: HashSet<ClauseId> = HashSet::new();

        // Try to find XOR patterns for different sizes
        for size in self.min_xor_size..=self.max_xor_size {
            let xors = self.detect_xor_of_size(clauses, size, &used_clauses);
            for xor in xors {
                for &clause_id in &xor.source_clauses {
                    used_clauses.insert(clause_id);
                }
                xor_constraints.push(xor);
            }
        }

        xor_constraints
    }

    /// Detect XOR constraints of a specific size
    fn detect_xor_of_size(
        &self,
        clauses: &[(Vec<Lit>, ClauseId)],
        size: usize,
        used_clauses: &HashSet<ClauseId>,
    ) -> Vec<XorConstraint> {
        let mut result = Vec::new();

        // Sizes outside the supported range have no valid encoding to look
        // for; `size == 0` in particular used to underflow `size - 1` below.
        let Some(expected_clauses) = Self::expected_clause_count(size) else {
            return result;
        };

        // Group clauses by their variables (ignoring polarity)
        let mut clause_groups: HashMap<Vec<Var>, Vec<(Vec<bool>, ClauseId)>> = HashMap::new();

        for (lits, clause_id) in clauses {
            if used_clauses.contains(clause_id) {
                continue;
            }

            if lits.len() != size {
                continue;
            }

            let mut vars: Vec<Var> = lits.iter().map(|l| l.var()).collect();
            vars.sort_unstable();

            let polarities: Vec<bool> = {
                let mut v = vars.clone();
                let mut p = Vec::new();
                for lit in lits {
                    if let Some(pos) = v.iter().position(|&x| x == lit.var()) {
                        p.push(lit.is_pos());
                        v.remove(pos);
                    }
                }
                p
            };

            clause_groups
                .entry(vars)
                .or_default()
                .push((polarities, *clause_id));
        }

        // Check if clause groups form XOR constraints.  In the order of
        // the variable sets, never the map's: a `HashMap` is seeded per
        // process, so its iteration order differs from one run to the next,
        // and the XOR gates would reach the gate-congruence closure in an
        // order no two runs share.  Without a tracer the closure's result
        // does not depend on it; under a DRAT tracer every fact is a clause
        // added in event order, so the database and the search after it did
        // (#226: the same file, a different trajectory every run).
        let mut clause_groups: Vec<(Vec<Var>, Vec<(Vec<bool>, ClauseId)>)> =
            clause_groups.into_iter().collect();
        clause_groups.sort_by(|a, b| a.0.cmp(&b.0));
        for (vars, polarity_groups) in clause_groups {
            if polarity_groups.len() != expected_clauses {
                continue;
            }

            // Verify this is a valid XOR encoding
            if self.is_valid_xor_encoding(&polarity_groups, size)
                && let Some(rhs) = Self::compute_xor_rhs(&polarity_groups)
            {
                let mut xor = XorConstraint::new(vars, rhs);
                xor.source_clauses = polarity_groups.iter().map(|(_, id)| *id).collect();
                result.push(xor);
            }
        }

        result
    }

    /// Check if polarity groups form a valid XOR encoding
    fn is_valid_xor_encoding(
        &self,
        polarity_groups: &[(Vec<bool>, ClauseId)],
        size: usize,
    ) -> bool {
        // For a valid XOR encoding, we need exactly 2^(n-1) clauses. An
        // unsupported size has no such count, so nothing can be valid at it.
        let Some(expected_clauses) = Self::expected_clause_count(size) else {
            return false;
        };
        if polarity_groups.len() != expected_clauses {
            return false;
        }

        // Check that we have the right distribution of polarities
        let mut polarity_set: HashSet<Vec<bool>> = HashSet::new();
        for (polarities, _) in polarity_groups {
            if !polarity_set.insert(polarities.clone()) {
                return false; // Duplicate clause
            }
        }

        // For a valid XOR encoding, all clauses should have the same parity
        // of negative literals (all even or all odd)
        let Some((first_polarities, rest)) = polarity_groups.split_first() else {
            return false;
        };
        let first_parity = first_polarities.0.iter().filter(|&&p| !p).count() % 2;

        for (polarities, _) in rest {
            let neg_count = polarities.iter().filter(|&&p| !p).count();
            if neg_count % 2 != first_parity {
                return false;
            }
        }

        true
    }

    /// Compute XOR RHS from polarity groups
    ///
    /// `None` for an empty group list, which encodes no XOR at all.
    fn compute_xor_rhs(polarity_groups: &[(Vec<bool>, ClauseId)]) -> Option<bool> {
        // A CNF encoding of x1 ⊕ ... ⊕ xn = c consists of clauses whose
        // negative-literal parity equals `1 - c` (every falsifying assignment
        // has parity c, so each clause forbids one parity-`1-c` assignment).
        // Hence c = 1 - parity, i.e. rhs is true exactly when the parity of
        // negatives is even.
        //
        // If all clauses have an even number of negatives, RHS = true (c = 1).
        // If all clauses have an odd number of negatives, RHS = false (c = 0).
        let (pols, _) = polarity_groups.first()?;
        let neg_count = pols.iter().filter(|&&p| !p).count();
        Some(neg_count % 2 == 0)
    }
}

impl Default for XorDetector {
    fn default() -> Self {
        Self::new(3, 6)
    }
}

/// ID for an XOR clause within the propagator
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg(test)]
pub(crate) struct XorClauseId(pub usize);

/// XOR clause for propagation with watched literals
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) struct XorClause {
    /// All variables in the XOR constraint
    vars: Vec<Var>,
    /// Right-hand side (parity)
    rhs: bool,
    /// Currently watched variable indices (within vars)
    watched: [usize; 2],
    /// Source clause IDs for conflict explanation
    sources: Vec<ClauseId>,
}

#[cfg(test)]
impl XorClause {
    /// Create a new XOR clause
    #[cfg(test)]
    pub fn new(vars: Vec<Var>, rhs: bool, sources: Vec<ClauseId>) -> Self {
        let watched = if vars.len() >= 2 {
            [0, 1]
        } else {
            [0, 0] // Single var or empty clause
        };
        Self {
            vars,
            rhs,
            watched,
            sources,
        }
    }

    /// Get watched variables
    #[cfg(test)]
    pub fn get_watched(&self) -> (Var, Option<Var>) {
        if self.vars.is_empty() {
            return (Var(0), None);
        }
        let w0 = self.vars[self.watched[0]];
        let w1 = if self.vars.len() > 1 && self.watched[0] != self.watched[1] {
            Some(self.vars[self.watched[1]])
        } else {
            None
        };
        (w0, w1)
    }
}

/// XOR propagator with watched literal scheme
#[cfg(test)]
pub(crate) struct XorPropagator {
    /// XOR clauses
    clauses: Vec<XorClause>,
    /// Mapping from variable to XOR clause indices watching it
    watches: HashMap<Var, Vec<XorClauseId>>,
    /// Current assignment (None = unassigned)
    assignment: HashMap<Var, bool>,
    /// Trail of assignments for backtracking
    trail: Vec<(Var, usize)>, // (var, decision_level)
    /// Current decision level
    decision_level: usize,
    /// Pending propagations
    pending: VecDeque<(Var, bool, Vec<ClauseId>)>,
    /// Conflict, if any
    conflict: Option<Vec<ClauseId>>,
    /// GF(2) matrix for incremental Gaussian elimination
    matrix: GF2Matrix,
    /// Statistics
    stats: XorPropagatorStats,
}

/// Statistics for XOR propagator
#[derive(Debug, Clone, Default)]
#[cfg(test)]
pub(crate) struct XorPropagatorStats {
    /// Number of propagations
    pub propagations: usize,
    /// Number of conflicts
    pub conflicts: usize,
    /// Number of XOR clauses
    pub num_clauses: usize,
    /// Number of Gaussian elimination steps
    pub gaussian_steps: usize,
}
#[cfg(test)]
impl XorPropagator {
    /// Create a new XOR propagator
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            clauses: Vec::new(),
            watches: HashMap::new(),
            assignment: HashMap::new(),
            trail: Vec::new(),
            decision_level: 0,
            pending: VecDeque::new(),
            conflict: None,
            matrix: GF2Matrix::new(),
            stats: XorPropagatorStats::default(),
        }
    }

    /// Add an XOR clause
    #[cfg(test)]
    pub fn add_clause(
        &mut self,
        vars: Vec<Var>,
        rhs: bool,
        sources: Vec<ClauseId>,
    ) -> Option<XorClauseId> {
        if vars.is_empty() {
            if rhs {
                // Empty clause with RHS=true is a conflict
                self.conflict = Some(sources);
            }
            return None;
        }

        let clause_id = XorClauseId(self.clauses.len());
        let clause = XorClause::new(vars.clone(), rhs, sources.clone());

        // Set up watches
        let (w0, w1) = clause.get_watched();
        self.watches.entry(w0).or_default().push(clause_id);
        if let Some(w1) = w1
            && w0 != w1
        {
            self.watches.entry(w1).or_default().push(clause_id);
        }

        self.clauses.push(clause);
        self.stats.num_clauses += 1;

        // Also add to GF(2) matrix for Gaussian reasoning
        match self.matrix.add_constraint(&vars, rhs, clause_id.0) {
            XorAddResult::Conflict { sources: srcs, .. } => {
                let conflict_sources: Vec<ClauseId> = srcs
                    .iter()
                    .filter_map(|&idx| self.clauses.get(idx).map(|c| c.sources.clone()))
                    .flatten()
                    .collect();
                self.conflict = Some(conflict_sources);
            }
            XorAddResult::Unit {
                var,
                value,
                sources: srcs,
                ..
            } => {
                let reason_sources: Vec<ClauseId> = srcs
                    .iter()
                    .filter_map(|&idx| self.clauses.get(idx).map(|c| c.sources.clone()))
                    .flatten()
                    .collect();
                self.pending.push_back((var, value, reason_sources));
            }
            _ => {}
        }
        self.stats.gaussian_steps += 1;

        Some(clause_id)
    }

    /// Propagate an assignment
    #[cfg(test)]
    pub fn propagate(&mut self, var: Var, value: bool, level: usize) -> PropagateResult {
        if self.conflict.is_some() {
            return PropagateResult::Conflict;
        }

        // Record assignment
        self.assignment.insert(var, value);
        self.trail.push((var, level));
        self.decision_level = level;

        // Propagate in GF(2) matrix
        let matrix_results = self.matrix.propagate(var, value);
        for result in matrix_results {
            match result {
                XorAddResult::Conflict { sources: srcs, .. } => {
                    let conflict_sources: Vec<ClauseId> = srcs
                        .iter()
                        .filter_map(|&idx| self.clauses.get(idx).map(|c| c.sources.clone()))
                        .flatten()
                        .collect();
                    self.conflict = Some(conflict_sources);
                    self.stats.conflicts += 1;
                    return PropagateResult::Conflict;
                }
                XorAddResult::Unit {
                    var: implied_var,
                    value: implied_value,
                    sources: srcs,
                    ..
                } => {
                    if let Some(&existing) = self.assignment.get(&implied_var) {
                        if existing != implied_value {
                            // Conflict!
                            let conflict_sources: Vec<ClauseId> = srcs
                                .iter()
                                .filter_map(|&idx| self.clauses.get(idx).map(|c| c.sources.clone()))
                                .flatten()
                                .collect();
                            self.conflict = Some(conflict_sources.clone());
                            self.stats.conflicts += 1;
                            return PropagateResult::Conflict;
                        }
                        // Already assigned with same value, skip
                    } else {
                        let reason_sources: Vec<ClauseId> = srcs
                            .iter()
                            .filter_map(|&idx| self.clauses.get(idx).map(|c| c.sources.clone()))
                            .flatten()
                            .collect();
                        self.pending
                            .push_back((implied_var, implied_value, reason_sources));
                    }
                }
                _ => {}
            }
        }

        // Process watched literal propagation
        if let Some(watch_list) = self.watches.get(&var).cloned() {
            for clause_id in watch_list {
                if let Some(result) = self.propagate_clause(clause_id) {
                    match result {
                        PropagateResult::Conflict => {
                            self.stats.conflicts += 1;
                            return PropagateResult::Conflict;
                        }
                        PropagateResult::Propagated => {
                            // Continue processing
                        }
                        PropagateResult::None => {}
                    }
                }
            }
        }

        self.stats.propagations += 1;
        PropagateResult::None
    }

    /// Propagate a specific XOR clause
    #[cfg(test)]
    fn propagate_clause(&mut self, clause_id: XorClauseId) -> Option<PropagateResult> {
        let clause = self.clauses.get(clause_id.0)?;
        let vars = clause.vars.clone();
        let rhs = clause.rhs;
        let sources = clause.sources.clone();

        // Count assigned and unassigned variables
        let mut assigned_count = 0;
        let mut unassigned_var = None;
        let mut parity = rhs;

        for &var in &vars {
            if let Some(&value) = self.assignment.get(&var) {
                assigned_count += 1;
                if value {
                    parity = !parity;
                }
            } else {
                unassigned_var = Some(var);
            }
        }

        if assigned_count == vars.len() {
            // All assigned - check for conflict
            if parity {
                self.conflict = Some(sources);
                return Some(PropagateResult::Conflict);
            }
            return Some(PropagateResult::None);
        }

        if assigned_count == vars.len() - 1 {
            // Unit propagation
            if let Some(var) = unassigned_var {
                // The unassigned variable must take the parity value
                let value = parity;
                self.pending.push_back((var, value, sources.clone()));
                return Some(PropagateResult::Propagated);
            }
        }

        Some(PropagateResult::None)
    }

    /// Get and clear pending propagations
    #[cfg(test)]
    pub(crate) fn get_pending(&mut self) -> Vec<(Var, bool, Vec<ClauseId>)> {
        self.pending.drain(..).collect()
    }

    /// Check if there's a conflict
    #[cfg(test)]
    pub fn has_conflict(&self) -> bool {
        self.conflict.is_some()
    }

    /// Backtrack to a given level
    #[cfg(test)]
    pub fn backtrack(&mut self, level: usize) {
        // Remove assignments above the given level
        while let Some(&(var, var_level)) = self.trail.last() {
            if var_level <= level {
                break;
            }
            self.assignment.remove(&var);
            self.trail.pop();

            // Undo this assignment's effect on the GF(2) matrix.
            // `GF2Matrix::propagate` destructively folds each assignment
            // into its rows (clearing the variable's column and flipping
            // `rhs`); without this, the matrix would keep reflecting a
            // retracted assignment after backtracking, producing wrong
            // unit/conflict results the next time the solver explores a
            // different branch. `propagate` and `undo_propagate` are
            // 1:1 (one undo-trail entry per propagate call, even when no
            // rows were touched), so popping once per retracted trail
            // entry here stays in exact lockstep.
            if let Some((undone_var, _)) = self.matrix.undo_propagate() {
                debug_assert_eq!(
                    undone_var, var,
                    "GF2Matrix undo stack desynchronized from XorPropagator trail"
                );
            }
        }
        self.decision_level = level;
        self.conflict = None;
    }

    /// Get statistics
    #[cfg(test)]
    pub fn stats(&self) -> &XorPropagatorStats {
        &self.stats
    }
}
#[cfg(test)]
impl Default for XorPropagator {
    fn default() -> Self {
        Self::new()
    }
}

/// Result of propagation
#[derive(Debug, Clone)]
#[cfg(test)]
pub(crate) enum PropagateResult {
    /// No propagation
    None,
    /// Propagated a unit (kept in the propagator's pending queue, with its reason)
    Propagated,
    /// Conflict detected (kept as the propagator's conflict)
    Conflict,
}

/// XOR subsumption checker
#[cfg(test)]
pub(crate) struct XorSubsumption {
    /// Signature map used purely as a fast *pre-filter* for candidate
    /// lookup: two constraints with different signatures can never be a
    /// subset/superset match (the signature is a linear function of the
    /// variable set), but two constraints with the *same* signature are not
    /// guaranteed to be related – a 64-bit XOR fingerprint collides
    /// whenever the same bit position is touched an even number of times
    /// (e.g. `Var(0)` and `Var(64)` both map to bit 0), so an unrelated
    /// variable set can share a signature by chance. Every candidate pulled
    /// from this map is therefore re-verified against its real, stored
    /// variable set in [`Self::find_subsumed`] before being reported.
    signatures: HashMap<u64, Vec<usize>>,
    /// The actual variable set for each registered constraint index, needed
    /// to verify (rather than merely guess from the lossy signature)
    /// whether a candidate is genuinely subsumed.
    var_sets: HashMap<usize, HashSet<Var>>,
}

#[cfg(test)]
impl XorSubsumption {
    /// Create a new subsumption checker
    #[cfg(test)]
    pub fn new() -> Self {
        Self {
            signatures: HashMap::new(),
            var_sets: HashMap::new(),
        }
    }

    /// Compute signature of an XOR constraint
    #[cfg(test)]
    fn compute_signature(vars: &[Var]) -> u64 {
        let mut sig = 0u64;
        for var in vars {
            sig ^= 1u64 << (var.0 as usize % 64);
        }
        sig
    }

    /// Add constraint for subsumption checking
    #[cfg(test)]
    pub fn add(&mut self, idx: usize, vars: &[Var]) {
        let sig = Self::compute_signature(vars);
        self.signatures.entry(sig).or_default().push(idx);
        self.var_sets.insert(idx, vars.iter().copied().collect());
    }

    /// Find previously-registered constraints subsumed by a constraint over
    /// `vars`.
    ///
    /// Mirrors CNF clause subsumption: an existing constraint at index
    /// `idx` is subsumed by (i.e. rendered redundant by) `vars` when
    /// `vars`'s variable set is a subset of `idx`'s registered variable set
    /// – `vars` is at least as general, so `idx` need not be kept
    /// separately. Every signature-bucket candidate is checked against its
    /// *real* stored variable set (see the `signatures` field doc) before
    /// being reported, so this never returns an unverified hash collision
    /// as if it were a genuine subsumption.
    ///
    /// Note this can only find matches whose variable sets share the same
    /// 64-bit signature – in practice this reliably covers exact-duplicate
    /// variable sets (always same signature) plus the rare deliberate
    /// signature collision, but is not a full O(n) subset scan against
    /// every registered constraint.
    #[cfg(test)]
    pub(crate) fn find_subsumed(&self, vars: &[Var]) -> Vec<usize> {
        let sig = Self::compute_signature(vars);
        let query: HashSet<Var> = vars.iter().copied().collect();
        let mut subsumed = Vec::new();

        // Check constraints with matching signature
        if let Some(candidates) = self.signatures.get(&sig) {
            for &idx in candidates {
                // Re-verify against the real variable set: the signature
                // alone cannot distinguish a genuine subset relationship
                // from an unrelated hash collision.
                if let Some(existing_vars) = self.var_sets.get(&idx)
                    && query.is_subset(existing_vars)
                {
                    subsumed.push(idx);
                }
            }
        }

        subsumed
    }
}

#[cfg(test)]
impl Default for XorSubsumption {
    fn default() -> Self {
        Self::new()
    }
}

/// XOR strengthening: eliminate variables that appear in exactly two XOR constraints
#[cfg(test)]
pub(crate) struct XorStrengthening;

#[cfg(test)]
impl XorStrengthening {
    /// Apply XOR strengthening
    /// Returns new XOR constraints after eliminating variables
    #[cfg(test)]
    pub fn strengthen(constraints: &[XorConstraint]) -> Vec<XorConstraint> {
        // Count variable occurrences
        let mut var_count: HashMap<Var, Vec<usize>> = HashMap::new();
        for (idx, constraint) in constraints.iter().enumerate() {
            for &var in &constraint.vars {
                var_count.entry(var).or_default().push(idx);
            }
        }

        // Find variables that appear in exactly two constraints
        let mut to_eliminate: Vec<(Var, usize, usize)> = Vec::new();
        for (var, occurrences) in &var_count {
            if occurrences.len() == 2 {
                to_eliminate.push((*var, occurrences[0], occurrences[1]));
            }
        }

        if to_eliminate.is_empty() {
            return constraints.to_vec();
        }

        let mut result: Vec<XorConstraint> = constraints.to_vec();
        let mut removed: HashSet<usize> = HashSet::new();

        for (var, idx1, idx2) in to_eliminate {
            if removed.contains(&idx1) || removed.contains(&idx2) {
                continue;
            }

            // XOR the two constraints to eliminate the variable
            let mut new_constraint = result[idx1].clone();
            new_constraint.xor_with(&result[idx2]);

            // The variable should be eliminated after XOR
            if !new_constraint.vars.contains(&var) {
                // Replace first constraint with the XORed result
                result[idx1] = new_constraint;
                removed.insert(idx2);
            }
        }

        // Filter out removed constraints
        result
            .into_iter()
            .enumerate()
            .filter(|(idx, _)| !removed.contains(idx))
            .map(|(_, c)| c)
            .collect()
    }
}

#[cfg(test)]
mod tests;
