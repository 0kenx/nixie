//! Mod-2 parity lemmas: lift the parity signature of the asserted
//! integer-equality system into Boolean xor lemmas for the SAT core.
//!
//! Every ingredient is a logical consequence of the asserted integer
//! equalities and `ite` side-conditions, asserted as a ground unit lemma
//! through [`ParityHost`] / [`LemmaSink`] (ADR 0030).
//!
//! Timing: derived once per assertion generation (bumped by `assert` /
//! `assert_named` / `pop`), consumed at the next `check_core` entry – never
//! per theory check
//! (`agent/memory/studies/2026-09-06-mixed-parity-lia-equality-gap.md`).

use crate::goal::{LemmaSink, LemmaTrailEntry};
use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};
use num_rational::{BigRational, Rational64};
use num_traits::{One, ToPrimitive, Zero};
use smallvec::SmallVec;

/// Cap on recorded integer-equality rows.
const MAX_PARITY_ROWS: usize = 1024;
/// Cap on distinct columns across the recorded rows.
const MAX_PARITY_COLS: usize = 1024;
/// Cap on lemmas emitted by one derivation (each is a Tseitin chain).
const MAX_PARITY_LEMMAS: usize = 256;
/// Cap on literals in one emitted xor chain.
const MAX_PARITY_WIDTH: usize = 256;
/// Depth cap for the two-phase image evaluation.
const MAX_IMAGE_EVAL_DEPTH: u32 = 64;

/// Definition of a non-Bool `ite` fresh variable: `(cond, then_b, else_b)`
/// with both branches already substituted.
pub type IteDef = (TermId, TermId, TermId);

/// One recorded integer equality: `Σ coeff_i · term_i = rhs`, all integral.
#[derive(Debug, Clone)]
struct ParityRow {
    terms: Vec<(TermId, i64)>,
    rhs: i64,
}

/// Orchestrator view for mod-2 parity lemma derivation (ADR 0030).
pub trait ParityHost: LemmaSink {
    /// The asserted formulas, in assertion order.
    fn assertions(&self) -> &[TermId];

    /// Whether the arithmetic solver is running in integer mode.
    fn is_integer(&self) -> bool;

    /// Non-Bool `ite` definitions recorded by the encoder.
    fn ite_defs(&self) -> &FxHashMap<TermId, IteDef>;

    /// Extract linear `(term, coefficient)` pairs and exact constant from
    /// `term_id` scaled by `scale`.
    fn extract_linear_terms(
        &self,
        term_id: TermId,
        scale: Rational64,
        terms: &mut SmallVec<[(TermId, Rational64); 4]>,
        constant: &mut BigRational,
        manager: &TermManager,
        overflow: &mut bool,
    ) -> Option<()>;
}

/// Scoped state for the mod-2 parity lemma pass.
#[derive(Debug, Default)]
pub struct ParityState {
    /// Monotone counter bumped on every user-level mutation that can change
    /// the parity-lemma basis (`assert` / `assert_named` / `pop`).
    pub parity_generation: u64,
    /// Value of `parity_generation` at the last derivation.
    pub parity_last_derived: u64,
    /// Integer-equality rows harvested from the assertions, scoped by the
    /// trail (`LemmaTrailEntry::ParityScan`).
    parity_rows: Vec<ParityRow>,
    /// Number of assertions already harvested into `parity_rows`.
    parity_watermark: usize,
    /// Ground xor lemmas already emitted (hash-consed term ids), scoped by
    /// the trail (`LemmaTrailEntry::ParityLemma`).
    parity_lemmas: FxHashSet<TermId>,
}

impl ParityState {
    /// Initial empty parity state.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Advance the assertion-basis generation counter (called on assert/pop).
    pub fn bump_generation(&mut self) {
        self.parity_generation = self.parity_generation.wrapping_add(1);
    }

    /// Retract harvested parity rows and restore the assertion watermark on
    /// `pop`.
    pub fn retract_scan(&mut self, rows_len: usize, watermark: usize) {
        self.parity_rows.truncate(rows_len);
        self.parity_watermark = watermark;
    }

    /// Retract one emitted parity lemma from the dedup set on `pop`.
    pub fn retract_lemma(&mut self, term: TermId) {
        self.parity_lemmas.remove(&term);
    }

    /// Return to initial state on solver reset.
    pub fn reset(&mut self) {
        self.parity_generation = self.parity_generation.wrapping_add(1);
        self.parity_last_derived = self.parity_generation;
        self.parity_rows.clear();
        self.parity_watermark = 0;
        self.parity_lemmas.clear();
    }

    /// Derive and assert mod-2 parity lemmas if the assertion basis changed
    /// since the last derivation.
    pub fn derive_parity_lemmas(&mut self, host: &mut dyn ParityHost, manager: &mut TermManager) {
        if self.parity_generation == self.parity_last_derived {
            return;
        }
        self.parity_last_derived = self.parity_generation;
        if !host.is_integer() || host.ite_defs().is_empty() {
            return;
        }

        // ======== 1. Harvest new rows from the un-walked assertions. ========
        let mut new_rows: Vec<ParityRow> = Vec::new();
        let assertions_len = host.assertions().len();
        if self.parity_rows.len() < MAX_PARITY_ROWS {
            let start = self.parity_watermark.min(assertions_len);
            let mut stack: Vec<TermId> = host.assertions()[start..].iter().rev().copied().collect();
            while let Some(term) = stack.pop() {
                let Some(node) = manager.get(term) else {
                    continue;
                };
                match &node.kind {
                    TermKind::And(args) => {
                        stack.extend(args.iter().rev().copied());
                    }
                    TermKind::Eq(a, b)
                        if manager
                            .get(*a)
                            .is_some_and(|n| n.sort == manager.sorts.int_sort) =>
                    {
                        if self.parity_rows.len() + new_rows.len() >= MAX_PARITY_ROWS {
                            break;
                        }
                        if let Some(row) = parity_row_of(host, *a, *b, manager) {
                            new_rows.push(row);
                        }
                    }
                    _ => {}
                }
            }
        }
        if !new_rows.is_empty() {
            host.record_trail(LemmaTrailEntry::ParityScan {
                rows_len: self.parity_rows.len(),
                watermark: self.parity_watermark,
            });
            self.parity_rows.append(&mut new_rows);
        }
        self.parity_watermark = assertions_len;
        if self.parity_rows.is_empty() {
            return;
        }

        // ======== 2. Build the GF(2) system (deterministic column order). ========
        let mut col_ids: Vec<TermId> = self
            .parity_rows
            .iter()
            .flat_map(|r| r.terms.iter().map(|&(t, _)| t))
            .collect();
        col_ids.sort_unstable();
        col_ids.dedup();
        if col_ids.is_empty() || col_ids.len() > MAX_PARITY_COLS {
            return;
        }
        let col_of: FxHashMap<TermId, usize> =
            col_ids.iter().enumerate().map(|(i, &t)| (t, i)).collect();
        let mut bad = vec![false; col_ids.len()];
        let mut parity: Vec<Option<ColumnParity>> = vec![None; col_ids.len()];
        let mut good = 0usize;
        let ite_defs = host.ite_defs();
        for (i, &term) in col_ids.iter().enumerate() {
            let classified = classify_column(term, manager, ite_defs);
            if let Some(p) = classified {
                parity[i] = Some(p);
                good += 1;
            } else {
                bad[i] = true;
            }
        }
        if good == 0 {
            return;
        }
        let mut rows: Vec<Gf2Row> = Vec::with_capacity(self.parity_rows.len());
        for stored in &self.parity_rows {
            let mut support: Vec<usize> = stored
                .terms
                .iter()
                .filter(|(_, c)| c % 2 != 0)
                .filter_map(|&(t, _)| col_of.get(&t).copied())
                .collect();
            support.sort_unstable();
            support.dedup();
            rows.push(Gf2Row {
                support,
                rhs: stored.rhs % 2 != 0,
            });
        }

        // ======== 3. Eliminate non-image-determined columns. ========
        let derived = gf2_eliminate_bad_columns(rows, &bad);
        if derived.is_empty() {
            return;
        }

        // ======== 4. Translate each consequence into a ground xor lemma. ========
        let mut emitted = 0usize;
        'row: for row in derived {
            if emitted >= MAX_PARITY_LEMMAS {
                break;
            }
            let mut c = row.rhs;
            let mut lits: Vec<(TermId, bool)> = Vec::new();
            for col in row.support {
                match parity[col] {
                    Some(ColumnParity::Const(b)) => c ^= b,
                    Some(ColumnParity::Literal(t)) => lits.push((t, false)),
                    Some(ColumnParity::NegLiteral(t)) => lits.push((t, true)),
                    None => continue 'row,
                }
            }
            lits.sort_unstable();
            let mut folded: Vec<(TermId, bool)> = Vec::with_capacity(lits.len());
            let mut it = lits.into_iter().peekable();
            while let Some((t, neg)) = it.next() {
                if it.peek().is_some_and(|&(t2, _)| t2 == t) {
                    if let Some((_, neg2)) = it.next()
                        && neg != neg2
                    {
                        c ^= true;
                    }
                } else {
                    folded.push((t, neg));
                }
            }
            if folded.len() > MAX_PARITY_WIDTH {
                continue;
            }
            let lemma = build_xor_lemma(&folded, c, manager);
            if self.parity_lemmas.contains(&lemma) {
                continue;
            }
            host.record_trail(LemmaTrailEntry::ParityLemma(lemma));
            self.parity_lemmas.insert(lemma);
            host.assert_ground_lemma(lemma, manager);
            emitted += 1;
        }
    }
}

/// One GF(2) row: `⊕ support = rhs` over column indices.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Gf2Row {
    support: Vec<usize>,
    rhs: bool,
}

fn gf2_xor(row: &mut Gf2Row, other: &Gf2Row) {
    let mut merged: Vec<usize> = Vec::with_capacity(row.support.len() + other.support.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < row.support.len() && j < other.support.len() {
        match row.support[i].cmp(&other.support[j]) {
            core::cmp::Ordering::Less => {
                merged.push(row.support[i]);
                i += 1;
            }
            core::cmp::Ordering::Greater => {
                merged.push(other.support[j]);
                j += 1;
            }
            core::cmp::Ordering::Equal => {
                i += 1;
                j += 1;
            }
        }
    }
    merged.extend_from_slice(&row.support[i..]);
    merged.extend_from_slice(&other.support[j..]);
    row.support = merged;
    row.rhs ^= other.rhs;
}

fn gf2_eliminate_bad_columns(rows: Vec<Gf2Row>, bad: &[bool]) -> Vec<Gf2Row> {
    let mut pivots: Vec<Option<Gf2Row>> = vec![None; bad.len()];
    let mut out = Vec::new();
    for mut row in rows {
        loop {
            let reducible = row
                .support
                .iter()
                .copied()
                .find(|&c| bad[c] && pivots[c].is_some());
            match reducible {
                Some(col) => {
                    if let Some(pivot) = pivots[col].as_ref() {
                        gf2_xor(&mut row, pivot);
                    }
                }
                None => {
                    let install = row.support.iter().copied().find(|&c| bad[c]);
                    match install {
                        Some(col) => {
                            pivots[col] = Some(row);
                            break;
                        }
                        None => {
                            if !row.support.is_empty() || row.rhs {
                                out.push(row);
                            }
                            break;
                        }
                    }
                }
            }
        }
    }
    out
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ColumnParity {
    Const(bool),
    Literal(TermId),
    NegLiteral(TermId),
}

struct ImageEval<'a> {
    manager: &'a TermManager,
    ite_defs: &'a FxHashMap<TermId, IteDef>,
    cond: Option<TermId>,
    conflict: bool,
}

impl<'a> ImageEval<'a> {
    fn value(&mut self, term: TermId, phase: bool, depth: u32) -> Option<i128> {
        nixie_core::stack_guard!(None);
        if depth > MAX_IMAGE_EVAL_DEPTH {
            return None;
        }
        if let Some(&(cond, then_b, else_b)) = self.ite_defs.get(&term) {
            match self.cond {
                None => self.cond = Some(cond),
                Some(c) if c == cond => {}
                Some(_) => {
                    self.conflict = true;
                    return None;
                }
            }
            return self.value(if phase { then_b } else { else_b }, phase, depth + 1);
        }
        let node = self.manager.get(term)?;
        let int_sort = self.manager.sorts.int_sort;
        let v =
            match &node.kind {
                TermKind::IntConst(n) => n.to_i128()?,
                TermKind::Neg(a) => self.value(*a, phase, depth + 1)?.checked_neg()?,
                TermKind::Add(args) => {
                    let mut sum: i128 = 0;
                    for &a in args.iter() {
                        sum = sum.checked_add(self.value(a, phase, depth + 1)?)?;
                    }
                    sum
                }
                TermKind::Sub(a, b) => self
                    .value(*a, phase, depth + 1)?
                    .checked_sub(self.value(*b, phase, depth + 1)?)?,
                TermKind::Mul(args) => {
                    let mut product: i128 = 1;
                    for &a in args.iter() {
                        product = product.checked_mul(self.value(a, phase, depth + 1)?)?;
                    }
                    product
                }
                TermKind::Div(m, n) if node.sort == int_sort => {
                    let m = self.value(*m, phase, depth + 1)?;
                    let n = self.value(*n, phase, depth + 1)?;
                    if n == 0 {
                        return None;
                    }
                    m.checked_div_euclid(n)?
                }
                TermKind::Mod(m, n) if node.sort == int_sort => {
                    let m = self.value(*m, phase, depth + 1)?;
                    let n = self.value(*n, phase, depth + 1)?;
                    if n == 0 {
                        return None;
                    }
                    m.checked_rem_euclid(n)?
                }
                _ => return None,
            };
        Some(v)
    }
}

fn classify_column(
    term: TermId,
    manager: &TermManager,
    ite_defs: &FxHashMap<TermId, IteDef>,
) -> Option<ColumnParity> {
    let mut ev = ImageEval {
        manager,
        ite_defs,
        cond: None,
        conflict: false,
    };
    let then_val = ev.value(term, true, 0)?;
    let else_val = ev.value(term, false, 0)?;
    if ev.conflict {
        return None;
    }
    let then_odd = then_val.rem_euclid(2) == 1;
    let else_odd = else_val.rem_euclid(2) == 1;
    match (then_odd, else_odd) {
        (true, true) | (false, false) => Some(ColumnParity::Const(then_odd)),
        (true, false) => Some(ColumnParity::Literal(ev.cond?)),
        (false, true) => Some(ColumnParity::NegLiteral(ev.cond?)),
    }
}

fn parity_row_of(
    host: &dyn ParityHost,
    lhs: TermId,
    rhs: TermId,
    manager: &TermManager,
) -> Option<ParityRow> {
    let mut lterms: SmallVec<[(TermId, Rational64); 4]> = SmallVec::new();
    let mut lconst = BigRational::zero();
    let mut rterms: SmallVec<[(TermId, Rational64); 4]> = SmallVec::new();
    let mut rconst = BigRational::zero();
    let mut overflow = false;
    host.extract_linear_terms(
        lhs,
        Rational64::one(),
        &mut lterms,
        &mut lconst,
        manager,
        &mut overflow,
    )?;
    host.extract_linear_terms(
        rhs,
        -Rational64::one(),
        &mut rterms,
        &mut rconst,
        manager,
        &mut overflow,
    )?;
    let mut combined: Vec<(TermId, Rational64)> = lterms.into_iter().collect();
    combined.extend(rterms);
    combined.sort_unstable_by_key(|&(t, _)| t);
    let mut merged: Vec<(TermId, Rational64)> = Vec::with_capacity(combined.len());
    for (term, coef) in combined {
        if let Some((last_t, last_c)) = merged.last_mut()
            && *last_t == term
        {
            *last_c += coef;
            continue;
        }
        merged.push((term, coef));
    }
    let rhs_val = lconst - rconst;
    if !rhs_val.is_integer() {
        return None;
    }
    let rhs = rhs_val.to_integer().to_i64()?;
    let mut terms: Vec<(TermId, i64)> = Vec::with_capacity(merged.len());
    for (term, coef) in merged {
        if coef == Rational64::zero() {
            continue;
        }
        if coef.denom() != &1 {
            return None;
        }
        let col_is_int = manager.get(term).is_some_and(|n| {
            matches!(n.kind, TermKind::IntConst(_)) || n.sort == manager.sorts.int_sort
        });
        if !col_is_int {
            return None;
        }
        terms.push((term, coef.numer().to_i64()?));
    }
    if terms.is_empty() {
        return None;
    }
    Some(ParityRow { terms, rhs })
}

fn build_xor_lemma(lits: &[(TermId, bool)], c: bool, manager: &mut TermManager) -> TermId {
    let mut acc: Option<TermId> = None;
    for &(term, neg) in lits {
        let lit = if neg { manager.mk_not(term) } else { term };
        acc = Some(match acc {
            None => lit,
            Some(prev) => manager.mk_xor(prev, lit),
        });
    }
    let value = manager.mk_bool(c);
    match acc {
        None => {
            let empty_xor = manager.false_id;
            manager.mk_eq(empty_xor, value)
        }
        Some(chain) => manager.mk_eq(chain, value),
    }
}

#[cfg(test)]
mod tests;
