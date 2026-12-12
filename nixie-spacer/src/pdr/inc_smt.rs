//! Incremental assumption-based SMT solver pool for Spacer's PDR loop.
//!
//! Keeps one persistent [`nixie_solver::Solver`] per normalized transition rule
//! (`RuleSolver`), per predicate's initial condition (`InitSolver`), and per
//! predicate's frame sequence (`FrameSolver`). Each solver encodes its
//! permanent background (`rule.constraint` / `Init(P)`) once at level 0, gates
//! frame lemmas monotonically with per-level activation literals
//! `act_lvl ⇒ lemma` (no `push`/`pop`), and passes candidate cube literals as
//! SAT-level assumptions to [`nixie_solver::Solver::check_assuming_with_core`].
//!
//! On `Unsat`, the returned assumption core immediately identifies the subset
//! of cube literals that caused the refutation, shrinking large cubes (30–55
//! literals on industrial LRA/LIA systems) to their inductive core without
//! repeated trial-and-error SMT queries.

use super::NormRule;
use crate::chc::{ChcSystem, PredId};
use crate::smt::{SearchLimits, canon_cur_vars, var_subst};
use crate::walk::flatten_conjuncts;
use nixie_core::ast::{TermId, TermManager};
use nixie_solver::{Solver, SolverResult};
use rustc_hash::FxHashMap;
use smallvec::SmallVec;
use std::collections::BTreeMap;

/// Outcome of an incremental assumption query.
#[derive(Debug)]
pub(super) enum IncCheckResult {
    Sat,
    /// Unsatisfiable; carries the sorted, deduplicated indices within the
    /// `cube_lits` slice that participated in the refutation core.
    Unsat(Vec<usize>),
    Unknown,
}

/// Assert each top-level `And` conjunct of `formula` separately into `solver`.
fn assert_flat(solver: &mut Solver, terms: &mut TermManager, formula: TermId) {
    let true_term = terms.mk_true();
    for c in flatten_conjuncts(terms, formula) {
        if c != true_term {
            solver.assert(c, terms);
        }
    }
}

/// Assert `act => formula`, splitting top-level `And` conjuncts of `formula`
/// into separate gated implications `act => c_i`.
fn assert_gated_flat(solver: &mut Solver, terms: &mut TermManager, act: TermId, formula: TermId) {
    let true_term = terms.mk_true();
    for c in flatten_conjuncts(terms, formula) {
        if c == true_term {
            continue;
        }
        let imp = terms.mk_implies(act, c);
        solver.assert(imp, terms);
    }
}

/// Persistent incremental solver for one normalized transition rule.
pub(super) struct RuleSolver {
    pub(super) solver: Solver,
    rule_idx: usize,
    body_preds: SmallVec<[(PredId, SmallVec<[TermId; 4]>); 2]>,
    pub(super) init_formulas: Vec<TermId>,
    init_act: Vec<Option<TermId>>,
    init_is_false: Vec<bool>,
    level_acts: Vec<BTreeMap<u32, TermId>>,
    synced_cursor: Vec<usize>,
    pub(super) queries: u32,
}

impl RuleSolver {
    pub(super) fn new(
        rule_idx: usize,
        rule: &NormRule,
        init_formulas: &[TermId],
        logic: &'static str,
        terms: &mut TermManager,
    ) -> Self {
        let mut solver = Solver::new();
        solver.set_logic(logic);
        solver.set_polarity_aware(false);

        assert_flat(&mut solver, terms, rule.constraint);

        let false_term = terms.mk_false();
        let true_term = terms.mk_true();
        let bool_sort = terms.sorts.bool_sort;

        let num_body = rule.body_preds.len();
        let mut init_act = Vec::with_capacity(num_body);
        let mut init_is_false = Vec::with_capacity(num_body);
        for (slot, &init_f) in init_formulas.iter().enumerate() {
            if init_f == false_term {
                init_is_false.push(true);
                init_act.push(None);
            } else if init_f == true_term {
                init_is_false.push(false);
                init_act.push(None);
            } else {
                let name = format!("__sp_ra0#{rule_idx}#{slot}");
                let act = terms.mk_var(&name, bool_sort);
                assert_gated_flat(&mut solver, terms, act, init_f);
                init_is_false.push(false);
                init_act.push(Some(act));
            }
        }

        Self {
            solver,
            rule_idx,
            body_preds: rule.body_preds.clone(),
            init_formulas: init_formulas.to_vec(),
            init_act,
            init_is_false,
            level_acts: vec![BTreeMap::new(); num_body],
            synced_cursor: vec![0; num_body],
            queries: 0,
        }
    }

    /// Incrementally assert any newly added or pushed lemmas from `lemma_log`
    /// gated by per-level activation variables.
    pub(super) fn sync_frames(
        &mut self,
        lemma_log: &FxHashMap<PredId, Vec<(u32, TermId)>>,
        system: &ChcSystem,
        terms: &mut TermManager,
    ) {
        let bool_sort = terms.sorts.bool_sort;
        let rule_idx = self.rule_idx;

        for slot in 0..self.body_preds.len() {
            let (b_pred, ref b_args) = self.body_preds[slot];
            let Some(entries) = lemma_log.get(&b_pred) else {
                continue;
            };
            let cursor = self.synced_cursor[slot];
            if cursor >= entries.len() {
                continue;
            }

            let subst = if b_args.is_empty() {
                None
            } else {
                let cur = canon_cur_vars(terms, system, b_pred);
                var_subst(terms, &cur, b_args)
            };

            for &(lvl, formula) in &entries[cursor..] {
                if lvl == 0 {
                    continue;
                }
                let act = *self.level_acts[slot].entry(lvl).or_insert_with(|| {
                    let name = format!("__sp_ra#{rule_idx}#{slot}#{lvl}");
                    terms.mk_var(&name, bool_sort)
                });
                let inst = match &subst {
                    Some(s) => terms.substitute(formula, s),
                    None => formula,
                };
                assert_gated_flat(&mut self.solver, terms, act, inst);
            }
            self.synced_cursor[slot] = entries.len();
        }
    }

    /// Check satisfiability of `F_{body_level}(body) ∧ T ∧ extra_assumps ∧ (∧ cube_lits)`.
    pub(super) fn check_with_frame_and_cube(
        &mut self,
        body_level: u32,
        extra_assumps: &[TermId],
        cube_lits: &[TermId],
        limits: &SearchLimits,
        terms: &mut TermManager,
    ) -> IncCheckResult {
        if body_level == 0 && self.init_is_false.iter().any(|&b| b) {
            return IncCheckResult::Unsat(Vec::new());
        }
        if limits.apply(&mut self.solver).is_err() {
            return IncCheckResult::Unknown;
        }

        let mut assumps: Vec<TermId> =
            Vec::with_capacity(self.body_preds.len() * 4 + extra_assumps.len() + cube_lits.len());
        for slot in 0..self.body_preds.len() {
            if body_level == 0 {
                if let Some(act0) = self.init_act[slot] {
                    assumps.push(act0);
                }
            } else {
                for &act in self.level_acts[slot].range(body_level..).map(|(_, a)| a) {
                    assumps.push(act);
                }
            }
        }
        assumps.extend_from_slice(extra_assumps);
        let cube_offset = assumps.len();
        assumps.extend_from_slice(cube_lits);

        self.queries = self.queries.saturating_add(1);
        let (res, core) = self.solver.check_assuming_with_core(&assumps, terms);
        match res {
            SolverResult::Sat => IncCheckResult::Sat,
            SolverResult::Unsat => {
                let mut cube_core: Vec<usize> = core
                    .into_iter()
                    .filter_map(|idx| idx.checked_sub(cube_offset))
                    .collect();
                cube_core.sort_unstable();
                cube_core.dedup();
                IncCheckResult::Unsat(cube_core)
            }
            SolverResult::Unknown => IncCheckResult::Unknown,
        }
    }

    /// Check satisfiability of a non-linear mixed prefix query:
    /// `reach_prefix[0..k]` on body slots `0..k`, `F_{body_level}` on body
    /// slots `k..m`, `rule.constraint`, and `cube_lits`.
    pub(super) fn check_with_mixed_body(
        &mut self,
        reach_prefix: &[TermId],
        body_level: u32,
        cube_lits: &[TermId],
        limits: &SearchLimits,
        terms: &mut TermManager,
    ) -> IncCheckResult {
        let k = reach_prefix.len();
        if body_level == 0 && self.init_is_false[k..].iter().any(|&b| b) {
            return IncCheckResult::Unsat(Vec::new());
        }
        if limits.apply(&mut self.solver).is_err() {
            return IncCheckResult::Unknown;
        }

        let mut assumps: Vec<TermId> =
            Vec::with_capacity(k + self.body_preds.len() * 4 + cube_lits.len());
        assumps.extend_from_slice(reach_prefix);
        for slot in k..self.body_preds.len() {
            if body_level == 0 {
                if let Some(act0) = self.init_act[slot] {
                    assumps.push(act0);
                }
            } else {
                for &act in self.level_acts[slot].range(body_level..).map(|(_, a)| a) {
                    assumps.push(act);
                }
            }
        }
        let cube_offset = assumps.len();
        assumps.extend_from_slice(cube_lits);

        self.queries = self.queries.saturating_add(1);
        let (res, core) = self.solver.check_assuming_with_core(&assumps, terms);
        match res {
            SolverResult::Sat => IncCheckResult::Sat,
            SolverResult::Unsat => {
                let mut cube_core: Vec<usize> = core
                    .into_iter()
                    .filter_map(|idx| idx.checked_sub(cube_offset))
                    .collect();
                cube_core.sort_unstable();
                cube_core.dedup();
                IncCheckResult::Unsat(cube_core)
            }
            SolverResult::Unknown => IncCheckResult::Unknown,
        }
    }
}

/// Persistent incremental solver for `Init(pred)`.
pub(super) struct InitSolver {
    pub(super) solver: Solver,
    pub(super) init_is_false: bool,
    pub(super) queries: u32,
}

impl InitSolver {
    pub(super) fn new(init_formula: TermId, logic: &'static str, terms: &mut TermManager) -> Self {
        let false_term = terms.mk_false();
        let mut solver = Solver::new();
        solver.set_logic(logic);
        solver.set_polarity_aware(false);
        let init_is_false = init_formula == false_term;
        if !init_is_false {
            assert_flat(&mut solver, terms, init_formula);
        }
        Self {
            solver,
            init_is_false,
            queries: 0,
        }
    }

    /// Check satisfiability of `Init(pred) ∧ (∧ cube_lits)`.
    pub(super) fn check_cube(
        &mut self,
        cube_lits: &[TermId],
        limits: &SearchLimits,
        terms: &mut TermManager,
    ) -> IncCheckResult {
        if self.init_is_false {
            return IncCheckResult::Unsat(Vec::new());
        }
        if limits.apply(&mut self.solver).is_err() {
            return IncCheckResult::Unknown;
        }
        self.queries = self.queries.saturating_add(1);
        let (res, core) = self.solver.check_assuming_with_core(cube_lits, terms);
        match res {
            SolverResult::Sat => IncCheckResult::Sat,
            SolverResult::Unsat => IncCheckResult::Unsat(core),
            SolverResult::Unknown => IncCheckResult::Unknown,
        }
    }
}

/// Persistent incremental solver for `F_level(pred)` blocking queries.
pub(super) struct FrameSolver {
    solver: Solver,
    pred: PredId,
    level_acts: BTreeMap<u32, TermId>,
    synced_cursor: usize,
    pub(super) queries: u32,
}

impl FrameSolver {
    pub(super) fn new(pred: PredId, logic: &'static str) -> Self {
        let mut solver = Solver::new();
        solver.set_logic(logic);
        solver.set_polarity_aware(false);
        Self {
            solver,
            pred,
            level_acts: BTreeMap::new(),
            synced_cursor: 0,
            queries: 0,
        }
    }

    pub(super) fn sync_frames(
        &mut self,
        lemma_log: &FxHashMap<PredId, Vec<(u32, TermId)>>,
        terms: &mut TermManager,
    ) {
        let Some(entries) = lemma_log.get(&self.pred) else {
            return;
        };
        if self.synced_cursor >= entries.len() {
            return;
        }
        let bool_sort = terms.sorts.bool_sort;
        let pred_raw = self.pred.raw();
        for &(lvl, formula) in &entries[self.synced_cursor..] {
            if lvl == 0 {
                continue;
            }
            let act = *self.level_acts.entry(lvl).or_insert_with(|| {
                let name = format!("__sp_fa#{pred_raw}#{lvl}");
                terms.mk_var(&name, bool_sort)
            });
            assert_gated_flat(&mut self.solver, terms, act, formula);
        }
        self.synced_cursor = entries.len();
    }

    /// Check satisfiability of `F_level(pred) ∧ (∧ state_lits)`.
    pub(super) fn check_state(
        &mut self,
        level: u32,
        state_lits: &[TermId],
        limits: &SearchLimits,
        terms: &mut TermManager,
    ) -> IncCheckResult {
        if self.level_acts.range(level..).next().is_none() {
            // Empty frame `F_level == true`: cannot block any satisfiable state.
            return IncCheckResult::Sat;
        }
        if limits.apply(&mut self.solver).is_err() {
            return IncCheckResult::Unknown;
        }
        let mut assumps: Vec<TermId> = Vec::with_capacity(self.level_acts.len() + state_lits.len());
        for &act in self.level_acts.range(level..).map(|(_, a)| a) {
            assumps.push(act);
        }
        let offset = assumps.len();
        assumps.extend_from_slice(state_lits);
        self.queries = self.queries.saturating_add(1);
        let (res, core) = self.solver.check_assuming_with_core(&assumps, terms);
        match res {
            SolverResult::Sat => IncCheckResult::Sat,
            SolverResult::Unsat => {
                let mut state_core: Vec<usize> = core
                    .into_iter()
                    .filter_map(|idx| idx.checked_sub(offset))
                    .collect();
                state_core.sort_unstable();
                state_core.dedup();
                IncCheckResult::Unsat(state_core)
            }
            SolverResult::Unknown => IncCheckResult::Unknown,
        }
    }
}
