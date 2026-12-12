//! Model-based projection adapter for Spacer's PDR engine (`nixie-core`'s
//! [`MbpEngine`]).
//!
//! Projects next-state, peer-body, and auxiliary variables out of a satisfied
//! SMT formula under the solver's model, falling back to a concrete point cube
//! over `keep_vars` only when linear/Boolean projection leaves a variable
//! uneliminated (e.g. nonlinear arithmetic or bit-vectors).

use crate::smt::SmtSolver;
use nixie_core::ast::{TermId, TermKind, TermManager, collect_free_vars};
use nixie_core::interner::Spur;
use nixie_core::tactic::{MbpEngine, MbpModel};
use num_bigint::BigInt;
use num_rational::BigRational;
use rustc_hash::FxHashSet;

/// Project every free variable of `formula` outside `keep_vars` using the
/// current SAT model of `smt`.
///
/// Soundness contract: whenever this returns `Some(cube)`:
/// 1. `cube` mentions no variable outside `keep_vars`,
/// 2. `cube` holds in `smt`'s model, and
/// 3. `cube ⇒ ∃(free(formula) \ keep_vars). formula`.
///
/// Returns `None` if neither MBP nor a concrete point cube over `keep_vars`
/// can establish a sound under-approximation (callers surface `Unknown`).
pub(super) fn project(
    smt: &mut SmtSolver<'_>,
    formula: TermId,
    keep_vars: &[TermId],
) -> Option<TermId> {
    let all_vars = collect_free_vars(formula, smt.terms());
    let mut evals: Vec<(TermId, Option<TermId>)> = Vec::with_capacity(all_vars.len());
    for &v in &all_vars {
        evals.push((v, smt.eval_in_model(v)));
    }
    let mut keep_evals: Vec<(TermId, Option<TermId>)> = Vec::with_capacity(keep_vars.len());
    for &v in keep_vars {
        keep_evals.push((v, smt.eval_in_model(v)));
    }
    project_from_evals(smt.terms(), formula, keep_vars, &evals, &keep_evals)
}

/// Project every free variable of `formula` outside `keep_vars` using the
/// current SAT model of a raw [`nixie_solver::Solver`].
pub(super) fn project_with_solver(
    solver: &nixie_solver::Solver,
    terms: &mut TermManager,
    formula: TermId,
    keep_vars: &[TermId],
) -> Option<TermId> {
    let all_vars = collect_free_vars(formula, terms);
    let model = solver.model()?.clone();
    let mut evals: Vec<(TermId, Option<TermId>)> = Vec::with_capacity(all_vars.len());
    for &v in &all_vars {
        evals.push((v, Some(model.eval(v, terms))));
    }
    let mut keep_evals: Vec<(TermId, Option<TermId>)> = Vec::with_capacity(keep_vars.len());
    for &v in keep_vars {
        keep_evals.push((v, Some(model.eval(v, terms))));
    }
    project_from_evals(terms, formula, keep_vars, &evals, &keep_evals)
}

/// Extract a concrete [`MbpModel`] for `vars` from a raw
/// [`nixie_solver::Solver`]'s current SAT model.
pub(super) fn extract_concrete_model_from_solver(
    solver: &nixie_solver::Solver,
    terms: &mut TermManager,
    vars: &[TermId],
) -> MbpModel {
    let mut out = MbpModel::new();
    let Some(raw_model) = solver.model().cloned() else {
        return out;
    };
    let real_sort = terms.sorts.real_sort;
    for &v in vars {
        let val_id = raw_model.eval(v, terms);
        let Some(sort) = terms.get(v).map(|t| t.sort) else {
            continue;
        };
        let Some(val_node) = terms.get(val_id) else {
            continue;
        };
        match &val_node.kind {
            TermKind::True => out.set_bool(v, true),
            TermKind::False => out.set_bool(v, false),
            TermKind::IntConst(n) => {
                if sort == real_sort {
                    out.set_real(v, BigRational::from_integer(n.clone()));
                } else {
                    out.set_int(v, n.clone());
                }
            }
            TermKind::RealConst(r) => {
                out.set_real(
                    v,
                    BigRational::new(BigInt::from(*r.numer()), BigInt::from(*r.denom())),
                );
            }
            _ => {}
        }
    }
    out
}

fn project_from_evals(
    terms: &mut TermManager,
    formula: TermId,
    keep_vars: &[TermId],
    all_evals: &[(TermId, Option<TermId>)],
    keep_evals: &[(TermId, Option<TermId>)],
) -> Option<TermId> {
    let keep_set: FxHashSet<TermId> = keep_vars.iter().copied().collect();

    let mut proj_vars: Vec<TermId> = Vec::new();
    let mut proj_spurs: Vec<Spur> = Vec::new();
    let mut mbp_model = MbpModel::new();

    for &(v, evaled) in all_evals {
        let node = terms.get(v).cloned()?;
        if !keep_set.contains(&v) {
            proj_vars.push(v);
            if let TermKind::Var(spur) = node.kind {
                proj_spurs.push(spur);
            }
        }
        populate_model_entry(terms, &mut mbp_model, v, node.sort, evaled);
    }

    let proj_set: FxHashSet<TermId> = proj_vars.iter().copied().collect();

    // Run model-based projection (LRA Loos–Weispfenning, LIA Cooper/Omega,
    // Boolean implicant & ITE splitting).
    let projected = {
        let mut engine = MbpEngine::new(terms);
        engine.project(formula, &proj_spurs, &mbp_model).ok()
    };

    if let Some(ref res) = projected
        && res.is_complete()
    {
        let cube = res.to_formula(terms);
        let false_term = terms.mk_false();
        if cube != false_term {
            let cube_vars = collect_free_vars(cube, terms);
            if cube_vars.iter().all(|v| !proj_set.contains(v)) {
                return Some(cube);
            }
        }
    }

    tracing::debug!(
        "Spacer MBP incomplete ({} proj vars, {} keep vars); falling back to concrete cube",
        proj_vars.len(),
        keep_vars.len()
    );

    let cube = concrete_cube_from_evals(terms, keep_evals);
    if cube.is_none() {
        tracing::debug!("Spacer concrete-cube fallback underdetermined – returning None");
    }
    cube
}

fn concrete_cube_from_evals(
    terms: &mut TermManager,
    keep_evals: &[(TermId, Option<TermId>)],
) -> Option<TermId> {
    if keep_evals.is_empty() {
        return Some(terms.mk_true());
    }
    let mut lits = Vec::with_capacity(keep_evals.len());
    for &(v, evaled) in keep_evals {
        let val = evaled?;
        if !is_concrete_value(terms, val) {
            return None;
        }
        let eq = terms.mk_eq(v, val);
        lits.push(eq);
    }
    Some(match lits.len() {
        0 => terms.mk_true(),
        1 => lits[0],
        _ => terms.mk_and(lits),
    })
}

/// Extract a concrete [`MbpModel`] for `vars` from `smt`'s current SAT model.
///
/// Only records variables that genuinely evaluate to concrete constants (never
/// guesses defaults), so any formula that evaluates to `true` under the
/// returned model is guaranteed satisfied by the underlying SMT model.
pub(super) fn extract_concrete_model(smt: &mut SmtSolver<'_>, vars: &[TermId]) -> MbpModel {
    let mut model = MbpModel::new();
    for &v in vars {
        let Some(val_id) = smt.eval_in_model(v) else {
            continue;
        };
        let terms = smt.terms();
        let real_sort = terms.sorts.real_sort;
        let Some(node) = terms.get(v) else {
            continue;
        };
        let sort = node.sort;
        let Some(val_node) = terms.get(val_id) else {
            continue;
        };
        match &val_node.kind {
            TermKind::True => model.set_bool(v, true),
            TermKind::False => model.set_bool(v, false),
            TermKind::IntConst(n) => {
                if sort == real_sort {
                    model.set_real(v, BigRational::from_integer(n.clone()));
                } else {
                    model.set_int(v, n.clone());
                }
            }
            TermKind::RealConst(r) => {
                model.set_real(
                    v,
                    BigRational::new(BigInt::from(*r.numer()), BigInt::from(*r.denom())),
                );
            }
            _ => {}
        }
    }
    model
}

fn populate_model_entry(
    terms: &TermManager,
    model: &mut MbpModel,
    var: TermId,
    sort: nixie_core::sort::SortId,
    evaled: Option<TermId>,
) {
    if let Some(val_id) = evaled
        && let Some(val_node) = terms.get(val_id)
    {
        match &val_node.kind {
            TermKind::True => {
                model.set_bool(var, true);
                return;
            }
            TermKind::False => {
                model.set_bool(var, false);
                return;
            }
            TermKind::IntConst(n) => {
                if sort == terms.sorts.real_sort {
                    model.set_real(var, BigRational::from_integer(n.clone()));
                } else {
                    model.set_int(var, n.clone());
                }
                return;
            }
            TermKind::RealConst(r) => {
                model.set_real(
                    var,
                    BigRational::new(BigInt::from(*r.numer()), BigInt::from(*r.denom())),
                );
                return;
            }
            _ => {}
        }
    }

    // Complete an unconstrained variable with a neutral default of its sort.
    if sort == terms.sorts.bool_sort {
        model.set_bool(var, false);
    } else if sort == terms.sorts.int_sort {
        model.set_int(var, BigInt::from(0));
    } else if sort == terms.sorts.real_sort {
        model.set_real(var, BigRational::from_integer(BigInt::from(0)));
    }
}

/// True iff `term` is a concrete value (a model literal), not a variable or
/// compound term.
fn is_concrete_value(terms: &TermManager, term: TermId) -> bool {
    matches!(
        terms.get(term).map(|d| &d.kind),
        Some(
            TermKind::IntConst(_)
                | TermKind::RealConst(_)
                | TermKind::BitVecConst { .. }
                | TermKind::True
                | TermKind::False
                | TermKind::StringLit(_)
        )
    )
}
