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
    let keep_set: FxHashSet<TermId> = keep_vars.iter().copied().collect();
    let all_vars = collect_free_vars(formula, smt.terms());

    let mut proj_vars: Vec<TermId> = Vec::new();
    let mut proj_spurs: Vec<Spur> = Vec::new();
    let mut mbp_model = MbpModel::new();

    for &v in &all_vars {
        let node = smt.terms().get(v).cloned()?;
        if !keep_set.contains(&v) {
            proj_vars.push(v);
            if let TermKind::Var(spur) = node.kind {
                proj_spurs.push(spur);
            }
        }
        // Populate `mbp_model` from `smt.eval_in_model(v)`. Unconstrained
        // variables are completed with a sort default; `MbpEngine` verifies
        // `M ⊨ formula` before trusting any model-guided choice.
        let evaled = smt.eval_in_model(v);
        populate_model_entry(smt.terms(), &mut mbp_model, v, node.sort, evaled);
    }

    let proj_set: FxHashSet<TermId> = proj_vars.iter().copied().collect();

    // Run model-based projection (LRA Loos–Weispfenning, LIA Cooper/Omega,
    // Boolean implicant & ITE splitting).
    let projected = {
        let terms = smt.terms();
        let mut engine = MbpEngine::new(terms);
        engine.project(formula, &proj_spurs, &mbp_model).ok()
    };

    if let Some(res) = projected
        && res.is_complete()
    {
        let cube = res.to_formula(smt.terms());
        let false_term = smt.terms().mk_false();
        if cube != false_term {
            let cube_vars = collect_free_vars(cube, smt.terms());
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

    // Fallback: pin every variable in `keep_vars` to its concrete value from
    // `smt`'s model. Every variable must genuinely evaluate to a concrete
    // constant (not a guessed default) so the cube stays a sound
    // under-approximation of the pre-image.
    let cube = concrete_cube(smt, keep_vars);
    if cube.is_none() {
        tracing::debug!("Spacer concrete-cube fallback underdetermined – returning None");
    }
    cube
}

/// Build a concrete point cube `∧_{v ∈ keep_vars} (v = M(v))` from `smt`'s
/// current SAT model. Returns `None` if any kept variable lacks a concrete
/// constant value in the model.
fn concrete_cube(smt: &mut SmtSolver<'_>, keep_vars: &[TermId]) -> Option<TermId> {
    if keep_vars.is_empty() {
        return Some(smt.terms().mk_true());
    }
    let mut lits = Vec::with_capacity(keep_vars.len());
    for &v in keep_vars {
        let val = smt.eval_in_model(v)?;
        if !is_concrete_value(smt.terms(), val) {
            return None;
        }
        let eq = smt.terms().mk_eq(v, val);
        lits.push(eq);
    }
    Some(match lits.len() {
        0 => smt.terms().mk_true(),
        1 => lits[0],
        _ => smt.terms().mk_and(lits),
    })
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
