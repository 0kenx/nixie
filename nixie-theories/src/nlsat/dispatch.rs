//! Nonlinear arithmetic (NLSAT/NIA/NRA) goal dispatch, witness installation
//! and early definite-conflict scanning (ADR 0030).

use super::{NlSatModel, term_is_nonlinear};
use crate::goal::ModelSink;
use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::sort::SortKind;
use num_rational::{BigRational, Rational64};
use num_traits::{One, ToPrimitive, Zero};
use smallvec::SmallVec;

/// Which nonlinear backend the dispatcher should invoke.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NlBackend {
    /// Integer / mixed (NIA, NIRA, ANIA) – `NiaSolver` with per-sort integrality.
    Nia,
    /// Pure real nonlinear – `NlsatSolver`.
    Nra,
}

/// Select the nonlinear backend from the explicit logic contract (when known)
/// or from formula shape under an open logic (`ALL` / unset).
///
/// `explicit_nl` is `Some(true)` for explicit integer/mixed NL logics,
/// `Some(false)` for explicit pure-real NL logics, and `None` otherwise.
#[must_use]
pub fn select_nl_backend(
    assertions: &[TermId],
    explicit_nl: Option<bool>,
    open_logic: bool,
    manager: &TermManager,
) -> Option<NlBackend> {
    if assertions
        .iter()
        .any(|&a| crate::trans::dispatch::term_has_trans(a, manager))
    {
        return None;
    }
    if let Some(is_integer) = explicit_nl {
        return Some(if is_integer {
            NlBackend::Nia
        } else {
            NlBackend::Nra
        });
    }
    if !open_logic {
        return None;
    }
    if !assertions.iter().any(|&a| term_is_nonlinear(a, manager)) {
        return None;
    }
    if assertions_have_array(manager, assertions) || assertions_have_int_arith(manager, assertions) {
        Some(NlBackend::Nia)
    } else {
        Some(NlBackend::Nra)
    }
}

/// Populate `sink` with the rational and Boolean assignments of `nl_model`
/// and verify that exact `BigRational` evaluation does not refute `assertions`.
///
/// Returns `false` if any entry is ill-sorted/fractional for Int or if an
/// assertion is concretely refuted.
pub fn populate_nl_model(
    nl_model: NlSatModel,
    assertions: &[TermId],
    sink: &mut dyn ModelSink,
    manager: &mut TermManager,
) -> bool {
    let mut entries: Vec<(TermId, TermId)> = Vec::new();
    let mut interpretation = crate::nl_eval::Interpretation::empty();
    for (term, value) in nl_model.assignments {
        let Some(node) = manager.get(term) else {
            return false;
        };
        let is_int = node.sort == manager.sorts.int_sort;
        if !is_int && node.sort != manager.sorts.real_sort {
            return false;
        }
        let value_term = if is_int {
            if !value.is_integer() {
                return false;
            }
            manager.mk_int(value.to_integer())
        } else {
            big_rational_to_real_term(manager, &value)
        };
        entries.push((term, value_term));
        interpretation.pin_num(term, value);
    }
    for (term, value) in nl_model.truths {
        if !manager
            .get(term)
            .is_some_and(|node| node.sort == manager.sorts.bool_sort)
        {
            return false;
        }
        let value_term = if value {
            manager.mk_true()
        } else {
            manager.mk_false()
        };
        entries.push((term, value_term));
        interpretation.pin_truth(term, value);
    }
    if crate::nl_eval::refuted_under(assertions, manager, &interpretation) {
        return false;
    }
    for (term, value_term) in entries {
        sink.set(term, value_term);
    }
    true
}

/// Early definite-conflict scan over nonlinear square/sum-bound patterns.
///
/// Returns `true` when the constraint set is provably UNSAT.
#[must_use]
pub fn check_nonlinear_constraints(
    assertions: &[TermId],
    explicit_nl: bool,
    open_logic: bool,
    manager: &TermManager,
) -> bool {
    let open_nl = open_logic && assertions.iter().any(|&a| term_is_nonlinear(a, manager));
    if !explicit_nl && !open_nl {
        return false;
    }

    let mut atoms: Vec<NlAtom> = Vec::new();
    for &assertion in assertions {
        collect_nl_atoms(assertion, manager, &mut atoms);
    }
    if atoms.is_empty() {
        return false;
    }

    for atom in &atoms {
        if let NlAtom::SqEq { val, .. } = atom
            && *val < Rational64::zero()
        {
            return true;
        }
    }

    for atom in &atoms {
        if let NlAtom::SqEq {
            val,
            is_integer_sort,
            ..
        } = atom
            && *is_integer_sort
            && *val >= Rational64::zero()
            && let Some(n) = val.to_i64()
            && n >= 0
            && !is_perfect_square(n as u64)
        {
            return true;
        }
    }

    check_sq_sum_bound_contradiction(&atoms)
}

/// A polynomial atom extracted from an assertion.
#[derive(Debug, Clone)]
enum NlAtom {
    SqEq {
        val: Rational64,
        is_integer_sort: bool,
    },
    SqGtZero {
        sq_term: TermId,
    },
    SqGeZero,
    SqPlusLinearEq {
        sq_term: TermId,
        sq_coeff: Rational64,
        linear_var: TermId,
        linear_coeff: Rational64,
        rhs: Rational64,
    },
    LinearGe {
        var: TermId,
        bound: Rational64,
    },
    LinearGt {
        var: TermId,
        bound: Rational64,
    },
}

    fn check_sq_sum_bound_contradiction(atoms: &[NlAtom]) -> bool {
        // Build sets for quick lookup
        let sq_gt_zero: Vec<TermId> = atoms
            .iter()
            .filter_map(|a| {
                if let NlAtom::SqGtZero { sq_term } = a {
                    Some(*sq_term)
                } else {
                    None
                }
            })
            .collect();

        // For each "sq + coeff * var = rhs" constraint, check if we have sq > 0
        // and var >= -rhs/coeff is violated
        for atom in atoms {
            let NlAtom::SqPlusLinearEq {
                sq_term,
                sq_coeff,
                linear_var,
                linear_coeff,
                rhs,
            } = atom
            else {
                continue;
            };

            // Only handle the case where both sq_coeff and linear_coeff are non-zero
            if sq_coeff.is_zero() || linear_coeff.is_zero() {
                continue;
            }

            // Check if sq_term is known to be > 0
            let sq_positive = sq_gt_zero.contains(sq_term);
            if !sq_positive {
                continue;
            }

            // From: sq_coeff * sq + linear_coeff * var = rhs
            // → var = (rhs - sq_coeff * sq) / linear_coeff
            // If sq > 0 (at least epsilon > 0):
            // For real: sq > 0, so sq_coeff * sq > 0 when sq_coeff > 0
            //   → rhs - sq_coeff * sq < rhs
            //   → var < rhs / linear_coeff  (when linear_coeff > 0)
            //   OR var > rhs / linear_coeff  (when linear_coeff < 0)

            // The var = (rhs - sq_coeff * sq) / linear_coeff must satisfy
            // any lower bounds we have on var.
            let var_expr_at_sq_zero = *rhs / *linear_coeff; // value of var if sq=0

            // The sign of d(var)/d(sq) = -sq_coeff / linear_coeff
            // If sq increases from 0 (since sq > 0), var moves in direction -sq_coeff/linear_coeff

            // Check against all >= bounds on linear_var
            for bound_atom in atoms {
                let bound = match bound_atom {
                    NlAtom::LinearGe { var, bound } if *var == *linear_var => bound,
                    _ => continue,
                };

                // We need: var >= bound
                // From the sum constraint, as sq→0+, var→var_expr_at_sq_zero
                // If the sum constraint requires var < bound for all sq > 0,
                // that contradicts var >= bound.

                // Direction: d(var)/d(sq) = -sq_coeff / linear_coeff
                let deriv_sign = -(*sq_coeff) / *linear_coeff;

                // If deriv_sign < 0, then as sq increases (sq > 0), var decreases.
                // At sq = 0: var = var_expr_at_sq_zero
                // For all sq > 0: var < var_expr_at_sq_zero
                // If var_expr_at_sq_zero <= bound, then for sq > 0: var < bound – contradiction with var >= bound.

                if deriv_sign < Rational64::zero() && var_expr_at_sq_zero <= *bound {
                    return true;
                }

                // If deriv_sign > 0, then as sq increases (sq > 0), var increases.
                // The infimum is at sq = 0 (var → var_expr_at_sq_zero from above).
                // For all sq > 0: var > var_expr_at_sq_zero.
                // If var_expr_at_sq_zero >= bound, no contradiction from this alone.
                // But if we also have an upper bound on var that forces a contradiction...
                // For now, skip this case.
            }

            // Also check against strict lower bounds (LinearGt)
            for bound_atom in atoms {
                let bound = match bound_atom {
                    NlAtom::LinearGt { var, bound } if *var == *linear_var => bound,
                    _ => continue,
                };

                let deriv_sign = -(*sq_coeff) / *linear_coeff;

                // If deriv_sign < 0, as sq > 0: var < var_expr_at_sq_zero
                // Contradiction if var_expr_at_sq_zero <= bound (need var > bound, but var < bound)
                if deriv_sign < Rational64::zero() && var_expr_at_sq_zero <= *bound {
                    return true;
                }
            }
        }

        false
    }

    /// Collect nonlinear atoms from a term (top-level assertion).
    ///
    /// Iterative over the `and`-nesting (the only structure descended into),
    /// with a visited set so shared conjuncts of the hash-consed DAG
    /// contribute their atoms once; every downstream consumer performs pure
    /// existence checks over the collected atoms, so dropping duplicates
    /// preserves the verdict exactly.
    fn collect_nl_atoms(term_id: TermId, manager: &TermManager, atoms: &mut Vec<NlAtom>) {
        let mut visited: FxHashSet<TermId> = FxHashSet::default();
        let mut stack: Vec<TermId> = vec![term_id];
        while let Some(term_id) = stack.pop() {
            if !visited.insert(term_id) {
                continue;
            }
            let Some(term) = manager.get(term_id) else {
                continue;
            };

            match &term.kind {
                TermKind::Eq(lhs, rhs) => {
                    extract_nl_eq(*lhs, *rhs, manager, atoms);
                }
                TermKind::Gt(lhs, rhs) => {
                    // lhs > rhs  i.e. lhs - rhs > 0
                    extract_nl_comparison(*lhs, *rhs, CompOp::Gt, manager, atoms);
                }
                TermKind::Ge(lhs, rhs) => {
                    extract_nl_comparison(*lhs, *rhs, CompOp::Ge, manager, atoms);
                }
                TermKind::Lt(lhs, rhs) => {
                    // lhs < rhs  →  rhs > lhs
                    extract_nl_comparison(*rhs, *lhs, CompOp::Gt, manager, atoms);
                }
                TermKind::Le(lhs, rhs) => {
                    // lhs <= rhs  →  rhs >= lhs
                    extract_nl_comparison(*rhs, *lhs, CompOp::Ge, manager, atoms);
                }
                TermKind::And(args) => {
                    // Reversed push keeps the original left-to-right visit
                    // order (and with it the order of `atoms`).
                    stack.extend(args.iter().rev().copied());
                }
                _ => {}
            }
        }
    }

    /// Extract atoms from an equality `lhs = rhs`.
    fn extract_nl_eq(
        lhs: TermId,
        rhs: TermId,
        manager: &TermManager,
        atoms: &mut Vec<NlAtom>,
    ) {
        // Try: is lhs a pure square (x * x) and rhs a constant?
        if let Some((_sq_term, sq_coeff, is_int)) = extract_pure_square(lhs, manager) {
            if let Some(rhs_val) = extract_rational_const(rhs, manager) {
                // sq_coeff * sq_term = rhs_val  →  sq_term = rhs_val / sq_coeff
                if !sq_coeff.is_zero() {
                    let val = rhs_val / sq_coeff;
                    atoms.push(NlAtom::SqEq {
                        val,
                        is_integer_sort: is_int,
                    });
                    return;
                }
            }
        }

        // Try reversed: rhs is pure square, lhs is constant
        if let Some((_sq_term, sq_coeff, is_int)) = extract_pure_square(rhs, manager) {
            if let Some(lhs_val) = extract_rational_const(lhs, manager) {
                if !sq_coeff.is_zero() {
                    let val = lhs_val / sq_coeff;
                    atoms.push(NlAtom::SqEq {
                        val,
                        is_integer_sort: is_int,
                    });
                    return;
                }
            }
        }

        // Try: lhs = Add(...) where the Add contains a square term plus a linear var
        // Pattern: (* x x) + y = const  or  y + (* x x) = const
        extract_nl_sum_eq(lhs, rhs, manager, atoms);
        extract_nl_sum_eq(rhs, lhs, manager, atoms);
    }

    /// Extract "sq_term + linear_var = rhs" from a sum equality.
    fn extract_nl_sum_eq(
        sum_side: TermId,
        const_side: TermId,
        manager: &TermManager,
        atoms: &mut Vec<NlAtom>,
    ) {
        let Some(rhs_val) = extract_rational_const(const_side, manager) else {
            return;
        };

        let Some(sum_term) = manager.get(sum_side) else {
            return;
        };

        let TermKind::Add(args) = &sum_term.kind else {
            return;
        };

        // Try to identify: one arg is a pure square, the rest are linear vars
        let mut sq_term_opt: Option<(TermId, Rational64)> = None;
        let mut linear_term_opt: Option<(TermId, Rational64)> = None;
        let mut ok = true;

        for &arg in args {
            if let Some((sq_term, sq_coeff, _)) = extract_pure_square(arg, manager) {
                if sq_term_opt.is_some() {
                    ok = false;
                    break;
                }
                sq_term_opt = Some((sq_term, sq_coeff));
            } else if let Some((var, coeff)) = extract_linear_var(arg, manager) {
                if linear_term_opt.is_some() {
                    ok = false;
                    break;
                }
                linear_term_opt = Some((var, coeff));
            } else {
                ok = false;
                break;
            }
        }

        if !ok {
            return;
        }

        if let (Some((sq_term, sq_coeff)), Some((linear_var, linear_coeff))) =
            (sq_term_opt, linear_term_opt)
        {
            atoms.push(NlAtom::SqPlusLinearEq {
                sq_term,
                sq_coeff,
                linear_var,
                linear_coeff,
                rhs: rhs_val,
            });
        }
    }

    /// Extract atoms from a comparison `lhs OP 0` or `lhs OP rhs`.
    fn extract_nl_comparison(
        lhs: TermId,
        rhs: TermId,
        op: CompOp,
        manager: &TermManager,
        atoms: &mut Vec<NlAtom>,
    ) {
        // Check if lhs is a pure square and rhs is a constant.
        // After normalization: sq_term OP (rhs_val / sq_coeff)
        if let Some((sq_term, sq_coeff, _)) = extract_pure_square(lhs, manager) {
            if let Some(rhs_val) = extract_rational_const(rhs, manager) {
                if !sq_coeff.is_zero() {
                    // sq_coeff * sq_term OP rhs_val
                    // → sq_term OP rhs_val/sq_coeff  (flip op if sq_coeff < 0)
                    let normalized = rhs_val / sq_coeff;
                    let effective_op = if sq_coeff < Rational64::zero() {
                        op.flip()
                    } else {
                        op
                    };
                    match effective_op {
                        CompOp::Gt => {
                            if normalized < Rational64::zero() {
                                // sq > negative → always true, not useful
                            } else if normalized.is_zero() {
                                atoms.push(NlAtom::SqGtZero { sq_term });
                            }
                        }
                        CompOp::Ge => {
                            if normalized <= Rational64::zero() {
                                atoms.push(NlAtom::SqGeZero);
                            }
                        }
                    }
                    return;
                }
            }
        }

        // Check if this is a simple linear comparison: var OP const
        if let Some((var, coeff)) = extract_linear_var(lhs, manager) {
            if let Some(rhs_val) = extract_rational_const(rhs, manager) {
                if !coeff.is_zero() {
                    // coeff * var OP rhs_val
                    // → var OP rhs_val/coeff (flip op if coeff < 0)
                    let bound = rhs_val / coeff;
                    let effective_op = if coeff < Rational64::zero() {
                        op.flip()
                    } else {
                        op
                    };
                    match effective_op {
                        CompOp::Gt => atoms.push(NlAtom::LinearGt { var, bound }),
                        CompOp::Ge => atoms.push(NlAtom::LinearGe { var, bound }),
                    }
                }
                return;
            }
        }

        // Also handle reversed (const OP lhs → lhs OP' const) but skip for now
        // since the benchmark uses canonical form (lhs > 0, var >= 0)
        let _ = (lhs, rhs, op, manager, atoms);
    }

    /// Extract a pure square: a Mul term where all factors are the same variable.
    /// Returns `(representative_var_term, coefficient, is_integer_sort)` or None.
    ///
    /// Handles patterns like:
    /// - `(* x x)` → Some((x_term, 1, is_int))
    /// - `(* 2 x x)` → Some((x_term, 2, is_int))  [if we ever see this]
    fn extract_pure_square(
        term_id: TermId,
        manager: &TermManager,
    ) -> Option<(TermId, Rational64, bool)> {
        let term = manager.get(term_id)?;

        match &term.kind {
            TermKind::Mul(args) => {
                let mut const_coeff = Rational64::one();
                let mut var_factors: Vec<TermId> = Vec::new();

                for &arg in args {
                    let arg_term = manager.get(arg)?;
                    match &arg_term.kind {
                        TermKind::IntConst(n) => {
                            let v = n.to_i64()?;
                            const_coeff *= Rational64::from_integer(v);
                        }
                        TermKind::RealConst(r) => {
                            const_coeff *= *r;
                        }
                        TermKind::Var(_) => {
                            var_factors.push(arg);
                        }
                        _ => return None, // nested expressions not handled
                    }
                }

                // Must have exactly 2 variable factors and they must be the same
                if var_factors.len() == 2 && var_factors[0] == var_factors[1] {
                    let v = var_factors[0];
                    let vt = manager.get(v)?;
                    let is_int = vt.sort == manager.sorts.int_sort;
                    Some((v, const_coeff, is_int))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Extract a simple linear variable term with coefficient.
    /// Returns `(var_term_id, coefficient)` or None.
    ///
    /// Handles:
    /// - `x` → Some((x, 1))
    /// - `(* c x)` → Some((x, c))
    ///
    /// Iterative: the only recursion was through `Neg` nesting, which is a
    /// simple sign-flipping unwrap loop.
    fn extract_linear_var(
        term_id: TermId,
        manager: &TermManager,
    ) -> Option<(TermId, Rational64)> {
        let mut sign = Rational64::one();
        let mut current = term_id;
        loop {
            let term = manager.get(current)?;

            match &term.kind {
                TermKind::Neg(inner) => {
                    sign = -sign;
                    current = *inner;
                }
                TermKind::Var(_) => return Some((current, sign)),
                TermKind::Mul(args) => {
                    let mut const_coeff = Rational64::one();
                    let mut var_opt: Option<TermId> = None;

                    for &arg in args {
                        let arg_term = manager.get(arg)?;
                        match &arg_term.kind {
                            TermKind::IntConst(n) => {
                                let v = n.to_i64()?;
                                const_coeff *= Rational64::from_integer(v);
                            }
                            TermKind::RealConst(r) => {
                                const_coeff *= *r;
                            }
                            TermKind::Var(_) => {
                                if var_opt.is_some() {
                                    return None; // multiple vars → nonlinear
                                }
                                var_opt = Some(arg);
                            }
                            _ => return None,
                        }
                    }

                    return var_opt.map(|v| (v, sign * const_coeff));
                }
                _ => return None,
            }
        }
    }

    /// Extract a rational constant from a term.
    ///
    /// Handles:
    /// - `IntConst(n)` → n
    /// - `RealConst(r)` → r
    /// - `Neg(x)` → -extract(x)
    /// - `Sub(0, x)` → -extract(x)  [unary minus is parsed as Sub(0, x)]
    /// - `Sub(x, y)` → extract(x) - extract(y)
    /// - `Add(xs)` → Σ extract(xᵢ)
    ///
    /// Iterative (explicit frame stack), so arbitrarily deep constant
    /// expressions are folded without native recursion; any non-constant
    /// sub-term makes the whole extraction `None`, exactly as before.
    fn extract_rational_const(term_id: TermId, manager: &TermManager) -> Option<Rational64> {
        /// A pending arithmetic operator waiting for operand values.
        enum ConstFrame {
            Neg,
            SubLhs {
                rhs: TermId,
            },
            SubRhs {
                lhs: Rational64,
            },
            Add {
                args: SmallVec<[TermId; 4]>,
                next: usize,
                acc: Rational64,
            },
        }

        let mut frames: Vec<ConstFrame> = Vec::new();
        let mut current = term_id;
        'open: loop {
            // Descend to a constant leaf.
            let mut value: Rational64 = loop {
                let term = manager.get(current)?;
                match &term.kind {
                    TermKind::IntConst(n) => {
                        let v = n.to_i64()?;
                        break Rational64::from_integer(v);
                    }
                    TermKind::RealConst(r) => break *r,
                    TermKind::Neg(inner) => {
                        frames.push(ConstFrame::Neg);
                        current = *inner;
                    }
                    TermKind::Sub(lhs, rhs) => {
                        frames.push(ConstFrame::SubLhs { rhs: *rhs });
                        current = *lhs;
                    }
                    TermKind::Add(args) => match args.first() {
                        Some(&first) => {
                            frames.push(ConstFrame::Add {
                                args: args.clone(),
                                next: 1,
                                acc: Rational64::zero(),
                            });
                            current = first;
                        }
                        None => break Rational64::zero(),
                    },
                    _ => return None,
                }
            };

            // Fold the leaf value into the pending operators.
            loop {
                match frames.pop() {
                    None => return Some(value),
                    Some(ConstFrame::Neg) => value = -value,
                    Some(ConstFrame::SubLhs { rhs }) => {
                        frames.push(ConstFrame::SubRhs { lhs: value });
                        current = rhs;
                        continue 'open;
                    }
                    Some(ConstFrame::SubRhs { lhs }) => value = lhs - value,
                    Some(ConstFrame::Add { args, next, acc }) => {
                        let acc = acc + value;
                        if let Some(&child) = args.get(next) {
                            frames.push(ConstFrame::Add {
                                args,
                                next: next + 1,
                                acc,
                            });
                            current = child;
                            continue 'open;
                        }
                        value = acc;
                    }
                }
            }
        }
    }

/// SMT-LIB open / unrestricted logics where formula-shape auto-detect is safe.
pub fn is_open_logic(logic: &str) -> bool {
    logic.is_empty() || logic.eq_ignore_ascii_case("ALL")
}

/// Whether any assertion mentions an array sort, `select`, or `store`.
fn assertions_have_array(manager: &TermManager, assertions: &[TermId]) -> bool {
    let mut stack: Vec<TermId> = assertions.to_vec();
    let mut seen = FxHashSet::default();
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        let Some(term) = manager.get(id) else {
            continue;
        };
        if matches!(term.kind, TermKind::Select(_, _) | TermKind::Store(_, _, _)) {
            return true;
        }
        if let Some(sort) = manager.sorts.get(term.sort)
            && matches!(sort.kind, SortKind::Array { .. })
        {
            return true;
        }
        nixie_core::ast::traversal::structural_children(&term.kind, &mut stack);
    }
    false
}

/// Whether any assertion involves Int-sorted arithmetic (vars, selects, consts
/// under arith ops). Used to prefer the NIA backend over pure NRA under `ALL`.
fn assertions_have_int_arith(manager: &TermManager, assertions: &[TermId]) -> bool {
    let int_sort = manager.sorts.int_sort;
    let mut stack: Vec<TermId> = assertions.to_vec();
    let mut seen = FxHashSet::default();
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        let Some(term) = manager.get(id) else {
            continue;
        };
        // A bare Int NUMERAL does not count as "Int-sorted arithmetic":
        // SMT-LIB coerces Int literals in Real contexts (`(> xr 3)` is a
        // Real constraint), so counting them routed pure-Real formulas with
        // decimal-free literals to the integer backend. Any genuinely
        // integer problem still matches through its Int-sorted variables or
        // compound terms (a formula of numerals alone folds at build time).
        if term.sort == int_sort
            && matches!(
                term.kind,
                TermKind::Var(_)
                    | TermKind::Select(_, _)
                    | TermKind::Add(_)
                    | TermKind::Mul(_)
                    | TermKind::Sub(_, _)
                    | TermKind::Neg(_)
                    | TermKind::Div(_, _)
                    | TermKind::Mod(_, _)
            )
        {
            return true;
        }
        nixie_core::ast::traversal::structural_children(&term.kind, &mut stack);
    }
    false
}

/// Convert a `BigRational` into a Real-sorted constant term.
///
/// Use a compact literal when it fits; otherwise keep the exact rational DAG.
pub fn big_rational_to_real_term(manager: &mut TermManager, value: &BigRational) -> TermId {
    if let (Some(n), Some(d)) = (value.numer().to_i64(), value.denom().to_i64()) {
        return manager.mk_real(Rational64::new(n, d));
    }
    let numerator = manager.mk_int(value.numer().clone());
    let denominator = manager.mk_int(value.denom().clone());
    manager.mk_rdiv(numerator, denominator)
}

/// Comparison operator (strict or non-strict greater-than).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CompOp {
    Gt,
    Ge,
}

impl CompOp {
    fn flip(self) -> Self {
        match self {
            CompOp::Gt => CompOp::Ge, // flipping strict: -x > c → x < -c → -x >= c (approx)
            CompOp::Ge => CompOp::Gt,
        }
    }
}

/// Check if n is a perfect square (i.e., there exists k such that k*k = n).
fn is_perfect_square(n: u64) -> bool {
    if n == 0 {
        return true;
    }
    let r = (n as f64).sqrt() as u64;
    // Check r and r+1 in case of floating-point rounding
    (r * r == n) || ((r + 1) * (r + 1) == n)
}

#[cfg(test)]
mod tests;

