//! Model-guided implicant extraction and Boolean variable projection for MBP.
//!
//! Given a Boolean combination `φ` and a model `M` with `M ⊨ φ`, extracts a
//! conjunction of quantifier-free literals `L` such that:
//! - `M ⊨ L`,
//! - `L ⇒ φ`,
//! - arithmetic `ite` nodes are split according to `M`, and
//! - every `Bool`-sorted target variable with a value in `M` is projected by
//!   substituting `b ↦ M(b)`.

use super::Model;
use super::eval::{EvalVal, eval_term};
use crate::ast::{TermId, TermKind, TermManager};
use crate::interner::Spur;
use crate::prelude::*;

/// Result of implicant extraction.
pub(super) struct Imp {
    /// Conjunctive literals `L` with `M ⊨ L` and `L ⇒ φ`.
    pub(super) literals: Vec<TermId>,
    /// `Bool`-sorted target variables eliminated by `b ↦ M(b)`.
    pub(super) eliminated_bools: Vec<Spur>,
}

/// Extract a model-guided implicant of `formula` under `model`, projecting
/// `Bool`-sorted variables in `vars` that have assignments in `model`.
///
/// Returns `None` if `model` does not evaluate `formula` to `true` (e.g. an
/// empty or partial model), so callers fall back safely without fabricating
/// literals.
pub(super) fn extract(
    tm: &mut TermManager,
    formula: TermId,
    vars: &FxHashSet<Spur>,
    model: &Model,
) -> Option<Imp> {
    let mut eval_memo: FxHashMap<TermId, Option<EvalVal>> = FxHashMap::default();
    if eval_term(formula, tm, model, &mut eval_memo) != Some(EvalVal::Bool(true)) {
        return None;
    }

    // Substitute every Bool-sorted projected variable that has a value in `model`.
    let mut bool_subst: FxHashMap<TermId, TermId> = FxHashMap::default();
    let mut eliminated_bools: Vec<Spur> = Vec::new();
    for (&term_id, &bval) in &model.bools {
        if let Some(node) = tm.get(term_id)
            && node.sort == tm.sorts.bool_sort
            && let TermKind::Var(spur) = node.kind
            && vars.contains(&spur)
        {
            bool_subst.insert(term_id, tm.mk_bool(bval));
            eliminated_bools.push(spur);
        }
    }

    let mut worklist: Vec<(TermId, bool)> = vec![(formula, true)];
    let mut visited: FxHashSet<(TermId, bool)> = FxHashSet::default();
    let mut literals: Vec<TermId> = Vec::new();
    let mut lit_seen: FxHashSet<TermId> = FxHashSet::default();

    let mut push_lit = |lit: TermId| {
        if lit_seen.insert(lit) {
            literals.push(lit);
        }
    };

    while let Some((term, pol)) = worklist.pop() {
        if !visited.insert((term, pol)) {
            continue;
        }
        let node = tm.get(term).cloned()?;

        match &node.kind {
            TermKind::True => {
                if !pol {
                    return None;
                }
            }
            TermKind::False => {
                if pol {
                    return None;
                }
            }
            TermKind::Not(a) => {
                worklist.push((*a, !pol));
            }
            TermKind::And(args) => {
                if pol {
                    for &a in args.iter().rev() {
                        worklist.push((a, true));
                    }
                } else {
                    // Pick one conjunct that evaluates to false in `model`.
                    let chosen = choose_matching(args, false, tm, model, &mut eval_memo, vars)?;
                    worklist.push((chosen, false));
                }
            }
            TermKind::Or(args) => {
                if pol {
                    // Pick one disjunct that evaluates to true in `model`.
                    let chosen = choose_matching(args, true, tm, model, &mut eval_memo, vars)?;
                    worklist.push((chosen, true));
                } else {
                    for &a in args.iter().rev() {
                        worklist.push((a, false));
                    }
                }
            }
            TermKind::Implies(a, b) => {
                if pol {
                    let b_true =
                        eval_term(*b, tm, model, &mut eval_memo) == Some(EvalVal::Bool(true));
                    let a_false =
                        eval_term(*a, tm, model, &mut eval_memo) == Some(EvalVal::Bool(false));
                    if b_true && (!a_false || !mentions_any(*b, tm, vars)) {
                        worklist.push((*b, true));
                    } else if a_false {
                        worklist.push((*a, false));
                    } else if b_true {
                        worklist.push((*b, true));
                    } else {
                        return None;
                    }
                } else {
                    worklist.push((*a, true));
                    worklist.push((*b, false));
                }
            }
            TermKind::Xor(a, b) => {
                let va = eval_term(*a, tm, model, &mut eval_memo)?.as_bool()?;
                let vb = eval_term(*b, tm, model, &mut eval_memo)?.as_bool()?;
                if (va ^ vb) != pol {
                    return None;
                }
                worklist.push((*a, va));
                worklist.push((*b, vb));
            }
            TermKind::Ite(c, t, e) => {
                let vc = eval_term(*c, tm, model, &mut eval_memo)?.as_bool()?;
                worklist.push((*c, vc));
                if vc {
                    worklist.push((*t, pol));
                } else {
                    worklist.push((*e, pol));
                }
            }
            TermKind::Let { bindings, body } => {
                let mut subst_map: FxHashMap<TermId, TermId> = FxHashMap::default();
                for &(name, val) in bindings {
                    if let Some(val_sort) = tm.get(val).map(|t| t.sort) {
                        let var_name = tm.resolve_str(name).to_string();
                        let v = tm.mk_var(&var_name, val_sort);
                        subst_map.insert(v, val);
                    }
                }
                let expanded = tm.substitute(*body, &subst_map);
                worklist.push((expanded, pol));
            }
            TermKind::Eq(a, b) => {
                let lhs_sort = tm.get(*a).map(|t| t.sort);
                if lhs_sort == Some(tm.sorts.bool_sort) {
                    let va = eval_term(*a, tm, model, &mut eval_memo)?.as_bool()?;
                    let vb = eval_term(*b, tm, model, &mut eval_memo)?.as_bool()?;
                    if (va == vb) != pol {
                        return None;
                    }
                    worklist.push((*a, va));
                    worklist.push((*b, vb));
                } else if lhs_sort == Some(tm.sorts.int_sort)
                    || lhs_sort == Some(tm.sorts.real_sort)
                {
                    let a2 = elim_arith_ite(*a, tm, model, &mut eval_memo, &mut worklist);
                    let b2 = elim_arith_ite(*b, tm, model, &mut eval_memo, &mut worklist);
                    if pol {
                        let eq = tm.mk_eq(a2, b2);
                        push_lit(eq);
                    } else {
                        let va = eval_term(a2, tm, model, &mut eval_memo)?.arith()?.clone();
                        let vb = eval_term(b2, tm, model, &mut eval_memo)?.arith()?.clone();
                        if va < vb {
                            let lt = tm.mk_lt(a2, b2);
                            push_lit(lt);
                        } else if va > vb {
                            let lt = tm.mk_lt(b2, a2);
                            push_lit(lt);
                        } else {
                            return None;
                        }
                    }
                } else {
                    let lit = if pol { term } else { tm.mk_not(term) };
                    push_lit(lit);
                }
            }
            TermKind::Distinct(args) => {
                let elem_sort = args.first().and_then(|&a| tm.get(a).map(|t| t.sort));
                if elem_sort == Some(tm.sorts.int_sort) || elem_sort == Some(tm.sorts.real_sort) {
                    let mut pairs: Vec<(TermId, num_rational::BigRational)> =
                        Vec::with_capacity(args.len());
                    for &a in args {
                        let a2 = elim_arith_ite(a, tm, model, &mut eval_memo, &mut worklist);
                        let v = eval_term(a2, tm, model, &mut eval_memo)?.arith()?.clone();
                        pairs.push((a2, v));
                    }
                    if pol {
                        pairs.sort_by(|(_, v1), (_, v2)| v1.cmp(v2));
                        for w in pairs.windows(2) {
                            if w[0].1 >= w[1].1 {
                                return None;
                            }
                            let lt = tm.mk_lt(w[0].0, w[1].0);
                            push_lit(lt);
                        }
                    } else {
                        let mut found = None;
                        'outer: for i in 0..pairs.len() {
                            for j in (i + 1)..pairs.len() {
                                if pairs[i].1 == pairs[j].1 {
                                    found = Some((pairs[i].0, pairs[j].0));
                                    break 'outer;
                                }
                            }
                        }
                        let (x, y) = found?;
                        let eq = tm.mk_eq(x, y);
                        push_lit(eq);
                    }
                } else if elem_sort == Some(tm.sorts.bool_sort) && args.len() == 2 {
                    let va = eval_term(args[0], tm, model, &mut eval_memo)?.as_bool()?;
                    let vb = eval_term(args[1], tm, model, &mut eval_memo)?.as_bool()?;
                    if (va != vb) != pol {
                        return None;
                    }
                    worklist.push((args[0], va));
                    worklist.push((args[1], vb));
                } else {
                    let lit = if pol { term } else { tm.mk_not(term) };
                    push_lit(lit);
                }
            }
            TermKind::Lt(a, b) => {
                let a2 = elim_arith_ite(*a, tm, model, &mut eval_memo, &mut worklist);
                let b2 = elim_arith_ite(*b, tm, model, &mut eval_memo, &mut worklist);
                let lit = if pol {
                    tm.mk_lt(a2, b2)
                } else {
                    tm.mk_le(b2, a2)
                };
                push_lit(lit);
            }
            TermKind::Le(a, b) => {
                let a2 = elim_arith_ite(*a, tm, model, &mut eval_memo, &mut worklist);
                let b2 = elim_arith_ite(*b, tm, model, &mut eval_memo, &mut worklist);
                let lit = if pol {
                    tm.mk_le(a2, b2)
                } else {
                    tm.mk_lt(b2, a2)
                };
                push_lit(lit);
            }
            TermKind::Gt(a, b) => {
                let a2 = elim_arith_ite(*a, tm, model, &mut eval_memo, &mut worklist);
                let b2 = elim_arith_ite(*b, tm, model, &mut eval_memo, &mut worklist);
                let lit = if pol {
                    tm.mk_lt(b2, a2)
                } else {
                    tm.mk_le(a2, b2)
                };
                push_lit(lit);
            }
            TermKind::Ge(a, b) => {
                let a2 = elim_arith_ite(*a, tm, model, &mut eval_memo, &mut worklist);
                let b2 = elim_arith_ite(*b, tm, model, &mut eval_memo, &mut worklist);
                let lit = if pol {
                    tm.mk_le(b2, a2)
                } else {
                    tm.mk_lt(a2, b2)
                };
                push_lit(lit);
            }
            TermKind::Var(spur) if node.sort == tm.sorts.bool_sort => {
                // If this Boolean variable is projected, substituting `b ↦ M(b)`
                // turns the satisfied literal into `true`.
                if bool_subst.contains_key(&term) {
                    if model.get_bool(term) != Some(pol) {
                        return None;
                    }
                } else {
                    let lit = if pol { term } else { tm.mk_not(term) };
                    push_lit(lit);
                }
            }
            _ => {
                let lit = if pol { term } else { tm.mk_not(term) };
                push_lit(lit);
            }
        }
    }

    // Apply `bool_subst` to all emitted literals so a projected Bool variable
    // occurring inside an opaque subterm (e.g. a UF argument or unexpanded ite)
    // is also eliminated soundly.
    if !bool_subst.is_empty() {
        let mut final_lits = Vec::with_capacity(literals.len());
        let mut seen = FxHashSet::default();
        for lit in literals {
            let sub = tm.substitute(lit, &bool_subst);
            if sub == tm.mk_true() {
                continue;
            }
            if sub == tm.mk_false() {
                return None;
            }
            if seen.insert(sub) {
                final_lits.push(sub);
            }
        }
        literals = final_lits;
    }

    Some(Imp {
        literals,
        eliminated_bools,
    })
}

/// Choose one argument from `args` that evaluates to `want` under `model`.
///
/// Prefers an argument that mentions no projected variable so projection does
/// less work and yields tighter cubes.
fn choose_matching(
    args: &[TermId],
    want: bool,
    tm: &TermManager,
    model: &Model,
    eval_memo: &mut FxHashMap<TermId, Option<EvalVal>>,
    vars: &FxHashSet<Spur>,
) -> Option<TermId> {
    let mut fallback: Option<TermId> = None;
    for &a in args {
        if eval_term(a, tm, model, eval_memo) == Some(EvalVal::Bool(want)) {
            if !mentions_any(a, tm, vars) {
                return Some(a);
            }
            if fallback.is_none() {
                fallback = Some(a);
            }
        }
    }
    fallback
}

/// Iterative check whether `root` mentions any variable in `vars`.
fn mentions_any(root: TermId, tm: &TermManager, vars: &FxHashSet<Spur>) -> bool {
    if vars.is_empty() {
        return false;
    }
    let mut stack = vec![root];
    let mut visited = FxHashSet::default();
    while let Some(id) = stack.pop() {
        if !visited.insert(id) {
            continue;
        }
        let Some(node) = tm.get(id) else {
            continue;
        };
        if let TermKind::Var(spur) = node.kind
            && vars.contains(&spur)
        {
            return true;
        }
        stack.extend(crate::ast::traversal::get_children(&node.kind));
    }
    false
}

/// Eliminate arithmetic `Ite(c, t, e)` subterms from `root` according to `model`,
/// pushing the chosen guard `(c, M(c))` onto `worklist`.
///
/// Iterative post-order walk with a memo table.
fn elim_arith_ite(
    root: TermId,
    tm: &mut TermManager,
    model: &Model,
    eval_memo: &mut FxHashMap<TermId, Option<EvalVal>>,
    worklist: &mut Vec<(TermId, bool)>,
) -> TermId {
    // Quick check: avoid rebuilding if there are no `Ite` nodes under `root`.
    if !contains_ite(root, tm) {
        return root;
    }

    enum Step {
        Enter(TermId),
        Build(TermId),
    }

    let mut memo: FxHashMap<TermId, TermId> = FxHashMap::default();
    let mut stack = vec![Step::Enter(root)];

    while let Some(step) = stack.pop() {
        match step {
            Step::Enter(id) => {
                if memo.contains_key(&id) {
                    continue;
                }
                let Some(node) = tm.get(id).cloned() else {
                    memo.insert(id, id);
                    continue;
                };
                match &node.kind {
                    TermKind::Ite(c, t, e) => {
                        if let Some(vc) =
                            eval_term(*c, tm, model, eval_memo).and_then(|v| v.as_bool())
                        {
                            worklist.push((*c, vc));
                            let branch = if vc { *t } else { *e };
                            if let Some(&mapped) = memo.get(&branch) {
                                memo.insert(id, mapped);
                            } else {
                                stack.push(Step::Build(id));
                                stack.push(Step::Enter(branch));
                            }
                        } else {
                            memo.insert(id, id);
                        }
                    }
                    TermKind::Neg(a) => {
                        stack.push(Step::Build(id));
                        stack.push(Step::Enter(*a));
                    }
                    TermKind::Add(args) | TermKind::Mul(args) => {
                        stack.push(Step::Build(id));
                        for &a in args.iter().rev() {
                            stack.push(Step::Enter(a));
                        }
                    }
                    TermKind::Sub(a, b) | TermKind::Div(a, b) | TermKind::Mod(a, b) => {
                        stack.push(Step::Build(id));
                        stack.push(Step::Enter(*b));
                        stack.push(Step::Enter(*a));
                    }
                    _ => {
                        memo.insert(id, id);
                    }
                }
            }
            Step::Build(id) => {
                if memo.contains_key(&id) {
                    continue;
                }
                let Some(node) = tm.get(id).cloned() else {
                    memo.insert(id, id);
                    continue;
                };
                let rebuilt = match &node.kind {
                    TermKind::Ite(c, t, e) => {
                        if let Some(vc) =
                            eval_term(*c, tm, model, eval_memo).and_then(|v| v.as_bool())
                        {
                            let branch = if vc { *t } else { *e };
                            memo.get(&branch).copied().unwrap_or(branch)
                        } else {
                            id
                        }
                    }
                    TermKind::Neg(a) => {
                        let a2 = memo.get(a).copied().unwrap_or(*a);
                        if a2 == *a { id } else { tm.mk_neg(a2) }
                    }
                    TermKind::Add(args) => {
                        let mapped: Vec<TermId> = args
                            .iter()
                            .map(|a| memo.get(a).copied().unwrap_or(*a))
                            .collect();
                        if mapped.as_slice() == args.as_slice() {
                            id
                        } else {
                            tm.mk_add(mapped)
                        }
                    }
                    TermKind::Mul(args) => {
                        let mapped: Vec<TermId> = args
                            .iter()
                            .map(|a| memo.get(a).copied().unwrap_or(*a))
                            .collect();
                        if mapped.as_slice() == args.as_slice() {
                            id
                        } else {
                            tm.mk_mul(mapped)
                        }
                    }
                    TermKind::Sub(a, b) => {
                        let a2 = memo.get(a).copied().unwrap_or(*a);
                        let b2 = memo.get(b).copied().unwrap_or(*b);
                        if a2 == *a && b2 == *b {
                            id
                        } else {
                            tm.mk_sub(a2, b2)
                        }
                    }
                    TermKind::Div(a, b) => {
                        let a2 = memo.get(a).copied().unwrap_or(*a);
                        let b2 = memo.get(b).copied().unwrap_or(*b);
                        if a2 == *a && b2 == *b {
                            id
                        } else if node.sort == tm.sorts.real_sort {
                            tm.mk_rdiv(a2, b2)
                        } else {
                            tm.mk_div(a2, b2)
                        }
                    }
                    TermKind::Mod(a, b) => {
                        let a2 = memo.get(a).copied().unwrap_or(*a);
                        let b2 = memo.get(b).copied().unwrap_or(*b);
                        if a2 == *a && b2 == *b {
                            id
                        } else {
                            tm.mk_mod(a2, b2)
                        }
                    }
                    _ => id,
                };
                memo.insert(id, rebuilt);
            }
        }
    }

    memo.get(&root).copied().unwrap_or(root)
}

fn contains_ite(root: TermId, tm: &TermManager) -> bool {
    let mut stack = vec![root];
    let mut visited = FxHashSet::default();
    while let Some(id) = stack.pop() {
        if !visited.insert(id) {
            continue;
        }
        let Some(node) = tm.get(id) else {
            continue;
        };
        if matches!(node.kind, TermKind::Ite(..)) {
            return true;
        }
        match &node.kind {
            TermKind::Neg(a) => stack.push(*a),
            TermKind::Add(args) | TermKind::Mul(args) => stack.extend(args.iter().copied()),
            TermKind::Sub(a, b) | TermKind::Div(a, b) | TermKind::Mod(a, b) => {
                stack.push(*a);
                stack.push(*b);
            }
            _ => {}
        }
    }
    false
}
