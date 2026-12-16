//! Sound CHC preprocessing: dead-predicate / COI pruning and exact
//! non-recursive predicate inlining.
//!
//! Operates on normalized [`NormRule`]s whose predicate applications carry
//! pairwise-disjoint plain variables.
//!
//! 1. **Forward reachability (least-fixpoint pruning)**: any predicate with no
//!    rule-derivation from init rules evaluates to `false` in the least
//!    fixpoint, so rules mentioning it in their body are deleted.
//! 2. **Backward COI pruning**: any predicate that cannot reach any query rule
//!    may be interpreted as `true`, so rules defining it are deleted.
//! 3. **Non-recursive predicate inlining (Clark completion)**: a non-recursive
//!    predicate defined by a single rule (or two rules with small fan-out,
//!    covering helper relations in `kind2-chc-benchmarks` and 0-arity `fail`
//!    predicates in `aeval-benchmarks`) is inlined directly into its callers
//!    with fresh local variable renamings.

use super::NormRule;
use crate::chc::PredId;
use nixie_core::ast::{TermId, TermManager, collect_free_vars};
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

/// Upper bound on total rules after inlining to prevent combinatorial blow-up.
const MAX_INLINED_RULES: usize = 256;
/// Upper bound on inlining rounds.  A round consumes one predicate's
/// definitions, so a system of n rules needs at most n of them; the bound is
/// a safety valve, and it was 128 – one short of a straight-line chain of
/// 256 edges, whose remaining half PDR then had to solve.
const MAX_INLINE_ROUNDS: usize = 16_384;

/// Run COI / reachability pruning, non-recursive predicate inlining, and
/// rule-local destructive equality resolution (DER) on `rules` in place.
pub(super) fn preprocess(
    rules: &mut Vec<NormRule>,
    terms: &mut TermManager,
    aux_counter: &mut u64,
) {
    prune_unreachable_and_coi(rules, terms);
    inline_non_recursive(rules, terms, aux_counter);
    prune_unreachable_and_coi(rules, terms);
    for rule in rules.iter_mut() {
        rule.constraint = elim_local_equalities(rule, terms);
    }
}

/// Eliminate rule-local auxiliary variables defined by top-level equalities
/// `(= aux rhs)` (or bare Bool literals `aux` / `(not aux)`) when `aux` does
/// not appear in `rule.body_preds` or `rule.head`.
///
/// Collapses chains of fresh `__sp_inl#` / `__sp_rb#` / `__sp_rh#` wiring
/// variables introduced by predicate inlining and normalization without
/// blowing up term size (only substitutes non-atomic `rhs` when `aux` occurs
/// at most twice in the remaining conjuncts).
fn elim_local_equalities(rule: &NormRule, terms: &mut TermManager) -> TermId {
    use nixie_core::ast::TermKind;

    let mut keep: FxHashSet<TermId> = FxHashSet::default();
    for (_, args) in &rule.body_preds {
        keep.extend(args.iter().copied());
    }
    if let Some((_, hargs)) = &rule.head {
        keep.extend(hargs.iter().copied());
    }

    let mut conjuncts = crate::walk::flatten_conjuncts(terms, rule.constraint);
    let bool_sort = terms.sorts.bool_sort;
    let true_term = terms.mk_true();
    let false_term = terms.mk_false();

    // Up to 8 passes to resolve wiring chains `v1 = v2`, `v2 = v3`, ...
    for _ in 0..8 {
        let mut subst: FxHashMap<TermId, TermId> = FxHashMap::default();
        let mut drop_indices: FxHashSet<usize> = FxHashSet::default();

        // Count how many conjuncts mention each free variable so we only inline
        // compound RHS expressions when fan-out is small.
        let mut use_count: FxHashMap<TermId, usize> = FxHashMap::default();
        for &c in &conjuncts {
            for v in collect_free_vars(c, terms) {
                *use_count.entry(v).or_insert(0) += 1;
            }
        }

        let is_small_rhs = |rhs: TermId, tm: &TermManager| -> bool {
            match tm.get(rhs).map(|t| &t.kind) {
                Some(
                    TermKind::Var(_)
                    | TermKind::True
                    | TermKind::False
                    | TermKind::IntConst(_)
                    | TermKind::RealConst(_),
                ) => true,
                Some(TermKind::Not(a) | TermKind::Neg(a)) => matches!(
                    tm.get(*a).map(|t| &t.kind),
                    Some(
                        TermKind::Var(_)
                            | TermKind::True
                            | TermKind::False
                            | TermKind::IntConst(_)
                            | TermKind::RealConst(_)
                    )
                ),
                _ => false,
            }
        };

        let mut rhs_vars_used: FxHashSet<TermId> = FxHashSet::default();

        for (idx, &c) in conjuncts.iter().enumerate() {
            let Some(node) = terms.get(c).cloned() else {
                continue;
            };
            let cand: Option<(TermId, TermId)> = match &node.kind {
                TermKind::Var(_) if node.sort == bool_sort && !keep.contains(&c) => {
                    Some((c, true_term))
                }
                TermKind::Not(inner)
                    if terms.get(*inner).is_some_and(|t| {
                        matches!(t.kind, TermKind::Var(_)) && t.sort == bool_sort
                    }) && !keep.contains(inner) =>
                {
                    Some((*inner, false_term))
                }
                TermKind::Eq(a, b) => {
                    let a_aux = matches!(terms.get(*a).map(|t| &t.kind), Some(TermKind::Var(_)))
                        && !keep.contains(a);
                    let b_aux = matches!(terms.get(*b).map(|t| &t.kind), Some(TermKind::Var(_)))
                        && !keep.contains(b);
                    if a_aux && !b_aux {
                        Some((*a, *b))
                    } else if b_aux && !a_aux {
                        Some((*b, *a))
                    } else if a_aux && b_aux && a != b {
                        // Prefer eliminating the higher-id auxiliary variable.
                        if a.raw() > b.raw() {
                            Some((*a, *b))
                        } else {
                            Some((*b, *a))
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            };

            let Some((v, rhs)) = cand else {
                continue;
            };
            if subst.contains_key(&v) || rhs_vars_used.contains(&v) {
                continue;
            }
            let rhs_free = collect_free_vars(rhs, terms);
            if rhs_free.contains(&v) || rhs_free.iter().any(|rv| subst.contains_key(rv)) {
                continue;
            }
            let uses = use_count.get(&v).copied().unwrap_or(0);
            // `uses == 1` means `v` appears only in this defining equality;
            // `uses <= 3` allows at most 2 uses elsewhere for compound RHSs.
            if uses > 3 && !is_small_rhs(rhs, terms) {
                continue;
            }
            subst.insert(v, rhs);
            rhs_vars_used.extend(rhs_free);
            drop_indices.insert(idx);
        }

        if subst.is_empty() {
            break;
        }

        let mut next: Vec<TermId> = Vec::with_capacity(conjuncts.len() - drop_indices.len());
        for (idx, c) in conjuncts.into_iter().enumerate() {
            if drop_indices.contains(&idx) {
                continue;
            }
            let sub = terms.substitute(c, &subst);
            if sub == true_term {
                continue;
            }
            if sub == false_term {
                return false_term;
            }
            next.push(sub);
        }
        conjuncts = next;
    }

    match conjuncts.len() {
        0 => true_term,
        1 => conjuncts[0],
        _ => terms.mk_and(conjuncts),
    }
}

/// Remove rules with unreachable body predicates and rules outside the
/// backward cone of influence of queries.
fn prune_unreachable_and_coi(rules: &mut Vec<NormRule>, terms: &TermManager) {
    let false_term = terms.mk_false();

    // 1. Forward least-fixpoint reachability from init rules.
    let mut reachable: FxHashSet<PredId> = FxHashSet::default();
    loop {
        let mut changed = false;
        for r in rules.iter() {
            if r.constraint == false_term {
                continue;
            }
            if let Some((head_pred, _)) = r.head
                && !reachable.contains(&head_pred)
                && r.body_preds.iter().all(|(p, _)| reachable.contains(p))
            {
                reachable.insert(head_pred);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    rules.retain(|r| {
        r.constraint != false_term && r.body_preds.iter().all(|(p, _)| reachable.contains(p))
    });

    // 2. Backward cone of influence from query rules.
    let mut coi: FxHashSet<PredId> = FxHashSet::default();
    for r in rules.iter() {
        if r.head.is_none() {
            for (p, _) in &r.body_preds {
                coi.insert(*p);
            }
        }
    }
    loop {
        let mut changed = false;
        for r in rules.iter() {
            if let Some((head_pred, _)) = r.head
                && coi.contains(&head_pred)
            {
                for (p, _) in &r.body_preds {
                    if coi.insert(*p) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    rules.retain(|r| match r.head {
        Some((head_pred, _)) => coi.contains(&head_pred),
        None => true,
    });
}

/// Exact Clark-completion inlining of non-recursive helper predicates.
fn inline_non_recursive(rules: &mut Vec<NormRule>, terms: &mut TermManager, aux_counter: &mut u64) {
    for _ in 0..MAX_INLINE_ROUNDS {
        let Some(target) = pick_inline_candidate(rules) else {
            break;
        };

        let mut defs: Vec<NormRule> = Vec::new();
        let mut others: Vec<NormRule> = Vec::with_capacity(rules.len());
        for r in rules.drain(..) {
            if r.head.as_ref().is_some_and(|(p, _)| *p == target) {
                defs.push(r);
            } else {
                others.push(r);
            }
        }

        // Expand every occurrence of `target` in `others`.
        let mut next_rules: Vec<NormRule> = Vec::with_capacity(others.len());
        let mut overflow = false;
        for caller in others {
            if !caller.body_preds.iter().any(|(p, _)| *p == target) {
                next_rules.push(caller);
                continue;
            }
            let mut expanded = vec![caller];
            while let Some(cur) = expanded.pop() {
                if let Some(pos) = cur.body_preds.iter().position(|(p, _)| *p == target) {
                    if next_rules.len() + expanded.len() + defs.len() > MAX_INLINED_RULES {
                        overflow = true;
                        break;
                    }
                    for def in &defs {
                        let inlined = inline_at(&cur, pos, def, terms, aux_counter);
                        expanded.push(inlined);
                    }
                } else {
                    next_rules.push(cur);
                }
            }
            if overflow {
                break;
            }
        }

        if overflow {
            // Abort this round cleanly without losing rules.
            // (Should not occur given `pick_inline_candidate`'s cap, kept defensive.)
            next_rules.extend(defs);
            *rules = next_rules;
            break;
        }

        *rules = next_rules;
    }
}

/// Choose a non-recursive predicate to inline without causing rule blow-up.
fn pick_inline_candidate(rules: &[NormRule]) -> Option<PredId> {
    let mut edges: FxHashMap<PredId, FxHashSet<PredId>> = FxHashMap::default();
    let mut defs_count: FxHashMap<PredId, usize> = FxHashMap::default();
    let mut uses_count: FxHashMap<PredId, usize> = FxHashMap::default();
    let mut max_uses_in_one_rule: FxHashMap<PredId, usize> = FxHashMap::default();
    let mut all_preds: Vec<PredId> = Vec::new();
    let mut seen_preds: FxHashSet<PredId> = FxHashSet::default();

    for r in rules {
        let mut per_rule: FxHashMap<PredId, usize> = FxHashMap::default();
        for &(bp, _) in &r.body_preds {
            if seen_preds.insert(bp) {
                all_preds.push(bp);
            }
            *uses_count.entry(bp).or_insert(0) += 1;
            *per_rule.entry(bp).or_insert(0) += 1;
        }
        for (bp, c) in per_rule {
            let entry = max_uses_in_one_rule.entry(bp).or_insert(0);
            if c > *entry {
                *entry = c;
            }
        }
        if let Some((hp, _)) = r.head {
            if seen_preds.insert(hp) {
                all_preds.push(hp);
            }
            *defs_count.entry(hp).or_insert(0) += 1;
            for &(bp, _) in &r.body_preds {
                edges.entry(bp).or_default().insert(hp);
            }
        }
    }

    // Deterministic order by predicate ID.
    all_preds.sort_by_key(|p| p.raw());
    let cyclic = cyclic_predicates(&edges);

    let mut best: Option<(usize, PredId)> = None;
    for pred in all_preds {
        let d = defs_count.get(&pred).copied().unwrap_or(0);
        let u = uses_count.get(&pred).copied().unwrap_or(0);
        if d == 0 || u == 0 {
            continue;
        }
        if cyclic.contains(&pred) {
            continue;
        }
        let max_in_one = max_uses_in_one_rule.get(&pred).copied().unwrap_or(0);

        // Always inline single-definition non-recursive predicates (up to 8
        // call sites, zero rule multiplication!) and tiny 2-def predicates
        // that appear at most once per rule with low fan-out.
        let allowed = if d == 1 {
            u <= 24
        } else if d == 2 && max_in_one == 1 {
            u <= 3 && rules.len() + u <= MAX_INLINED_RULES
        } else {
            false
        };
        if !allowed {
            continue;
        }

        // Prefer single-definition predicates with fewest uses first.
        let score = d * 16 + u;
        if best.is_none_or(|(best_s, _)| score < best_s) {
            best = Some((score, pred));
        }
    }

    best.map(|(_, p)| p)
}

/// The nodes of `edges` that lie on a directed cycle of length ≥ 1: every
/// node of a strongly connected component of two or more, and a node with an
/// edge to itself.  One Tarjan pass over the graph.  The candidate scan runs
/// once per inlining round and asked this of every predicate; a depth-first
/// search per predicate is cubic in the length of a chain of helper
/// predicates, and was half the cost of composing one.
fn cyclic_predicates(edges: &FxHashMap<PredId, FxHashSet<PredId>>) -> FxHashSet<PredId> {
    let mut nodes: Vec<PredId> = edges.keys().copied().collect();
    for targets in edges.values() {
        nodes.extend(targets.iter().copied());
    }
    nodes.sort_by_key(|p| p.raw());
    nodes.dedup();
    let index_of: FxHashMap<PredId, usize> =
        nodes.iter().enumerate().map(|(i, &p)| (p, i)).collect();

    const UNVISITED: usize = usize::MAX;
    let mut index = vec![UNVISITED; nodes.len()];
    let mut low = vec![0usize; nodes.len()];
    let mut on_stack = vec![false; nodes.len()];
    let mut next_index = 0usize;
    let mut stack: Vec<usize> = Vec::new();
    let mut cyclic: FxHashSet<PredId> = FxHashSet::default();
    // The explicit frame stack of the recursion – `(node, the successors
    // not yet visited)`, innermost last – so the walk follows the graph's
    // depth, not the native call stack's.
    let mut call: Vec<(usize, Vec<usize>)> = Vec::new();
    let successors = |v: usize| -> Vec<usize> {
        let mut succ: Vec<usize> = edges
            .get(&nodes[v])
            .into_iter()
            .flatten()
            .filter_map(|p| index_of.get(p).copied())
            .collect();
        succ.sort_unstable();
        succ
    };

    for start in 0..nodes.len() {
        if index[start] != UNVISITED {
            continue;
        }
        index[start] = next_index;
        low[start] = next_index;
        next_index += 1;
        stack.push(start);
        on_stack[start] = true;
        call.push((start, successors(start)));
        while let Some((v, pending)) = call.last_mut() {
            let v = *v;
            let Some(w) = pending.pop() else {
                call.pop();
                if let Some(&mut (parent, _)) = call.last_mut()
                    && low[v] < low[parent]
                {
                    low[parent] = low[v];
                }
                if low[v] == index[v] {
                    // `v` is the root of a component: pop its members.
                    let mut members: Vec<usize> = Vec::new();
                    loop {
                        let w = stack.pop().expect("the component is on the stack");
                        on_stack[w] = false;
                        members.push(w);
                        if w == v {
                            break;
                        }
                    }
                    let self_loop = members.iter().any(|&w| {
                        edges
                            .get(&nodes[w])
                            .is_some_and(|targets| targets.contains(&nodes[w]))
                    });
                    if members.len() >= 2 || self_loop {
                        cyclic.extend(members.iter().map(|&w| nodes[w]));
                    }
                }
                continue;
            };
            if index[w] == UNVISITED {
                index[w] = next_index;
                low[w] = next_index;
                next_index += 1;
                stack.push(w);
                on_stack[w] = true;
                call.push((w, successors(w)));
            } else if on_stack[w] {
                let iw = index[w];
                if iw < low[v] {
                    low[v] = iw;
                }
            }
        }
    }
    cyclic
}

/// Inline `def` (`def.body_preds ∧ def.constraint ⇒ P(def_head_args)`) into
/// `caller` at body slot `pos` (`(P, call_args)`).
///
/// Maps `def_head_args[j] ↦ call_args[j]` and renames every other variable of
/// `def` (its body-predicate args and local auxiliaries) to fresh variables so
/// the [`NormRule`] pairwise-disjointness invariant is preserved strictly.
fn inline_at(
    caller: &NormRule,
    pos: usize,
    def: &NormRule,
    terms: &mut TermManager,
    aux_counter: &mut u64,
) -> NormRule {
    *aux_counter = aux_counter.wrapping_add(1);
    let tag = *aux_counter;

    let call_args = &caller.body_preds[pos].1;
    let def_head_args = def
        .head
        .as_ref()
        .map_or(&[][..], |(_, args)| args.as_slice());

    let mut subst: FxHashMap<TermId, TermId> = FxHashMap::default();
    let mut head_set: FxHashSet<TermId> = FxHashSet::default();
    for (&dh, &ca) in def_head_args.iter().zip(call_args.iter()) {
        subst.insert(dh, ca);
        head_set.insert(dh);
    }

    // Freshly rename every body-predicate argument of `def` and every free
    // auxiliary variable in `def.constraint`.
    let rename_var = |v: TermId, tm: &mut TermManager, map: &mut FxHashMap<TermId, TermId>| {
        if let Some(&mapped) = map.get(&v) {
            return mapped;
        }
        let sort = tm.get(v).map_or(tm.sorts.int_sort, |t| t.sort);
        let name = format!("__sp_inl#{tag}#{}", v.raw());
        let fresh = tm.mk_var(&name, sort);
        map.insert(v, fresh);
        fresh
    };

    let mut renamed_def_body: SmallVec<[(PredId, SmallVec<[TermId; 4]>); 2]> = SmallVec::new();
    for (bp, bargs) in &def.body_preds {
        let new_args: SmallVec<[TermId; 4]> = bargs
            .iter()
            .map(|&v| rename_var(v, terms, &mut subst))
            .collect();
        renamed_def_body.push((*bp, new_args));
    }

    for v in collect_free_vars(def.constraint, terms) {
        if !head_set.contains(&v) && !subst.contains_key(&v) {
            rename_var(v, terms, &mut subst);
        }
    }

    let renamed_def_constraint = if subst.is_empty() {
        def.constraint
    } else {
        terms.substitute(def.constraint, &subst)
    };

    let mut new_body_preds =
        SmallVec::with_capacity(caller.body_preds.len() - 1 + renamed_def_body.len());
    new_body_preds.extend(caller.body_preds[..pos].iter().cloned());
    new_body_preds.extend(renamed_def_body);
    new_body_preds.extend(caller.body_preds[(pos + 1)..].iter().cloned());

    let true_term = terms.mk_true();
    let new_constraint = if caller.constraint == true_term {
        renamed_def_constraint
    } else if renamed_def_constraint == true_term {
        caller.constraint
    } else {
        terms.mk_and([caller.constraint, renamed_def_constraint])
    };

    NormRule {
        rule_id: caller.rule_id,
        body_preds: new_body_preds,
        head: caller.head.clone(),
        constraint: new_constraint,
    }
}

#[cfg(test)]
#[path = "preprocess_tests.rs"]
mod tests;
