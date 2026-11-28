use crate::cube::{CubeConfig, CubeGenerator};
use crate::literal::Var;
use nixie_core::ast::{TermId, TermKind, TermManager};
use nixie_core::error::Result;
use nixie_core::tactic::{Goal, TacticResult};
use std::collections::HashMap;

/// Generates cube-based sub-goals guided by variable occurrence activity.
pub struct CubeImproveTactic<'a> {
    manager: &'a mut TermManager,
    config: CubeConfig,
}

impl<'a> CubeImproveTactic<'a> {
    /// Create a new cube-improve tactic.
    pub fn new(manager: &'a mut TermManager) -> Self {
        let config = CubeConfig {
            vsids_guided: true,
            min_cube_size: 1,
            ..CubeConfig::default()
        };
        Self { manager, config }
    }

    /// Apply the tactic and split the goal into cube-constrained sub-goals.
    pub fn apply_mut(&mut self, goal: &Goal) -> Result<TacticResult> {
        let vars = collect_boolean_vars(self.manager, &goal.assertions);
        if vars.is_empty() {
            return Ok(TacticResult::NotApplicable);
        }

        let activity = collect_activity(self.manager, &goal.assertions, &vars);
        let generator = CubeGenerator::new(vars.len(), self.config.clone());
        let cubes = generator.generate_vsids_guided(&activity);
        if cubes.is_empty() {
            return Ok(TacticResult::NotApplicable);
        }

        let subgoals = cubes
            .into_iter()
            .map(|cube| {
                let mut assertions = goal.assertions.clone();
                for lit in cube.literals {
                    let term = vars[lit.var().index()];
                    assertions.push(if lit.is_pos() {
                        term
                    } else {
                        self.manager.mk_not(term)
                    });
                }

                Goal {
                    assertions,
                    precision: goal.precision,
                }
            })
            .collect();

        Ok(TacticResult::SubGoals(subgoals))
    }
}

/// Push the sub-terms of `term` onto `stack` in reverse order, so that a
/// LIFO `Vec` work-stack pops them left-to-right – reproducing exactly the
/// pre-order, left-to-right traversal of the former recursive walks.
///
/// Leaves and term kinds this tactic does not descend into (numerals,
/// quantifiers, bit-vector operations, ...) push nothing, which is the same
/// no-op the recursive `_ => {}` arms performed.
fn push_sub_terms(manager: &TermManager, term: TermId, stack: &mut Vec<TermId>) {
    let Some(node) = manager.get(term) else {
        return;
    };
    match &node.kind {
        TermKind::Not(inner) => stack.push(*inner),
        TermKind::And(args)
        | TermKind::Or(args)
        | TermKind::Distinct(args)
        | TermKind::Add(args)
        | TermKind::Mul(args) => stack.extend(args.iter().rev().copied()),
        TermKind::Implies(lhs, rhs)
        | TermKind::Eq(lhs, rhs)
        | TermKind::Lt(lhs, rhs)
        | TermKind::Le(lhs, rhs)
        | TermKind::Gt(lhs, rhs)
        | TermKind::Ge(lhs, rhs)
        | TermKind::Sub(lhs, rhs) => {
            stack.push(*rhs);
            stack.push(*lhs);
        }
        TermKind::Ite(cond, then_branch, else_branch) => {
            stack.push(*else_branch);
            stack.push(*then_branch);
            stack.push(*cond);
        }
        _ => {}
    }
}

fn collect_boolean_vars(manager: &TermManager, assertions: &[TermId]) -> Vec<TermId> {
    let mut ordered = Vec::new();
    let mut seen = std::collections::HashSet::new();
    let mut visited = std::collections::HashSet::new();
    for &assertion in assertions {
        collect_boolean_vars_in_term(manager, assertion, &mut seen, &mut visited, &mut ordered);
    }
    ordered
}

/// Collect the boolean variables reachable from `term`, in first-occurrence
/// pre-order.
///
/// Uses an explicit heap work-stack rather than recursion: assertion terms
/// come from user input, so nesting depth is attacker-controlled and this
/// function returns `()` – there is no channel through which a depth cap
/// could report that it gave up, so a cap could only silently drop
/// variables and corrupt the cube split.
///
/// `visited` is a genuine traversal-pruning set (the pre-existing `seen`
/// set only ever recorded `Var` nodes, so shared sub-terms of the
/// hash-consed DAG were re-expanded exponentially). Pruning cannot change
/// the result: a second visit to an already-fully-explored node can only
/// reach variables that are already in `seen`, and `seen` suppresses them.
fn collect_boolean_vars_in_term(
    manager: &TermManager,
    term: TermId,
    seen: &mut std::collections::HashSet<TermId>,
    visited: &mut std::collections::HashSet<TermId>,
    ordered: &mut Vec<TermId>,
) {
    let mut stack = vec![term];
    while let Some(current) = stack.pop() {
        if !visited.insert(current) {
            continue;
        }
        if let Some(TermKind::Var(_)) = manager.get(current).map(|node| &node.kind)
            && seen.insert(current)
        {
            ordered.push(current);
        }
        push_sub_terms(manager, current, &mut stack);
    }
}

fn collect_activity(
    manager: &TermManager,
    assertions: &[TermId],
    vars: &[TermId],
) -> HashMap<Var, f64> {
    let var_to_index: std::collections::HashMap<TermId, usize> = vars
        .iter()
        .enumerate()
        .map(|(idx, &var)| (var, idx))
        .collect();
    let mut activity = HashMap::new();

    for &assertion in assertions {
        bump_activity(manager, assertion, &var_to_index, &mut activity);
    }

    activity
}

/// Bump the activity score of every variable occurring in `term`.
///
/// Like [`collect_boolean_vars_in_term`], this runs on an explicit heap
/// work-stack: assertion nesting is attacker-controlled and the function
/// returns `()`, so a depth cap could only silently skew the heuristic.
///
/// Each *distinct* sub-term of the hash-consed DAG is visited once per
/// assertion. The recursive form instead walked the term's tree unfolding,
/// so a variable under a shared node was counted once per path reaching it
/// – exponentially many times for a DAG with sharing. Counting DAG
/// occurrences is both the intended "how many places does this variable
/// appear" measure and the only one computable in polynomial time.
fn bump_activity(
    manager: &TermManager,
    term: TermId,
    var_to_index: &std::collections::HashMap<TermId, usize>,
    activity: &mut HashMap<Var, f64>,
) {
    let mut visited = std::collections::HashSet::new();
    let mut stack = vec![term];
    while let Some(current) = stack.pop() {
        if !visited.insert(current) {
            continue;
        }
        if let Some(TermKind::Var(_)) = manager.get(current).map(|node| &node.kind)
            && let Some(&idx) = var_to_index.get(&current)
        {
            let entry = activity.entry(Var::new(idx as u32)).or_insert(0.0);
            *entry += 1.0;
        }
        push_sub_terms(manager, current, &mut stack);
    }
}

#[cfg(test)]
mod tests;
