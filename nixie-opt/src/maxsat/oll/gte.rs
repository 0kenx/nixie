//! The generalized totalizer (Joshi, Martins & Manquinho, "Generalized
//! totalizer encoding for pseudo-Boolean constraints", CP 2015): the
//! encoding the linear-search phase bounds the reformulated objective with.
//!
//! A balanced binary tree over the weighted inputs; each node has one output
//! literal per sum its subtree can reach, and the clauses `l_a ∧ r_b →
//! o_{a+b}` (with `l_0`, `r_0` true) force, for every assignment, the output
//! of the subtree's actual weighted sum. Sums at or above `cap` share one
//! output, so a node has at most `cap` outputs: the encoding that bounds a
//! sum below `cap` needs no more. The root's outputs are chained (a larger
//! value implies each smaller one), so assuming the least output of value
//! at least `k` false says "the weighted sum is below `k`", for any
//! `k ≤ cap`. On unit weights it is the totalizer.

use std::collections::BTreeMap;

use nixie_sat::{Lit, Var};
use smallvec::{SmallVec, smallvec};

/// The root outputs, by value (ascending), and the clauses that define them.
pub(super) struct Gte {
    pub outputs: Vec<(u128, Lit)>,
    pub clauses: Vec<SmallVec<[Lit; 3]>>,
}

/// Build the encoding of `inputs` (literal, weight > 0), allocating
/// variables from `next_var`. `None` when the clauses would exceed
/// `max_clauses`; `next_var` is then left as it was.
pub(super) fn build(
    inputs: &[(Lit, u128)],
    cap: u128,
    max_clauses: usize,
    next_var: &mut u32,
) -> Option<Gte> {
    let mut gte = Gte {
        outputs: Vec::new(),
        clauses: Vec::new(),
    };
    if inputs.is_empty() || cap == 0 {
        return Some(gte);
    }
    let mut fresh = *next_var;
    let outputs = node(inputs, cap, max_clauses, &mut fresh, &mut gte.clauses)?;
    // Order the root: `o_{v'} → o_v` for consecutive values `v < v'`, so
    // one assumption `¬o_k` bounds the sum below `k`.
    for pair in outputs.windows(2) {
        gte.clauses.push(smallvec![pair[1].1.negate(), pair[0].1]);
    }
    *next_var = fresh;
    gte.outputs = outputs;
    Some(gte)
}

fn node(
    inputs: &[(Lit, u128)],
    cap: u128,
    max_clauses: usize,
    next_var: &mut u32,
    clauses: &mut Vec<SmallVec<[Lit; 3]>>,
) -> Option<Vec<(u128, Lit)>> {
    nixie_base::stack_guard!(None);
    if let [(lit, w)] = inputs {
        return Some(vec![((*w).min(cap), *lit)]);
    }
    let (a, b) = inputs.split_at(inputs.len() / 2);
    let left = node(a, cap, max_clauses, next_var, clauses)?;
    let right = node(b, cap, max_clauses, next_var, clauses)?;
    let mut out: BTreeMap<u128, Lit> = BTreeMap::new();
    let mut out_lit = |v: u128, next_var: &mut u32| -> Lit {
        *out.entry(v).or_insert_with(|| {
            let l = Lit::pos(Var(*next_var));
            *next_var += 1;
            l
        })
    };
    // `None` stands for the always-true `l_0` / `r_0`.
    let with_zero = |side: &[(u128, Lit)]| -> Vec<(u128, Option<Lit>)> {
        std::iter::once((0, None))
            .chain(side.iter().map(|&(v, l)| (v, Some(l))))
            .collect()
    };
    for &(x, lx) in &with_zero(&left) {
        for &(y, ly) in &with_zero(&right) {
            if lx.is_none() && ly.is_none() {
                continue;
            }
            let o = out_lit((x + y).min(cap), next_var);
            // `lx ∧ ly → o`; a side that is `l_0` drops out.
            let clause: SmallVec<[Lit; 3]> = match (lx, ly) {
                (Some(p), Some(q)) => smallvec![p.negate(), q.negate(), o],
                (Some(p), None) | (None, Some(p)) => smallvec![p.negate(), o],
                (None, None) => continue,
            };
            clauses.push(clause);
            if clauses.len() > max_clauses {
                return None;
            }
        }
    }
    Some(out.into_iter().collect())
}
