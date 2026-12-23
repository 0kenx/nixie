//! The cone of influence of a state predicate over an `Init`/`Next` pair
//! (Clarke, Grumberg, Peled, *Model Checking*, §2.3 – the slicing of a
//! model to what a property can observe).
//!
//! A variable the property does not read, and that no variable in the
//! property's cone reads in `Init` or `Next`, cannot change the verdict:
//! every behaviour of the specification, restricted to the cone, is a
//! behaviour of the slice. The slice is therefore searched, and its `Sat`
//! candidates confirmed against the specification ([`Slice`] says what the
//! two directions are).
//!
//! The projection keeps an atom when it reads a name of the cone – a state
//! variable, or a skolem witness a kept atom also reads. A conjunct that
//! reads none is left out (`TRUE` in its place). A **disjunct** that reads
//! none leaves the whole disjunction out: taken, it says nothing about the
//! cone, so the cone's next values are unconstrained whichever way it goes –
//! and that is the honest projection, not a lost case.
//!
//! ```
//! use nixie_tla::kera::{Kera, KeraRef, Name};
//! use nixie_tla::slice::slice;
//!
//! # fn main() {
//! let var = |n: &str| Kera::Var(Name::from(n)).rc();
//! let prime = |n: &str| Kera::Prime(var(n)).rc();
//! let eq = |a: KeraRef, b: KeraRef| Kera::Eq(a, b).rc();
//! let init = Kera::And(vec![eq(var("x"), Kera::Int("0".into()).rc()),
//!                           eq(var("y"), Kera::Int("0".into()).rc())]).rc();
//! let hold_x = eq(prime("x"), var("x"));
//! let hold_y = eq(prime("y"), var("y"));
//! let state = ["x".to_string(), "y".to_string()];
//! let property = [eq(var("x"), Kera::Int("0".into()).rc())];
//! // Both variables stay fixed. Only x matters to the property.
//! let next = Kera::And(vec![hold_x.clone(), hold_y.clone()]).rc();
//! let s = slice(&init, &next, &property, &state)
//!     .expect("y is outside the cone of x");
//! assert_eq!(s.dropped, vec!["y".to_string()]);
//! assert_eq!(s.next, hold_x);
//! assert_eq!(s.init, eq(var("x"), Kera::Int("0".into()).rc()));
//! // With OR, the branch that fixes only y leaves x unconstrained.
//! let either = Kera::Or(vec![hold_x, hold_y]).rc();
//! assert!(slice(&init, &either, &property, &state).is_none());
//! # }
//! ```
//!
//! What the slice does **not** promise: that a behaviour of the slice is the
//! projection of one of the specification. A disjunct left out may be one
//! the specification can take only so often (`x' = x + 1 /\ c' = c + 1 /\
//! c' <= 3` with `c` out of the cone), and the slice then runs on past where
//! the specification stops. So a `Sat` of the slice is a candidate, and the
//! caller asks the specification about it; an `Unsat` is the answer.

use std::collections::HashSet;
use std::sync::Arc;

use crate::kera::{Kera, KeraRef};
use crate::lower::is_skolem_witness;

/// A specification reduced to the cone of one property (or of several read
/// together).
#[derive(Debug, Clone, PartialEq)]
pub struct Slice {
    /// The initial predicate, projected: `TRUE` when no conjunct of `Init`
    /// reads the cone.
    pub init: KeraRef,
    /// The next-state action, projected.
    pub next: KeraRef,
    /// The names the projection kept, sorted: the state variables of the
    /// cone and the skolem witnesses a kept atom reads.
    pub kept: Vec<String>,
    /// The state variables the projection left out, sorted.
    pub dropped: Vec<String>,
}

/// Whether a free name is read at a step: a state variable, or a skolem
/// witness (`\E i \in Nat : …` picks one per step). A `CONSTANT` is the same
/// in every state and is never sliced.
fn per_step(name: &str, state: &HashSet<String>) -> bool {
    state.contains(name) || is_skolem_witness(name)
}

/// Every per-step name `root` reads, into `out`.
fn reads(root: &KeraRef, state: &HashSet<String>, out: &mut HashSet<String>) {
    let mut seen: HashSet<*const Kera> = HashSet::new();
    let mut stack = vec![Arc::clone(root)];
    while let Some(t) = stack.pop() {
        if !seen.insert(Arc::as_ptr(&t)) {
            continue;
        }
        if let Kera::Var(n) = t.as_ref()
            && per_step(n.as_str(), state)
        {
            out.insert(n.as_str().to_string());
        }
        stack.extend(t.as_ref().children().cloned());
    }
}

/// The nodes of the terms whose subtree reads a name of `relevant`, by
/// pointer: what [`project`] keeps.
type Mark = HashSet<*const Kera>;

/// Mark, bottom-up over the DAG (a lowered term is shared).
fn marked(roots: &[KeraRef], relevant: &HashSet<String>) -> Mark {
    let mut mark: Mark = HashSet::new();
    for root in roots {
        let mut seen: HashSet<*const Kera> = HashSet::new();
        let mut stack = vec![(Arc::clone(root), false)];
        while let Some((t, visited)) = stack.pop() {
            let at = Arc::as_ptr(&t);
            if visited {
                let hit = match t.as_ref() {
                    Kera::Var(n) => relevant.contains(n.as_str()),
                    _ => t
                        .as_ref()
                        .children()
                        .any(|c| mark.contains(&Arc::as_ptr(c))),
                };
                if hit {
                    mark.insert(at);
                }
                continue;
            }
            if !seen.insert(at) {
                continue;
            }
            stack.push((Arc::clone(&t), true));
            for c in t.as_ref().children() {
                stack.push((Arc::clone(c), false));
            }
        }
    }
    mark
}

/// The projection of `t` onto the marked nodes: `None` when nothing in `t`
/// constrains the cone (it stands for `TRUE` wherever it was written).
///
/// A node is descended into only where the descent is meaning-preserving:
/// the connectives, and the body of a bounded quantifier. Everything else
/// is kept whole or left out – a negation of a compound formula included,
/// because which conjunct of `~(A /\ B)` may go depends on the polarity,
/// and keeping it is always sound.
fn project(t: &KeraRef, mark: &Mark, left_out: &mut usize) -> Option<KeraRef> {
    nixie_base::stack_guard!(None);
    if !mark.contains(&Arc::as_ptr(t)) {
        *left_out += 1;
        return None;
    }
    match t.as_ref() {
        Kera::And(xs) => {
            let mut ys: Vec<KeraRef> = Vec::with_capacity(xs.len());
            let mut as_written = true;
            for x in xs {
                match project(x, mark, left_out) {
                    None => as_written = false,
                    Some(y) => {
                        as_written &= Arc::ptr_eq(&y, x);
                        ys.push(y);
                    }
                }
            }
            debug_assert!(!ys.is_empty(), "a marked conjunction keeps a conjunct");
            if as_written {
                Some(Arc::clone(t))
            } else if ys.len() == 1 {
                ys.pop()
            } else {
                Some(Kera::And(ys).rc())
            }
        }
        Kera::Or(xs) => {
            // A disjunct that says nothing about the cone, taken, leaves its
            // next values free: so does the whole disjunction then.
            if xs.iter().any(|x| !mark.contains(&Arc::as_ptr(x))) {
                *left_out += 1;
                return None;
            }
            let mut ys: Vec<KeraRef> = Vec::with_capacity(xs.len());
            let mut as_written = true;
            for x in xs {
                // A marked disjunct keeps itself; were it ever not to, the
                // disjunct as written stands in – kept, never lost.
                let y = project(x, mark, left_out).unwrap_or_else(|| Arc::clone(x));
                as_written &= Arc::ptr_eq(&y, x);
                if !ys.contains(&y) {
                    ys.push(y);
                }
            }
            if as_written {
                Some(Arc::clone(t))
            } else if ys.len() == 1 {
                ys.pop()
            } else {
                Some(Kera::Or(ys).rc())
            }
        }
        Kera::Ite(c, a, b) => {
            let pa = project(a, mark, left_out);
            let pb = project(b, mark, left_out);
            match (pa, pb) {
                (Some(pa), Some(pb)) => {
                    if Arc::ptr_eq(&pa, a) && Arc::ptr_eq(&pb, b) {
                        Some(Arc::clone(t))
                    } else {
                        Some(Kera::Ite(Arc::clone(c), pa, pb).rc())
                    }
                }
                // `IF c THEN a ELSE b` with `a` gone: when `c` holds,
                // anything goes.
                (None, Some(pb)) => Some(Kera::Or(vec![Kera::Not(Arc::clone(c)).rc(), pb]).rc()),
                (Some(pa), None) => Some(Kera::Ite(Arc::clone(c), pa, Kera::Bool(true).rc()).rc()),
                (None, None) => None,
            }
        }
        Kera::Forall { body, .. } | Kera::Exists { body, .. } => {
            // The body is the formula; the range is a term, kept as written
            // (its reads join the cone). A body that constrains nothing
            // leaves the quantifier as a condition on the state its range
            // reads – which is why the node is marked at all.
            let Some(pb) = project(body, mark, left_out) else {
                return Some(Arc::clone(t));
            };
            if Arc::ptr_eq(&pb, body) {
                return Some(Arc::clone(t));
            }
            match t.as_ref() {
                Kera::Forall { var, set, .. } => Some(
                    Kera::Forall {
                        var: var.clone(),
                        set: Arc::clone(set),
                        body: pb,
                    }
                    .rc(),
                ),
                Kera::Exists { var, set, .. } => Some(
                    Kera::Exists {
                        var: var.clone(),
                        set: Arc::clone(set),
                        body: pb,
                    }
                    .rc(),
                ),
                _ => Some(Arc::clone(t)),
            }
        }
        _ => Some(Arc::clone(t)),
    }
}

/// The slice of `init`/`next` for the state predicate(s) `props` read
/// together, over the state variables `state_vars`.
///
/// `None` when there is no slice to make: every state variable the three
/// read is in the cone, or the projected action says nothing (`TRUE`) –
/// which is the exact projection of a `Next` with a disjunct the cone
/// never sees, and worth as much as no transition relation at all.
#[must_use]
pub fn slice(
    init: &KeraRef,
    next: &KeraRef,
    props: &[KeraRef],
    state_vars: &[String],
) -> Option<Slice> {
    let state: HashSet<String> = state_vars.iter().cloned().collect();
    let mut relevant: HashSet<String> = HashSet::new();
    for p in props {
        reads(p, &state, &mut relevant);
    }
    let (pinit, pnext, left_out) = loop {
        let mark = marked(&[Arc::clone(init), Arc::clone(next)], &relevant);
        let mut left_out = 0usize;
        let pinit = project(init, &mark, &mut left_out);
        let pnext = project(next, &mark, &mut left_out);
        // The cone closes over what the projections still read.
        let mut grew = false;
        for t in [&pinit, &pnext].into_iter().flatten() {
            let mut now = HashSet::new();
            reads(t, &state, &mut now);
            for n in now {
                grew |= relevant.insert(n);
            }
        }
        if !grew {
            break (pinit, pnext, left_out);
        }
    };
    let mut mentioned = HashSet::new();
    reads(init, &state, &mut mentioned);
    reads(next, &state, &mut mentioned);
    for p in props {
        reads(p, &state, &mut mentioned);
    }
    let mut dropped: Vec<String> = mentioned
        .iter()
        .filter(|n| state.contains(*n) && !relevant.contains(*n))
        .cloned()
        .collect();
    dropped.sort();
    if dropped.is_empty() || left_out == 0 {
        return None;
    }
    let next = pnext.unwrap_or_else(|| Kera::Bool(true).rc());
    if matches!(next.as_ref(), Kera::Bool(true)) {
        return None;
    }
    let mut kept: Vec<String> = relevant.iter().cloned().collect();
    kept.sort();
    Some(Slice {
        init: pinit.unwrap_or_else(|| Kera::Bool(true).rc()),
        next,
        kept,
        dropped,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kera::{ArithOp, CmpOp, Name};

    fn var(n: &str) -> KeraRef {
        Kera::Var(Name::from(n.to_string())).rc()
    }

    fn prime(n: &str) -> KeraRef {
        Kera::Prime(var(n)).rc()
    }

    fn eq(a: KeraRef, b: KeraRef) -> KeraRef {
        Kera::Eq(a, b).rc()
    }

    fn int(n: u64) -> KeraRef {
        Kera::Int(n.to_string()).rc()
    }

    fn and(xs: Vec<KeraRef>) -> KeraRef {
        Kera::And(xs).rc()
    }

    fn or(xs: Vec<KeraRef>) -> KeraRef {
        Kera::Or(xs).rc()
    }

    fn names(xs: &[&str]) -> Vec<String> {
        xs.iter().map(|s| s.to_string()).collect()
    }

    fn counters(n: usize) -> (KeraRef, KeraRef) {
        // `x_i = 0` each; a step increments one and leaves the others.
        let init = and((0..n).map(|i| eq(var(&format!("x{i}")), int(0))).collect());
        let disjuncts = (0..n)
            .map(|i| {
                and((0..n)
                    .map(|j| {
                        if i == j {
                            let plus =
                                Kera::Arith(ArithOp::Add, var(&format!("x{j}")), int(1)).rc();
                            eq(prime(&format!("x{j}")), plus)
                        } else {
                            eq(prime(&format!("x{j}")), var(&format!("x{j}")))
                        }
                    })
                    .collect())
            })
            .collect();
        (init, or(disjuncts))
    }

    #[test]
    fn the_other_counters_leave_the_slice() {
        let (init, next) = counters(4);
        let property = var("x0");
        let s = slice(&init, &next, &[property], &names(&["x0", "x1", "x2", "x3"]))
            .expect("three counters are outside the cone");
        assert_eq!(s.dropped, names(&["x1", "x2", "x3"]));
        assert_eq!(s.kept, names(&["x0"]));
        assert_eq!(s.init, eq(var("x0"), int(0)));
        // Two disjuncts survive: `x0' = x0 + 1` and `x0' = x0`; the three
        // that became identical are one.
        let Kera::Or(xs) = s.next.as_ref() else {
            panic!("the projected action is a disjunction");
        };
        assert_eq!(xs.len(), 2);
        assert!(xs.contains(&eq(prime("x0"), var("x0"))));
    }

    #[test]
    fn a_variable_the_assignments_read_joins_the_cone() {
        let (init, _) = counters(2);
        // `x0' = x0 + x1` in place of `x0' = x0 + 1`.
        let next = or(vec![
            and(vec![
                eq(
                    prime("x0"),
                    Kera::Arith(ArithOp::Add, var("x0"), var("x1")).rc(),
                ),
                eq(prime("x1"), var("x1")),
            ]),
            eq(prime("x0"), var("x0")),
        ]);
        let property = var("x0");
        assert!(
            slice(&init, &next, &[property], &names(&["x0", "x1"])).is_none(),
            "x0's next value reads x1"
        );
    }

    #[test]
    fn a_disjunct_outside_the_cone_is_the_whole_disjunction() {
        let (init, _) = counters(2);
        // A step that moves only `x1`: taken, `x0`'s next value is free.
        let next = or(vec![eq(prime("x0"), var("x0")), eq(prime("x1"), var("x1"))]);
        assert!(slice(&init, &next, &[var("x0")], &names(&["x0", "x1"])).is_none());
        // Alone (no disjunct about `x1`), the slice is exact.
        let next = eq(prime("x0"), var("x0"));
        let s = slice(&init, &next, &[var("x0")], &names(&["x0", "x1"]))
            .expect("x1 is never read by the projection");
        assert_eq!(s.next, next);
        assert_eq!(s.dropped, names(&["x1"]));
    }

    #[test]
    fn a_guard_the_step_reads_stays_with_its_disjunct() {
        let (init, _) = counters(2);
        let next = or(vec![
            and(vec![eq(prime("x0"), int(1)), eq(prime("x1"), var("x1"))]),
            and(vec![eq(prime("x0"), int(2)), eq(prime("x1"), int(3))]),
        ]);
        let s = slice(&init, &next, &[var("x0")], &names(&["x0", "x1"]))
            .expect("the assignments to x1 say nothing about x0");
        assert_eq!(s.dropped, names(&["x1"]));
        let Kera::Or(xs) = s.next.as_ref() else {
            panic!("a disjunction");
        };
        assert_eq!(xs.len(), 2);
        assert_eq!(xs[0], eq(prime("x0"), int(1)));
        assert_eq!(xs[1], eq(prime("x0"), int(2)));
    }

    #[test]
    fn a_witness_a_kept_atom_reads_keeps_its_own_constraint() {
        let (init, _) = counters(2);
        let witness = "k!skolem1";
        let next = and(vec![
            Kera::In(var(witness), var("Nat")).rc(),
            eq(prime("x0"), var(witness)),
            eq(prime("x1"), var("x1")),
        ]);
        let s = slice(&init, &next, &[var("x0")], &names(&["x0", "x1"])).expect("x1 is outside");
        assert_eq!(s.dropped, names(&["x1"]));
        assert!(s.kept.iter().any(|k| k == witness));
        // `k \in Nat` stays: the witness the assignment reads is bounded by it.
        let Kera::And(xs) = s.next.as_ref() else {
            panic!("a conjunction");
        };
        assert_eq!(xs.len(), 2);
        assert_eq!(xs[0], Kera::In(var(witness), var("Nat")).rc());
    }

    #[test]
    fn a_quantifier_whose_body_is_in_the_cone_keeps_its_range() {
        let (init, _) = counters(2);
        let body = and(vec![eq(prime("x0"), var("i")), eq(prime("x1"), var("x1"))]);
        let next = Kera::Exists {
            var: Name::from("i"),
            set: Kera::Range(int(1), var("x1")).rc(),
            body,
        }
        .rc();
        // The range reads `x1`: it decides what `x0` can become.
        assert!(slice(&init, &next, &[var("x0")], &names(&["x0", "x1"])).is_none());
    }

    #[test]
    fn a_quantifier_whose_body_leaves_the_cone_keeps_its_range() {
        let (init, _) = counters(2);
        // `\A i \in 1..x0 : Limit >= i` – a condition on the state through
        // its range (`Limit` is a constant), saying nothing about `x0`'s next
        // value. It stays whole: it can still fail, and the disjunct with it.
        let next = Kera::Forall {
            var: Name::from("i"),
            set: Kera::Range(int(1), var("x0")).rc(),
            body: Kera::Cmp(CmpOp::Ge, var("Limit"), var("i")).rc(),
        }
        .rc();
        let s =
            slice(&init, &next, &[var("x0")], &names(&["x0", "x1"])).expect("nothing assigns x0");
        assert_eq!(s.dropped, names(&["x1"]));
        assert_eq!(s.next, next);
    }

    #[test]
    fn a_range_over_a_cone_variable_binds_the_assignment_under_it() {
        let (init, _) = counters(2);
        // `\E i \in 1..x0 : x0' = i`: what `x0` can become reads `x0`.
        let next = Kera::Exists {
            var: Name::from("i"),
            set: Kera::Range(int(1), var("x0")).rc(),
            body: and(vec![eq(prime("x0"), var("i")), eq(prime("x1"), var("x1"))]),
        }
        .rc();
        let s = slice(&init, &next, &[var("x0")], &names(&["x0", "x1"])).expect("x1 is outside");
        assert_eq!(
            s.next,
            Kera::Exists {
                var: Name::from("i"),
                set: Kera::Range(int(1), var("x0")).rc(),
                body: eq(prime("x0"), var("i")),
            }
            .rc()
        );
    }

    #[test]
    fn a_range_over_another_state_variable_takes_it_along() {
        let (init, _) = counters(2);
        let next = Kera::Exists {
            var: Name::from("i"),
            set: Kera::Range(int(1), var("x1")).rc(),
            body: and(vec![eq(prime("x0"), var("i")), eq(prime("x1"), var("x1"))]),
        }
        .rc();
        // The range reads `x1`: it decides what `x0` can become.
        assert!(slice(&init, &next, &[var("x0")], &names(&["x0", "x1"])).is_none());
    }

    #[test]
    fn a_negation_of_a_compound_formula_is_kept_whole() {
        let (init, _) = counters(2);
        let next = Kera::Not(and(vec![
            eq(prime("x0"), var("x0")),
            eq(prime("x1"), int(7)),
        ]))
        .rc();
        let s = slice(&init, &next, &[var("x0")], &names(&["x0", "x1"]));
        // `~(x0' = x0 /\ x1' = 7)`: which conjunct failed is the state's
        // business – the formula is kept, and `x1` with it.
        assert!(s.is_none());
    }

    #[test]
    fn an_ite_branch_that_left_the_cone_becomes_its_condition() {
        let (init, _) = counters(2);
        let c = Kera::Cmp(CmpOp::Lt, var("x0"), int(3)).rc();
        let next = Kera::Ite(
            Arc::clone(&c),
            eq(prime("x0"), int(9)),
            and(vec![eq(prime("x0"), var("x0")), eq(prime("x1"), var("x1"))]),
        )
        .rc();
        let s = slice(&init, &next, &[var("x0")], &names(&["x0", "x1"])).expect("x1 is outside");
        assert_eq!(
            s.next,
            Kera::Ite(c, eq(prime("x0"), int(9)), eq(prime("x0"), var("x0"))).rc()
        );
    }

    #[test]
    fn everything_read_is_no_slice() {
        let (init, next) = counters(3);
        let property = and(vec![var("x0"), var("x1"), var("x2")]);
        assert!(slice(&init, &next, &[property], &names(&["x0", "x1", "x2"])).is_none());
        // Nor is a formula with nothing to leave out: `Init`'s `TRUE`.
        let init = and(vec![Kera::Bool(true).rc(), eq(var("x0"), int(0))]);
        let next = eq(prime("x0"), var("x0"));
        assert!(slice(&init, &next, &[var("x0")], &names(&["x0"])).is_none());
    }

    #[test]
    fn the_projection_of_a_true_initial_predicate_is_true() {
        let (_, _) = counters(2);
        let next = eq(prime("x0"), var("x0"));
        // `x0` is never given a value: its first state is any.
        let init = eq(var("x1"), int(0));
        let s = slice(&init, &next, &[var("x0")], &names(&["x0", "x1"])).expect("x1 is outside");
        assert_eq!(s.init, Kera::Bool(true).rc());
    }
}
