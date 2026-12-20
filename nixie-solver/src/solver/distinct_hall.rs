//! Hall's condition for an integer `distinct` over bounded arguments (issue
//! #218).
//!
//! More than `b − a + 1` integers confined to `[a, b]` cannot be pairwise
//! distinct.  Every integer `distinct` registers its arguments when encoded
//! (`DistinctState::numeric_distinct_specs`); before the search, the bounds
//! the goal states on those arguments – the comparison atoms with a numeral
//! on one side – are read once, and a `distinct` whose arguments overflow a
//! window gets one clause: the `distinct` negated, or any of the chosen bound
//! atoms negated.  The clause is implied by the theory under every
//! assignment, so it changes no verdict; where the bounds and the `distinct`
//! are asserted, unit propagation refutes the goal at the root, on every
//! solving route, before a decision is made.
//!
//! The rule is sufficient, never necessary: an argument without both bounds
//! takes part in no window.  A satisfiable arrangement with room to spare
//! concludes nothing.  The ends are the numerals' own, exact at any size.

use crate::prelude::*;
use nixie_core::ast::{TermId, TermKind, TermManager};
use num_bigint::BigInt;

use super::Solver;

/// The largest arity the rule reads: the sweep is quadratic in it.
const MAX_HALL_ARITY: usize = 512;

// Test-only: the comparison atoms `Solver::confined_ends` has visited on
// this thread.  The pass walks the atom table once per check; a walk per
// `distinct` was quadratic in the root (#264).
#[cfg(test)]
thread_local! {
    // stateless: a diagnostic counter (test builds only) of the comparison atoms the Hall pass visits.
    static HALL_ATOM_VISITS: core::cell::Cell<u64> = const { core::cell::Cell::new(0) };
}

/// One end of an argument's confinement: the integer bound, and the atom
/// that states it.
struct Bound {
    value: BigInt,
    atom: TermId,
}

struct Interval {
    lo: Bound,
    hi: Bound,
}

/// The intervals that sit in a window smaller than their number, or `None`
/// when no window is overloaded.
///
/// Sorts the intervals by lower end.  For each lower end `a` (every window's
/// lower end may be taken as some interval's, since lowering it only widens
/// the window), the intervals with `lo ≥ a` are swept by upper end: `count`
/// of them have `hi ≤ b` when the sweep reaches `b`, and `count` rises only
/// there while `b − a + 1` rises by one per step, so an overload shows at an
/// upper end.  The members are the intervals swept so far.
fn overloaded_window(intervals: &[Interval]) -> Option<Vec<usize>> {
    let mut order: Vec<usize> = (0..intervals.len()).collect();
    order.sort_by(|&x, &y| {
        intervals[x]
            .lo
            .value
            .cmp(&intervals[y].lo.value)
            .then(x.cmp(&y))
    });
    for (start, &first) in order.iter().enumerate() {
        let a = &intervals[first].lo.value;
        let mut by_hi: Vec<usize> = order[start..]
            .iter()
            .copied()
            .filter(|&i| &intervals[i].lo.value >= a)
            .collect();
        by_hi.sort_by(|&x, &y| {
            intervals[x]
                .hi
                .value
                .cmp(&intervals[y].hi.value)
                .then(x.cmp(&y))
        });
        let one = BigInt::from(1);
        for (count, &member) in by_hi.iter().enumerate() {
            let b = &intervals[member].hi.value;
            if BigInt::from(count + 1) > b - a + &one {
                return Some(by_hi[..=count].to_vec());
            }
        }
    }
    None
}

impl Solver {
    /// One clause per integer `distinct` whose stated bounds confine more of
    /// its arguments than their window has values (see the module docs).
    /// Each clause is asserted once; a later `pop` retracts it with its
    /// scope, and a later check may assert it again.
    pub(super) fn add_distinct_hall_lemmas(&mut self, manager: &mut TermManager) {
        let specs = self.distinct.numeric_distinct_specs.clone();
        // The bounds are read once for every `distinct`, not once each.  A
        // scan of the whole comparison-atom table per `distinct` was
        // quadratic in the root: 4.39 trillion instructions before the
        // first decision on `QF_IDL/vlsat3_c87`, whose 97,000 pairwise
        // `distinct`s each walked its 192,000 atoms (#264).
        let ends = self.confined_ends(&specs, manager);
        for (result, args) in specs {
            if args.len() > MAX_HALL_ARITY {
                continue;
            }
            let Some(intervals) = confined_intervals(&args, &ends) else {
                continue;
            };
            let Some(members) = overloaded_window(&intervals) else {
                continue;
            };
            let mut lits: Vec<TermId> = vec![manager.mk_not(result)];
            for member in members {
                lits.push(manager.mk_not(intervals[member].lo.atom));
                lits.push(manager.mk_not(intervals[member].hi.atom));
            }
            let lemma = manager.mk_or(lits);
            if !self.distinct.hall_lemmas.insert(lemma) {
                continue;
            }
            self.scopes
                .trail
                .push(crate::solver::trail::TrailOp::HallLemmaAdded { lemma });
            let lit = self.encode(lemma, manager);
            let _ = self.sat.add_clause([lit]);
        }
    }

    /// The bounds the goal's comparison atoms state on the arguments of
    /// `specs`, by argument: per argument its lower ends, then its upper
    /// ends, each in `var_to_constraint`'s own order.  One pass over that
    /// table, and a numeral is read only for an atom that bounds one of the
    /// arguments.
    fn confined_ends(
        &self,
        specs: &[(TermId, Vec<TermId>)],
        manager: &TermManager,
    ) -> FxHashMap<TermId, (Vec<Bound>, Vec<Bound>)> {
        use crate::solver::Constraint;
        let mut wanted: FxHashSet<TermId> = FxHashSet::default();
        for (_, args) in specs {
            wanted.extend(args.iter().copied());
        }
        let is_numeral =
            |t: TermId| matches!(manager.get(t).map(|d| &d.kind), Some(TermKind::IntConst(_)));
        let numeral = |t: TermId| match manager.get(t).map(|d| &d.kind) {
            Some(TermKind::IntConst(n)) => Some(n.clone()),
            _ => None,
        };
        let one = BigInt::from(1);
        let mut ends: FxHashMap<TermId, (Vec<Bound>, Vec<Bound>)> = FxHashMap::default();
        for (&var, constraint) in &self.atoms.var_to_constraint {
            #[cfg(test)]
            HALL_ATOM_VISITS.with(|v| v.set(v.get() + 1));
            let (lhs, rhs) = match constraint {
                Constraint::Le(lhs, rhs)
                | Constraint::Ge(lhs, rhs)
                | Constraint::Lt(lhs, rhs)
                | Constraint::Gt(lhs, rhs) => (*lhs, *rhs),
                _ => continue,
            };
            // Which side is the numeral, read without cloning it.
            let (term, term_is_lhs) = match (is_numeral(lhs), is_numeral(rhs)) {
                (false, true) => (lhs, true),
                (true, false) => (rhs, false),
                _ => continue,
            };
            if !wanted.contains(&term) {
                continue;
            }
            let Some(&atom) = self.atoms.var_to_term.get(var.index()) else {
                continue;
            };
            let c = if term_is_lhs {
                numeral(rhs)
            } else {
                numeral(lhs)
            };
            let Some(c) = c else { continue };
            // The side the numeral is on flips the comparison: `c ≤ t` bounds
            // `t` below, `t ≤ c` above; a strict comparison moves the end by
            // one, to the first integer it admits.
            let (le, ge, lt, gt) = (
                matches!(constraint, Constraint::Le(..)),
                matches!(constraint, Constraint::Ge(..)),
                matches!(constraint, Constraint::Lt(..)),
                matches!(constraint, Constraint::Gt(..)),
            );
            let bound = |value: BigInt| Bound { value, atom };
            let entry = ends.entry(term).or_default();
            let below = (le && !term_is_lhs) || (ge && term_is_lhs);
            let above = (le && term_is_lhs) || (ge && !term_is_lhs);
            let strictly_below = (lt && !term_is_lhs) || (gt && term_is_lhs);
            let strictly_above = (lt && term_is_lhs) || (gt && !term_is_lhs);
            if below {
                entry.0.push(bound(c));
            } else if strictly_below {
                entry.0.push(bound(c + &one));
            } else if above {
                entry.1.push(bound(c));
            } else if strictly_above {
                entry.1.push(bound(c - &one));
            }
        }
        ends
    }
}

/// The arguments of `args` that both a lower and an upper bound confine
/// (`ends`, from [`Solver::confined_ends`]): each bound the tightest the
/// goal's comparison atoms state on the argument, with the atom that states
/// it.  `None` when fewer than two arguments are confined, no window being
/// overloadable then.
fn confined_intervals(
    args: &[TermId],
    ends: &FxHashMap<TermId, (Vec<Bound>, Vec<Bound>)>,
) -> Option<Vec<Interval>> {
    let mut intervals: Vec<Interval> = Vec::new();
    for &arg in args {
        let Some((los, his)) = ends.get(&arg) else {
            continue;
        };
        let (Some(lo), Some(hi)) = (
            los.iter().max_by_key(|b| b.value.clone()),
            his.iter().min_by_key(|b| b.value.clone()),
        ) else {
            continue;
        };
        // A crossed interval is the arithmetic's to refute.
        if lo.value > hi.value {
            continue;
        }
        intervals.push(Interval {
            lo: Bound {
                value: lo.value.clone(),
                atom: lo.atom,
            },
            hi: Bound {
                value: hi.value.clone(),
                atom: hi.atom,
            },
        });
    }
    (intervals.len() >= 2).then_some(intervals)
}

/// The atom table is walked once per check, for every `distinct` together.
/// The same bounded goal with ten `distinct`s and with two hundred: the
/// walks grow by the atoms the extra `distinct`s add, not by their number.
#[cfg(all(test, feature = "std"))]
mod visit_tests {
    use super::HALL_ATOM_VISITS;

    fn visits_with(distincts: usize) -> (Vec<String>, u64) {
        let mut script = String::from("(set-logic QF_LIA)\n");
        for i in 0..600 {
            script.push_str(&format!("(declare-const x{i} Int)\n"));
        }
        for i in 0..600 {
            script.push_str(&format!("(assert (and (<= 0 x{i}) (<= x{i} 5)))\n"));
        }
        for i in 0..distincts {
            script.push_str(&format!("(assert (distinct x{i} x{}))\n", i + 300));
        }
        script.push_str("(check-sat)\n");
        let mut context = crate::Context::new();
        HALL_ATOM_VISITS.with(|v| v.set(0));
        let out = context
            .execute_script(&script)
            .expect("script executes")
            .into_iter()
            .map(|l| l.split_whitespace().collect::<Vec<_>>().join(" "))
            .collect();
        (out, HALL_ATOM_VISITS.with(|v| v.get()))
    }

    #[test]
    fn the_bounds_are_read_once_for_every_distinct() {
        let (few_out, few) = visits_with(10);
        let (many_out, many) = visits_with(200);
        assert_eq!(few_out, ["sat"], "{few_out:?}");
        assert_eq!(many_out, ["sat"], "{many_out:?}");
        // 1,200 comparison atoms at least: the two bounds of each variable.
        assert!(few >= 1_200, "visits with ten distincts: {few}");
        // Twenty times the `distinct`s: the walks are not.  A walk per
        // `distinct` read 20 times as many atoms here.
        assert!(
            many <= 2 * few,
            "visits with ten distincts {few}, with two hundred {many}"
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn bound(value: i64, tag: u32) -> Bound {
        Bound {
            value: BigInt::from(value),
            atom: TermId(tag),
        }
    }

    fn interval(lo: i64, hi: i64, tag: u32) -> Interval {
        Interval {
            lo: bound(lo, tag),
            hi: bound(hi, tag),
        }
    }

    fn upper_ends(intervals: &[Interval], found: Option<Vec<usize>>) -> Option<Vec<i64>> {
        use num_traits::ToPrimitive;
        found.map(|m| {
            let mut v: Vec<i64> = m
                .iter()
                .map(|&i| intervals[i].hi.value.to_i64().unwrap())
                .collect();
            v.sort_unstable();
            v
        })
    }

    /// The issue's shape: eight arguments in seven values beside two wide
    /// ones, and the control with a window of exactly eight.
    #[test]
    fn eight_in_seven_is_overloaded_and_eight_in_eight_is_not() {
        let mut ivs: Vec<Interval> = (0..8).map(|_| interval(0, 6, 0)).collect();
        ivs.push(interval(0, 60, 1));
        ivs.push(interval(0, 60, 1));
        assert_eq!(upper_ends(&ivs, overloaded_window(&ivs)), Some(vec![6; 8]));
        ivs[7] = interval(0, 7, 1);
        assert_eq!(overloaded_window(&ivs), None);
    }

    /// A window that starts above the lowest lower end: `[3, 4]` holds
    /// three of four intervals though `[0, 9]` would hold all four.
    #[test]
    fn the_window_starts_where_the_intervals_do() {
        let ivs = vec![
            interval(0, 9, 0),
            interval(3, 4, 1),
            interval(3, 4, 1),
            interval(3, 4, 1),
        ];
        assert_eq!(
            upper_ends(&ivs, overloaded_window(&ivs)),
            Some(vec![4, 4, 4])
        );
    }

    /// Negative ends are read as they are: three arguments in `[-3, -2]`
    /// overload it, three in `[-5, -2]` do not.
    #[test]
    fn negative_ends_and_split_groups() {
        let mut ivs = vec![
            interval(-5, -2, 0),
            interval(-5, -2, 0),
            interval(-5, -2, 0),
        ];
        assert_eq!(overloaded_window(&ivs), None);
        ivs[0].lo.value = BigInt::from(-3);
        ivs[1].lo.value = BigInt::from(-3);
        ivs[2].lo.value = BigInt::from(-3);
        assert_eq!(
            upper_ends(&ivs, overloaded_window(&ivs)),
            Some(vec![-2, -2, -2])
        );
        ivs = vec![
            interval(0, 1, 0),
            interval(0, 1, 0),
            interval(10, 11, 1),
            interval(10, 11, 1),
        ];
        assert_eq!(overloaded_window(&ivs), None);
        ivs.push(interval(10, 11, 1));
        assert_eq!(
            upper_ends(&ivs, overloaded_window(&ivs)),
            Some(vec![11, 11, 11])
        );
    }

    /// One wide argument is never a member of a tight group's window.
    #[test]
    fn one_wide_argument_among_a_tight_group() {
        let ivs = vec![
            interval(0, 1, 0),
            interval(0, 1, 0),
            interval(0, 1, 0),
            interval(0, 100, 1),
        ];
        assert_eq!(
            upper_ends(&ivs, overloaded_window(&ivs)),
            Some(vec![1, 1, 1])
        );
    }

    /// Ends past `i64` are compared exactly.
    #[test]
    fn ends_past_i64_are_exact() {
        let big: BigInt = BigInt::from(1) << 100;
        let wide = |lo: i64, hi: BigInt, tag| Interval {
            lo: bound(lo, tag),
            hi: Bound {
                value: hi,
                atom: TermId(tag),
            },
        };
        let mut ivs = vec![
            wide(0, big.clone(), 1),
            wide(0, &big + BigInt::from(1), 2),
            wide(0, &big + BigInt::from(2), 3),
        ];
        assert_eq!(overloaded_window(&ivs), None);
        // The window `[0, 2^100 + 2]` holds all three and is vast: still nothing.
        ivs[0].hi.value = &big + BigInt::from(2);
        assert_eq!(overloaded_window(&ivs), None);
        // Two values just above `2^100`, three arguments.
        ivs[0].lo.value = &big + BigInt::from(1);
        ivs[1].lo.value = &big + BigInt::from(1);
        ivs[2].lo.value = &big + BigInt::from(1);
        ivs[1].hi.value = &big + BigInt::from(2);
        ivs[2].hi.value = &big + BigInt::from(2);
        assert_eq!(overloaded_window(&ivs), Some(vec![0, 1, 2]));
    }
}
