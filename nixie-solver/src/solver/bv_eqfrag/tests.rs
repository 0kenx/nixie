//! `tests`: tests for `bv_eqfrag`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::{Piece, Reader, relative_cuts, split_at};
use crate::solver::Solver;
use nixie_core::ast::{TermId, TermKind, TermManager};
use num_bigint::BigInt;
use num_traits::ToPrimitive as _;

fn fnv(bytes: &[u8]) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325_u64;
    for byte in bytes {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x100_0000_01b3);
    }
    hash
}

/// How a goal is cut.  With `a` eight bits wide, `b` six, `c` two and `d`
/// two: `a[7:2] = b[3:0] ++ c`, `a[3:0] = 6`, and `a[6:5] = d`.  The
/// extracts cut `a` at 0, 2, 4, 5, 7 and 8 and `b` at 0, 4 and 6; the first
/// equality then cuts `b` at 1 and 3, its left side being cut where its
/// right side is not.  Every equality reads as piece against piece of the same
/// width, and the numeral splits where `a` is cut.
#[test]
fn pieces_are_cut_alike_once_the_cuts_settle() {
    let mut m = TermManager::new();
    let (w8, w6, w2) = (m.sorts.bitvec(8), m.sorts.bitvec(6), m.sorts.bitvec(2));
    let (a, b, c, d) = (
        m.mk_var("a", w8),
        m.mk_var("b", w6),
        m.mk_var("c", w2),
        m.mk_var("d", w2),
    );
    let t1 = m.mk_bv_extract(7, 2, a);
    let b_low = m.mk_bv_extract(3, 0, b);
    let t2 = m.mk_bv_concat(b_low, c);
    let e1 = m.mk_eq(t1, t2);
    let t3 = m.mk_bv_extract(3, 0, a);
    let six = m.mk_bitvec(0b0110, 4);
    let e2 = m.mk_eq(t3, six);
    let a_mid = m.mk_bv_extract(6, 5, a);
    let e3 = m.mk_eq(a_mid, d);

    let mut reader = Reader::new(&m);
    for e in [e1, e2, e3] {
        reader.collect_cuts(e);
    }
    reader.finish_cuts();
    assert_eq!(
        reader.cuts[&a],
        [0, 2, 4, 5, 7, 8],
        "what the extracts name"
    );
    assert_eq!(reader.cuts[&b], [0, 4, 6], "what the extracts name");
    assert!(reader.refine_cuts(), "the cuts settle");
    assert_eq!(reader.cuts[&a], [0, 2, 4, 5, 7, 8]);
    assert_eq!(
        reader.cuts[&b],
        [0, 1, 3, 4, 6],
        "cut where the other side is"
    );

    let show = |t: TermId| {
        reader
            .pieces_of(&t)
            .expect("in the fragment")
            .into_iter()
            .map(|p| match p {
                Piece::Slice(v, hi, lo) => {
                    let name = if v == a {
                        "a"
                    } else if v == b {
                        "b"
                    } else if v == c {
                        "c"
                    } else {
                        "d"
                    };
                    format!("{name}[{hi}:{lo}]")
                }
                Piece::Num(v, w) => format!("#{v:b}/{w}"),
            })
            .collect::<Vec<_>>()
    };
    assert_eq!(show(t1), ["a[7:7]", "a[6:5]", "a[4:4]", "a[3:2]"]);
    assert_eq!(show(t2), ["b[3:3]", "b[2:1]", "b[0:0]", "c[1:0]"]);
    assert_eq!(show(t3), ["a[3:2]", "a[1:0]"]);

    // The numeral, where the other side is cut: its high half first.
    let both = relative_cuts(&reader.pieces_of(&t3).expect("pieces"));
    let split = split_at(vec![Piece::Num(BigInt::from(0b0110), 4)], &both);
    assert_eq!(
        split,
        vec![
            Piece::Num(BigInt::from(0b01), 2),
            Piece::Num(BigInt::from(0b10), 2)
        ]
    );
}

/// The value of a bit-vector term, and the truth of a Boolean one, under an
/// assignment of `a`, `b`, `c`.
fn value(term: TermId, env: &[u32; 3], vars: &[TermId; 3], m: &TermManager) -> Option<(u32, u32)> {
    let node = m.get(term)?;
    match &node.kind {
        TermKind::BitVecConst { value, width } => Some((value.to_u32()?, *width)),
        TermKind::Var(_) => {
            let i = vars.iter().position(|v| *v == term)?;
            Some((env[i], m.sorts.get(node.sort)?.bitvec_width()?))
        }
        TermKind::BvExtract { high, low, arg } => {
            let (v, _) = value(*arg, env, vars, m)?;
            Some(((v >> low) & ((1 << (high - low + 1)) - 1), high - low + 1))
        }
        TermKind::BvConcat(a, b) => {
            let ((x, wx), (y, wy)) = (value(*a, env, vars, m)?, value(*b, env, vars, m)?);
            Some(((x << wy) | y, wx + wy))
        }
        _ => None,
    }
}

fn truth(term: TermId, env: &[u32; 3], vars: &[TermId; 3], m: &TermManager) -> Option<bool> {
    let node = m.get(term)?;
    match &node.kind {
        TermKind::Not(a) => Some(!truth(*a, env, vars, m)?),
        TermKind::And(args) => args
            .iter()
            .try_fold(true, |acc, a| Some(acc & truth(*a, env, vars, m)?)),
        TermKind::Or(args) => args
            .iter()
            .try_fold(false, |acc, a| Some(acc | truth(*a, env, vars, m)?)),
        TermKind::Eq(a, b) => Some(value(*a, env, vars, m)? == value(*b, env, vars, m)?),
        TermKind::True => Some(true),
        TermKind::False => Some(false),
        _ => None,
    }
}

/// A random term of the fragment with the given width, over three 4-bit
/// variables: an extract, a concatenation, or a numeral.
fn term_of_width(
    m: &mut TermManager,
    vars: &[TermId; 3],
    width: u32,
    next: &mut impl FnMut() -> u64,
) -> TermId {
    match next() % 3 {
        0 if width <= 4 => {
            let v = vars[(next() % 3) as usize];
            let lo = (next() % (5 - width as u64)) as u32;
            m.mk_bv_extract(lo + width - 1, lo, v)
        }
        1 if width >= 2 => {
            let left = (next() % (width as u64 - 1)) as u32 + 1;
            let x = term_of_width(m, vars, left, next);
            let y = term_of_width(m, vars, width - left, next);
            m.mk_bv_concat(x, y)
        }
        _ => m.mk_bitvec(next() % (1 << width), width),
    }
}

/// Property: a goal the route refutes has no model, on random goals of the
/// fragment over three 4-bit variables, checked on all 4,096 assignments –
/// eight seeds of 400 goals.  Where the route refrains, the general path's
/// verdict is the brute force's.  (Two order defects in the reading – a
/// variable's pieces listed from its low end, a split numeral's from its
/// – were caught here, on the family's own files not at all: all 672 are
/// `unsat`, so a wrong reading still "agreed".)
#[test]
fn a_refuted_goal_has_no_model() {
    let (mut refuted, mut unsat_goals, mut goals) = (0, 0, 0);
    for seed in 1..=8u64 {
        let mut state = 0x9e37_79b9_7f4a_7c15 ^ seed.wrapping_mul(0x1234_5678_9abc_def1);
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for _ in 0..400 {
            let mut m = TermManager::new();
            let w4 = m.sorts.bitvec(4);
            let vars = [m.mk_var("a", w4), m.mk_var("b", w4), m.mk_var("c", w4)];
            let clauses: Vec<TermId> = (0..next() % 4 + 1)
                .map(|_| {
                    let literals: Vec<TermId> = (0..next() % 3 + 1)
                        .map(|_| {
                            let width = (next() % 6) as u32 + 1;
                            let (x, y) = (
                                term_of_width(&mut m, &vars, width, &mut next),
                                term_of_width(&mut m, &vars, width, &mut next),
                            );
                            let eq = m.mk_eq(x, y);
                            if next() % 2 == 0 { m.mk_not(eq) } else { eq }
                        })
                        .collect();
                    m.mk_or(literals)
                })
                .collect();
            let goal = m.mk_and(clauses);
            goals += 1;
            let model_exists = (0..16u32).rev().any(|a| {
                (0..16u32).rev().any(|b| {
                    (0..16u32)
                        .rev()
                        .any(|c| truth(goal, &[a, b, c], &vars, &m) == Some(true))
                })
            });

            let mut solver = Solver::new();
            solver.assert(goal, &mut m);
            let route = solver.bv_eqfrag_solve(&m);
            if route.is_some() {
                assert!(
                    !model_exists,
                    "refuted a goal with a model: {}",
                    nixie_core::smtlib::Printer::new(&m).print_term(goal)
                );
                refuted += 1;
            }
            let verdict = solver.check(&mut m);
            if model_exists {
                assert_eq!(verdict, crate::SolverResult::Sat, "a model exists");
            } else {
                assert_eq!(
                    verdict,
                    crate::SolverResult::Unsat,
                    "no model: goal={:?} route={:?}",
                    m.get(goal).map(|d| &d.kind),
                    route
                );
                unsat_goals += 1;
            }
        }
    }
    assert_eq!(goals, 3_200);
    assert!(
        refuted > 200,
        "the route refuted {refuted} of {unsat_goals} unsatisfiable goals"
    );
}

/// A satisfiable goal of the fragment is left to the general path, and a
/// goal outside it is left alone.
#[test]
fn what_the_route_does_not_refute_is_left_alone() {
    let mut m = TermManager::new();
    let w4 = m.sorts.bitvec(4);
    let (a, b) = (m.mk_var("a", w4), m.mk_var("b", w4));
    let lo = m.mk_bv_extract(3, 0, a);
    let _ = &w4;
    let five = m.mk_bitvec(5, 4);
    // `a[3:0] = b` and `b ≠ 5`.
    let is_b = m.mk_eq(lo, b);
    let is_five = m.mk_eq(b, five);
    let not_five = m.mk_not(is_five);
    let goal = m.mk_and([is_b, not_five]);
    let mut solver = Solver::new();
    solver.assert(goal, &mut m);
    assert!(
        solver.bv_eqfrag_solve(&m).is_none(),
        "satisfiable: nothing to report"
    );
    assert_eq!(solver.check(&mut m), crate::SolverResult::Sat);

    // An addition: outside the fragment.
    let mut m = TermManager::new();
    let (a, b) = (m.mk_var("a", w4), m.mk_var("b", w4));
    let sum = m.mk_bv_add(a, b);
    let zero = m.mk_bitvec(0, 4);
    let sum_zero = m.mk_eq(sum, zero);
    let a_zero = m.mk_eq(a, zero);
    let b_zero = m.mk_eq(b, zero);
    let a_nonzero = m.mk_not(a_zero);
    let b_nonzero = m.mk_not(b_zero);
    let goal = m.mk_and([sum_zero, a_nonzero, b_nonzero]);
    let mut solver = Solver::new();
    solver.assert(goal, &mut m);
    assert!(solver.bv_eqfrag_solve(&m).is_none(), "outside the fragment");
    assert_eq!(solver.check(&mut m), crate::SolverResult::Sat);
}

/// The family, pinned by content: `ext_con_064_002_0128` was 188,913
/// conflicts through the blaster; as equality logic it is a few hundred.
#[test]
fn the_family_cell_is_refuted_as_equality_logic() {
    use crate::Context;
    use nixie_testcorpus::{read_bytes, require_path};

    let rel = "smt-lib/non-incremental/QF_BV/bruttomesso/core/ext_con_064_002_0128.smt2";
    let path = require_path(rel);
    assert_eq!(
        fnv(&read_bytes(rel)),
        0x80ac_bfd4_a9f7_c324,
        "{rel}: the cell changed"
    );
    let script = std::fs::read_to_string(&path).expect("reads the cell");

    let mut ctx = Context::new();
    assert_eq!(ctx.execute_script(&script).expect("executes"), ["unsat"]);
    assert!(
        ctx.stats().conflicts < 2_000,
        "{} conflicts",
        ctx.stats().conflicts
    );

    // The matched null: with the route off, the blaster decides it.
    let mut ctx = crate::Context::with_config(crate::SolverConfig {
        knobs: crate::knobs::SolverKnobs {
            bv_eqfrag: false,
            ..Default::default()
        },
        ..Default::default()
    });
    assert_eq!(ctx.execute_script(&script).expect("executes"), ["unsat"]);
}
