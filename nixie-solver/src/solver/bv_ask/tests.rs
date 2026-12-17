//! `tests`: tests for `bv_ask`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::{BvVal, Mono, Value, evaluate};
use crate::Context;
use nixie_core::{SortId, TermId, TermKind, TermManager};
use num_traits::ToPrimitive;
use rustc_hash::FxHashMap;

/// A node as the parser hands it to the ask: no builder rule applied.
fn raw(kind: TermKind, sort: SortId, m: &mut TermManager) -> TermId {
    m.intern_term(kind, sort)
}

/// What `term` comes to, in a fresh ask.
fn comes_to(term: TermId, m: &TermManager) -> Value {
    evaluate(term, m, &mut super::Memo::default())
}

fn constant(term: TermId, m: &TermManager) -> Option<u64> {
    match comes_to(term, m) {
        Value::Bv(BvVal::Const(c)) => c.to_u64(),
        other => panic!("not a constant: {other:?}"),
    }
}

/// `Some` for a Boolean the ask settles, `None` for one it does not.
fn boolean(term: TermId, m: &TermManager) -> Option<bool> {
    match comes_to(term, m) {
        Value::Bool(b) => Some(b),
        Value::Opaque => None,
        other => panic!("not a Boolean: {other:?}"),
    }
}

fn unit(t: TermId) -> Mono {
    mono(1, vec![t])
}

fn mono(c: u64, factors: Vec<TermId>) -> Mono {
    Mono {
        coeff: c.into(),
        factors,
    }
}

/// The issue's shape and its neighbours: a sum comes to the constant its
/// polynomial says, though its atom is unknown.
#[test]
fn a_sum_comes_to_the_constant_its_polynomial_says() {
    let mut m = TermManager::new();
    let w8 = m.sorts.bitvec(8);
    let (x, y) = (m.mk_var("x", w8), m.mk_var("y", w8));
    let c = m.mk_bitvec(0x2a, 8);
    let c_plus_x = raw(TermKind::BvAdd(c, x), w8, &mut m);
    let c_minus_x = raw(TermKind::BvSub(c, x), w8, &mut m);
    let not_x = raw(TermKind::BvNot(x), w8, &mut m);
    let cases = [
        raw(TermKind::BvSub(c_plus_x, x), w8, &mut m),
        raw(TermKind::BvAdd(x, c_minus_x), w8, &mut m),
        raw(TermKind::BvSub(x, x), w8, &mut m),
        // ¬x + x = 2ʷ − 1.
        raw(TermKind::BvAdd(not_x, x), w8, &mut m),
    ];
    for (i, t) in cases.iter().enumerate() {
        assert_eq!(
            constant(*t, &m),
            Some([0x2a, 0x2a, 0x00, 0xff][i]),
            "case {i}"
        );
    }

    // A cancellation through a child that is itself two monomials: `y − x`
    // is a polynomial, `(y − x) + x` is `y` alone.
    let y_minus_x = raw(TermKind::BvSub(y, x), w8, &mut m);
    assert_eq!(
        comes_to(y_minus_x, &m),
        Value::Bv(BvVal::Poly(vec![mono(0xff, vec![x]), unit(y)])),
        "y − x is two monomials"
    );
    let through = raw(TermKind::BvAdd(y_minus_x, x), w8, &mut m);
    assert_eq!(comes_to(through, &m), Value::Bv(BvVal::Poly(vec![unit(y)])));

    // Two monomials stay two: the value of `x + 5` is the polynomial.
    let five = m.mk_bitvec(0x05, 8);
    let x_plus_five = raw(TermKind::BvAdd(x, five), w8, &mut m);
    assert_eq!(
        comes_to(x_plus_five, &m),
        Value::Bv(BvVal::Poly(vec![mono(5, Vec::new()), unit(x)]))
    );
}

/// A shared atom cancels on the nodes as they stand: `(c + s) − s` is `c`
/// whatever `s` is, with no respelling of `s` involved.
#[test]
fn a_shared_atom_cancels_on_the_nodes_as_they_stand() {
    let mut m = TermManager::new();
    let w8 = m.sorts.bitvec(8);
    let (x, y) = (m.mk_var("x", w8), m.mk_var("y", w8));
    // Raw, in non-canonical order: the builder would reorder the operands.
    let shared = raw(TermKind::BvOr(y, x), w8, &mut m);
    let c = m.mk_bitvec(0xc3, 8);
    let c_plus_shared = raw(TermKind::BvAdd(c, shared), w8, &mut m);
    let sum = raw(TermKind::BvSub(c_plus_shared, shared), w8, &mut m);
    assert_eq!(constant(sum, &m), Some(0xc3));
}

/// Two small polynomials compare by value: equal ones are equal, ones that
/// differ only in their constant are not, and `t = t` holds.
#[test]
fn equalities_of_small_polynomials_are_decided() {
    let mut m = TermManager::new();
    let w8 = m.sorts.bitvec(8);
    let bool_sort = m.sorts.bool_sort;
    let (x, y) = (m.mk_var("x", w8), m.mk_var("y", w8));
    let five = m.mk_bitvec(0x05, 8);
    let x_plus_five = raw(TermKind::BvAdd(x, five), w8, &mut m);
    assert_eq!(
        boolean(raw(TermKind::Eq(x_plus_five, x), bool_sort, &mut m), &m),
        Some(false)
    );

    let one = m.mk_bitvec(0x01, 8);
    let y_plus_one = raw(TermKind::BvAdd(y, one), w8, &mut m);
    let x_plus_one = raw(TermKind::BvAdd(x, one), w8, &mut m);
    let left = raw(TermKind::BvAdd(x, y_plus_one), w8, &mut m);
    let right = raw(TermKind::BvAdd(y, x_plus_one), w8, &mut m);
    assert_eq!(
        boolean(raw(TermKind::Eq(left, right), bool_sort, &mut m), &m),
        Some(true)
    );

    assert_eq!(
        boolean(raw(TermKind::Eq(x, x), bool_sort, &mut m), &m),
        Some(true)
    );
    // Two atoms that may differ: nothing follows.
    assert_eq!(
        boolean(raw(TermKind::Eq(x_plus_five, y), bool_sort, &mut m), &m),
        None
    );
    // `x < x` is false and `x ≤ x` true, whatever `x` is.
    assert_eq!(
        boolean(raw(TermKind::BvUlt(x, x), bool_sort, &mut m), &m),
        Some(false)
    );
    assert_eq!(
        boolean(raw(TermKind::BvUle(x, x), bool_sort, &mut m), &m),
        Some(true)
    );
}

/// `a` as a 4-bit signed value.
fn signed(a: u64) -> i32 {
    if a >= 8 { a as i32 - 16 } else { a as i32 }
}

/// `raw(kind)`'s value is the constant `want`.
fn is_constant(m: &mut TermManager, sort: SortId, kind: TermKind, want: u64) {
    let shown = format!("{kind:?}");
    let got = constant(raw(kind, sort, m), m);
    assert_eq!(got, Some(want), "{shown}: got {got:?}, want {want}");
}

/// `raw(kind)`'s value is the Boolean `want`.
fn is_boolean(m: &mut TermManager, kind: TermKind, want: bool) {
    let shown = format!("{kind:?}");
    let bool_sort = m.sorts.bool_sort;
    let got = boolean(raw(kind, bool_sort, m), m);
    assert_eq!(got, Some(want), "{shown}: got {got:?}, want {want}");
}

/// Every constant folder the ask uses, on every pair of 4-bit constants:
/// the divisions and remainders (by zero included), the shifts (past the
/// width included), concatenation, extraction, and the orders.
#[test]
fn the_constant_folders_agree_with_the_arithmetic_on_every_pair() {
    let mut m = TermManager::new();
    let w4 = m.sorts.bitvec(4);
    let w8 = m.sorts.bitvec(8);
    for a in 0u64..16 {
        for b in 0u64..16 {
            let (ca, cb) = (m.mk_bitvec(a, 4), m.mk_bitvec(b, 4));
            let (sa, sb) = (signed(a), signed(b));
            // SMT-LIB: unsigned division by zero is all ones, the unsigned
            // remainder by zero the dividend; the signed quotient by zero
            // is `-1` (15) for a non-negative dividend and `1` otherwise,
            // and the signed remainder the dividend.
            is_constant(
                &mut m,
                w4,
                TermKind::BvUdiv(ca, cb),
                a.checked_div(b).unwrap_or(15),
            );
            is_constant(
                &mut m,
                w4,
                TermKind::BvUrem(ca, cb),
                if b == 0 { a } else { a % b },
            );
            is_constant(
                &mut m,
                w4,
                TermKind::BvSdiv(ca, cb),
                if b == 0 {
                    u64::from(sa >= 0) * 14 + 1
                } else {
                    (sa / sb) as u64 & 15
                },
            );
            is_constant(
                &mut m,
                w4,
                TermKind::BvSrem(ca, cb),
                if b == 0 { a } else { (sa % sb) as u64 & 15 },
            );
            is_constant(
                &mut m,
                w4,
                TermKind::BvShl(ca, cb),
                if b >= 4 { 0 } else { (a << b) & 15 },
            );
            is_constant(
                &mut m,
                w4,
                TermKind::BvLshr(ca, cb),
                if b >= 4 { 0 } else { a >> b },
            );
            // A distance of the width or more leaves copies of the sign bit.
            let ashr = if b >= 4 {
                u64::from(sa < 0) * 15
            } else {
                ((sa >> b) & 15) as u64
            };
            is_constant(&mut m, w4, TermKind::BvAshr(ca, cb), ashr);
            is_constant(&mut m, w8, TermKind::BvConcat(ca, cb), a << 4 | b);
            for (high, low) in [(3, 0), (2, 1), (1, 1), (3, 3)] {
                let w = m.sorts.bitvec(high - low + 1);
                is_constant(
                    &mut m,
                    w,
                    TermKind::BvExtract { high, low, arg: ca },
                    (a >> low) & ((1 << (high - low + 1)) - 1),
                );
            }
            is_boolean(&mut m, TermKind::BvSlt(ca, cb), sa < sb);
            is_boolean(&mut m, TermKind::BvSle(ca, cb), sa <= sb);
            is_boolean(&mut m, TermKind::BvUlt(ca, cb), a < b);
            is_boolean(&mut m, TermKind::BvUle(ca, cb), a <= b);
            is_boolean(&mut m, TermKind::Eq(ca, cb), a == b);
        }
    }
}

/// An independent evaluator for the property test: 4-bit arithmetic on
/// `u32`, each result masked to its node's width.  `xv`/`yv` are the values
/// of the variables `xt`/`yt`.
fn eval(term: TermId, (xt, yt): (TermId, TermId), (xv, yv): (u32, u32), m: &TermManager) -> u32 {
    let data = m.get(term).expect("interned");
    let w = width(term, m).expect("a bit-vector");
    let mask = (1u32 << w) - 1;
    let vars = (xt, yt);
    let vals = (xv, yv);
    let e = |t: &TermId| eval(*t, vars, vals, m);
    let v = match &data.kind {
        TermKind::BitVecConst { value, .. } => value.to_u32().expect("small"),
        TermKind::Var(_) if term == xt => xv,
        TermKind::Var(_) if term == yt => yv,
        TermKind::BvAdd(a, b) => e(a).wrapping_add(e(b)),
        TermKind::BvSub(a, b) => e(a).wrapping_sub(e(b)),
        TermKind::BvNot(a) => !e(a),
        TermKind::BvMul(a, b) => e(a).wrapping_mul(e(b)),
        TermKind::BvAnd(a, b) => e(a) & e(b),
        TermKind::BvOr(a, b) => e(a) | e(b),
        TermKind::BvXor(a, b) => e(a) ^ e(b),
        TermKind::BvShl(a, s) => {
            if e(s) >= w {
                0
            } else {
                e(a) << e(s)
            }
        }
        TermKind::BvLshr(a, s) => {
            if e(s) >= w {
                0
            } else {
                e(a) >> e(s)
            }
        }
        TermKind::BvConcat(a, b) => (e(a) << width(*b, m).expect("a bit-vector")) | e(b),
        TermKind::BvExtract { low, arg, .. } => e(arg) >> low,
        TermKind::Ite(c, a, b) => {
            if eval_bool(*c, vars, vals, m) {
                e(a)
            } else {
                e(b)
            }
        }
        other => panic!("a shape the test does not evaluate: {other:?}"),
    };
    v & mask
}

fn eval_bool(term: TermId, vars: (TermId, TermId), vals: (u32, u32), m: &TermManager) -> bool {
    let kind = &m.get(term).expect("interned").kind;
    let e = |t: &TermId| eval(*t, vars, vals, m);
    let b = |t: &TermId| eval_bool(*t, vars, vals, m);
    match kind {
        TermKind::Var(_) if term == vars.1 => vals.1 == 1,
        TermKind::Not(a) => !b(a),
        TermKind::Ite(c, a, d) => {
            if eval_bool(*c, vars, vals, m) {
                b(a)
            } else {
                b(d)
            }
        }
        TermKind::And(args) => args.iter().all(b),
        TermKind::Or(args) => args.iter().any(b),
        TermKind::Xor(a, c) => b(a) ^ b(c),
        TermKind::Implies(a, c) => !b(a) || b(c),
        TermKind::Eq(a, c) => match (width(*a, m), width(*c, m)) {
            (None, None) => b(a) == b(c),
            _ => e(a) == e(c),
        },
        TermKind::BvUlt(a, c) => e(a) < e(c),
        TermKind::BvUle(a, c) => e(a) <= e(c),
        TermKind::BvSlt(a, c) => signed(u64::from(e(a))) < signed(u64::from(e(c))),
        TermKind::BvSle(a, c) => signed(u64::from(e(a))) <= signed(u64::from(e(c))),
        other => panic!("a shape the test does not evaluate: {other:?}"),
    }
}

fn width(term: TermId, m: &TermManager) -> Option<u32> {
    m.get(term)
        .and_then(|d| m.sorts.get(d.sort))
        .and_then(|s| s.bitvec_width())
}

/// Property: whatever the ask says a term comes to, it does, on every
/// value.  Six hundred random bit-vector and Boolean terms over `x` and
/// `y` at width 4, built raw.
#[test]
fn what_the_ask_says_a_term_comes_to_it_comes_to() {
    let mut m = TermManager::new();
    let w4 = m.sorts.bitvec(4);
    let (x, y) = (m.mk_var("x", w4), m.mk_var("y", w4));
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    #[derive(Clone, Copy)]
    enum T {
        Bv,
        Bool,
    }
    fn build(
        next: &mut impl FnMut() -> u64,
        m: &mut TermManager,
        x: TermId,
        y: TermId,
        t: T,
        depth: u32,
    ) -> TermId {
        let w4 = m.sorts.bitvec(4);
        let bool_sort = m.sorts.bool_sort;
        match t {
            T::Bv => {
                if depth == 0 || next().is_multiple_of(5) {
                    return match next() % 4 {
                        0 => m.mk_bitvec(next() % 16, 4),
                        1 | 2 => x,
                        _ => y,
                    };
                }
                let a = build(next, m, x, y, T::Bv, depth - 1);
                let b = build(next, m, x, y, T::Bv, depth - 1);
                match next() % 11 {
                    0 => raw(TermKind::BvAdd(a, b), w4, m),
                    1 => raw(TermKind::BvSub(a, b), w4, m),
                    2 => raw(TermKind::BvMul(a, b), w4, m),
                    3 => raw(TermKind::BvAnd(a, b), w4, m),
                    4 => raw(TermKind::BvOr(a, b), w4, m),
                    5 => raw(TermKind::BvXor(a, b), w4, m),
                    6 => raw(TermKind::BvShl(a, b), w4, m),
                    7 => raw(TermKind::BvLshr(a, b), w4, m),
                    8 => raw(TermKind::BvNot(a), w4, m),
                    // A concatenation, then an extraction back to four bits.
                    9 => {
                        let w8 = m.sorts.bitvec(8);
                        let c = raw(TermKind::BvConcat(a, b), w8, m);
                        let hi = next() % 5;
                        raw(
                            TermKind::BvExtract {
                                high: hi as u32 + 3,
                                low: hi as u32,
                                arg: c,
                            },
                            w4,
                            m,
                        )
                    }
                    // A Boolean condition between the two, read as a bit
                    // through an `ite`.
                    _ => {
                        let c = raw(TermKind::BvUlt(a, b), bool_sort, m);
                        raw(TermKind::Ite(c, a, b), w4, m)
                    }
                }
            }
            T::Bool => {
                if depth == 0 || next().is_multiple_of(4) {
                    let a = build(next, m, x, y, T::Bv, 1);
                    let b = build(next, m, x, y, T::Bv, 1);
                    return raw(
                        match next() % 6 {
                            0 => TermKind::Eq(a, b),
                            1 => TermKind::BvUlt(a, b),
                            2 => TermKind::BvUle(a, b),
                            3 => TermKind::BvSlt(a, b),
                            4 => TermKind::BvSle(a, b),
                            _ => TermKind::Eq(a, a),
                        },
                        bool_sort,
                        m,
                    );
                }
                let a = build(next, m, x, y, T::Bool, depth - 1);
                let b = build(next, m, x, y, T::Bool, depth - 1);
                raw(
                    match next() % 5 {
                        0 => TermKind::Not(a),
                        1 => TermKind::And([a, b].into_iter().collect()),
                        2 => TermKind::Or([a, b].into_iter().collect()),
                        3 => TermKind::Xor(a, b),
                        _ => TermKind::Implies(a, b),
                    },
                    bool_sort,
                    m,
                )
            }
        }
    }

    let mut decided = 0;
    for i in 0..600 {
        let term = build(
            &mut next,
            &mut m,
            x,
            y,
            if i % 2 == 0 { T::Bv } else { T::Bool },
            3,
        );
        let says = comes_to(term, &m);
        let is_bool = width(term, &m).is_none();
        if says != Value::Opaque {
            decided += 1;
        }
        for xv in 0u32..16 {
            for yv in 0u32..16 {
                match (&says, is_bool) {
                    (Value::Bv(BvVal::Const(c)), false) => assert_eq!(
                        c.to_u32().expect("small"),
                        eval(term, (x, y), (xv, yv), &m),
                        "{:?} at x={xv} y={yv}",
                        m.get(term).map(|d| &d.kind)
                    ),
                    (Value::Bool(want), true) => assert_eq!(
                        *want,
                        eval_bool(term, (x, y), (xv, yv), &m),
                        "{:?} at x={xv} y={yv}",
                        m.get(term).map(|d| &d.kind)
                    ),
                    _ => {}
                }
            }
        }
    }
    assert!(
        decided > 100,
        "the property exercised the folders: {decided}"
    );
}

/// The ask builds nothing and keeps one entry per node: a long add chain
/// costs its length.
#[test]
fn the_ask_builds_nothing_and_keeps_one_entry_per_node() {
    let mut m = TermManager::new();
    let w16 = m.sorts.bitvec(16);
    let mut chain = m.mk_var("v0", w16);
    for k in 1..2_000u32 {
        let v = m.mk_var(&format!("v{k}"), w16);
        chain = raw(TermKind::BvAdd(chain, v), w16, &mut m);
    }
    let before = m.term_count();
    let mut memo = super::Memo::default();
    // Two thousand monomials are past the cap: opaque, and cheaply so.
    assert_eq!(evaluate(chain, &m, &mut memo), Value::Bv(BvVal::Opaque));
    assert_eq!(m.term_count(), before, "a term was built");
    assert_eq!(memo.values.len(), 3_999, "one entry per node of the chain");
}

fn solve_str(ctx: &mut Context, script: &str) -> String {
    let responses = ctx.execute_script(script).expect("script executes");
    for r in responses.iter().rev() {
        if r.contains("unsat") {
            return "unsat".into();
        }
        if r.contains("sat") && !r.contains("unsat") {
            return if r.contains("unknown") {
                "unknown".into()
            } else {
                "sat".into()
            };
        }
    }
    "no-check-sat".into()
}

/// The issue's goal shape: an assertion the ask refutes on its own is
/// `false` before the unified link installs anything, so the goal costs no
/// bit-blast.  With the ask off it is refuted the old way, after the blast.
#[test]
fn a_refuted_assertion_costs_no_circuit() {
    use crate::SolverConfig;
    use crate::knobs::SolverKnobs;

    // `(0xffffffff + y²) − y²` is `0xffffffff`, which is not `<u 7`.
    let script = "(set-logic QF_BV)
        (declare-fun x () (_ BitVec 32))
        (declare-fun y () (_ BitVec 32))
        (assert (bvult (bvsub (bvadd #xffffffff (bvmul y y)) (bvmul y y)) #x00000007))
        (check-sat)";

    let mut ctx = Context::new();
    assert_eq!(solve_str(&mut ctx, script), "unsat");
    assert!(!ctx.solver().bv.has_circuits(), "nothing was blasted");

    // The matched null.
    let mut ctx = crate::Context::with_config(SolverConfig {
        knobs: SolverKnobs {
            bv_assert_ask: false,
            ..Default::default()
        },
        ..Default::default()
    });
    assert_eq!(solve_str(&mut ctx, script), "unsat");
    assert!(ctx.solver().bv.has_circuits(), "the multiplier was blasted");

    // The same shape with the comparison the other way is kept and solved.
    assert_eq!(
        solve_str(
            &mut Context::new(),
            "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 32))
            (declare-fun y () (_ BitVec 32))
            (assert (bvule (bvsub (bvadd #xffffffff (bvmul y y)) (bvmul y y)) #xffffffff))
            (check-sat)"
        ),
        "sat"
    );

    // An equality that differs by a constant: refuted the same way.
    let mut ctx = Context::new();
    assert_eq!(
        solve_str(
            &mut ctx,
            "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 16))
            (declare-fun y () (_ BitVec 16))
            (assert (= (bvadd x #x0005) x))
            (check-sat)"
        ),
        "unsat"
    );
    assert!(!ctx.solver().bv.has_circuits(), "nothing was blasted");
}

/// The refuted assertion is a false one in every bookkeeping: a named core
/// names it alone, and the `pop` that retracts it retracts the refutation.
#[test]
fn a_refuted_assertion_is_a_false_one_under_push_and_pop() {
    let mut ctx = Context::new();
    let responses = ctx
        .execute_script(
            "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 32))
            (declare-fun y () (_ BitVec 32))
            (set-option :produce-unsat-cores true)
            (push 1)
            (assert (! (bvult (bvsub (bvadd #xffffffff (bvmul y y)) (bvmul y y)) #x00000007) :named n1))
            (assert (! (= x (bvmul y y)) :named n2))
            (check-sat)
            (get-unsat-core)
            (pop 1)
            (assert (bvule #x00000000 y))
            (check-sat)",
        )
        .expect("script executes");
    let joined: Vec<String> = responses.iter().map(|r| r.trim().to_string()).collect();
    assert_eq!(joined, ["unsat", "(n1)", "sat"]);
}

/// The issue's two cells, pinned by content: each is refuted before any
/// circuit is built.
#[test]
fn the_sage_app8_cells_are_refuted_before_the_blast() {
    use nixie_testcorpus::{read_bytes, require_path};

    let cells = [
        (
            "smt-lib/non-incremental/QF_BV/sage/app8/bench_3220.smt2",
            0xc0c9_4e29_19e4_89de_u64,
        ),
        (
            "smt-lib/non-incremental/QF_BV/sage/app8/bench_3608.smt2",
            0x233c_8188_6258_f1ad_u64,
        ),
    ];
    for (rel, want) in cells {
        let path = require_path(rel);
        let bytes = read_bytes(rel);
        let mut hash = 0xcbf2_9ce4_8422_2325_u64;
        for byte in bytes {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x100_0000_01b3);
        }
        assert_eq!(hash, want, "{rel}: the pinned cell's content changed");
        let script = std::fs::read_to_string(&path).expect("reads the cell");
        let mut ctx = Context::new();
        let out = ctx.execute_script(&script).expect("executes");
        assert_eq!(
            out.iter().map(String::as_str).collect::<Vec<_>>(),
            ["unsat"],
            "{rel}"
        );
        assert!(
            !ctx.solver().bv.has_circuits(),
            "{rel}: nothing was blasted"
        );
    }
}

// ======== the contextual pass (issue #178) ========

/// The set an interval stands for, as plain integers.
fn set_of(iv: Option<&super::Interval>) -> Vec<u64> {
    iv.map_or_else(Vec::new, |iv| {
        iv.members()
            .iter()
            .map(|v| v.to_u64().expect("small"))
            .collect()
    })
}

/// Every interval over ℤ/2ʷ, for w = 3 and w = 4, against every other.
/// `negate` is the complement and `implies` the subset relation, exactly.
/// `intersect` is empty exactly when the sets are disjoint, and otherwise
/// the smallest of all the ranges holding the intersection (the
/// intersection of two wrapped ranges is not always a range: `[0,2] ∩
/// [2,0]` over eight values is `{0,2}`).
#[test]
fn intervals_are_sets() {
    use super::Interval;
    for width in [3u32, 4] {
        let max = (1u64 << width) - 1;
        let mut all: Vec<Interval> = Vec::new();
        for lo in 0..=max {
            for hi in 0..=max {
                all.push(Interval::new(lo.into(), hi.into(), width));
            }
        }
        for a in &all {
            let sa = set_of(Some(a));
            let sn = set_of(a.negate().as_ref());
            let complement: Vec<u64> = (0..=max).filter(|v| !sa.contains(v)).collect();
            assert_eq!(sn, complement, "negate {a:?}");
            for b in &all {
                let sb = set_of(Some(b));
                assert_eq!(
                    a.implies(b),
                    sa.iter().all(|v| sb.contains(v)),
                    "implies {a:?} {b:?}"
                );
                let both: Vec<u64> = sa.iter().filter(|v| sb.contains(v)).copied().collect();
                let got = set_of(a.intersect(b).as_ref());
                if both.is_empty() {
                    assert!(got.is_empty(), "intersect {a:?} {b:?}: {got:?}");
                } else {
                    assert!(
                        both.iter().all(|v| got.contains(v)),
                        "intersect {a:?} {b:?}: lost a value: {got:?}"
                    );
                    let smallest = all
                        .iter()
                        .filter(|iv| both.iter().all(|v| set_of(Some(iv)).contains(v)))
                        .map(|iv| set_of(Some(iv)).len())
                        .min()
                        .expect("the full range holds any set");
                    assert_eq!(got.len(), smallest, "intersect {a:?} {b:?}: {got:?}");
                }
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Op {
    Ule,
    Ult,
    Sle,
    Slt,
    Eq,
}

impl Op {
    fn kind(self, l: TermId, r: TermId) -> TermKind {
        match self {
            Self::Ule => TermKind::BvUle(l, r),
            Self::Ult => TermKind::BvUlt(l, r),
            Self::Sle => TermKind::BvSle(l, r),
            Self::Slt => TermKind::BvSlt(l, r),
            Self::Eq => TermKind::Eq(l, r),
        }
    }

    fn holds(self, l: u64, r: u64, m_max: u64) -> bool {
        let signed = |v: u64| {
            if v >= m_max / 2 {
                v as i64 - m_max as i64
            } else {
                v as i64
            }
        };
        match self {
            Self::Ule => l <= r,
            Self::Ult => l < r,
            Self::Sle => signed(l) <= signed(r),
            Self::Slt => signed(l) < signed(r),
            Self::Eq => l == r,
        }
    }
}

fn walk_of<'a>(m: &'a TermManager, memo: &'a super::Memo) -> super::Walk<'a> {
    super::Walk {
        manager: m,
        memo,
        bounds: FxHashMap::default(),
        undo: Vec::new(),
        lits: FxHashMap::default(),
        fuel: super::FORMULA_FUEL,
        depth: 0,
    }
}

/// Every bound rule, against the arithmetic: each comparison, each way
/// round, every constant, with and without a shifted sum; and the top bits
/// of `x` all zero.
#[test]
fn bounds_are_the_arithmetic() {
    use super::{Bound, Interval, classify, evaluate, side};
    use num_bigint::BigInt;
    use num_traits::{One, Zero};
    for width in [4u32, 6] {
        let m_max = 1u64 << width;
        let mut m = TermManager::new();
        let w = m.sorts.bitvec(width);
        let bool_sort = m.sorts.bool_sort;
        let x = m.mk_var("x", w);
        let mut memo = super::Memo::default();
        for k in [0u64, 1, 3, m_max - 1] {
            let xs = if k == 0 {
                x
            } else {
                let kc = m.mk_bitvec(k, width);
                raw(TermKind::BvAdd(x, kc), w, &mut m)
            };
            for c in 0..m_max {
                let cc = m.mk_bitvec(c, width);
                for op in [Op::Ule, Op::Ult, Op::Sle, Op::Slt, Op::Eq] {
                    for swapped in [false, true] {
                        let kind = if swapped {
                            op.kind(cc, xs)
                        } else {
                            op.kind(xs, cc)
                        };
                        let t = raw(kind.clone(), bool_sort, &mut m);
                        evaluate(t, &m, &mut memo);
                        let (a, b) = super::sides(&kind);
                        let bound = classify(
                            &kind,
                            &side(&memo.bv(&a), &a),
                            &side(&memo.bv(&b), &b),
                            width,
                        );
                        let value_of =
                            |side: &TermId, xv: u64| if *side == xs { (xv + k) % m_max } else { c };
                        let want: Vec<u64> = (0..m_max)
                            .filter(|xv| op.holds(value_of(&a, *xv), value_of(&b, *xv), m_max))
                            .collect();
                        let got = match &bound {
                            None => panic!("{kind:?}: not a bound"),
                            Some(Bound::Empty) => Vec::new(),
                            Some(Bound::Is(key, iv)) => {
                                assert_eq!(*key, x, "{kind:?}: the key is the atom");
                                set_of(Some(iv))
                            }
                        };
                        assert_eq!(got, want, "{kind:?} k={k} c={c}");
                    }
                }
            }
        }
        // The top bits of `x` all zero.
        for low in 1..width {
            let narrow = m.sorts.bitvec(width - low);
            let ext = raw(
                TermKind::BvExtract {
                    high: width - 1,
                    low,
                    arg: x,
                },
                narrow,
                &mut m,
            );
            let zero = m.mk_bitvec(0, width - low);
            let eq = raw(TermKind::Eq(ext, zero), bool_sort, &mut m);
            evaluate(eq, &m, &mut memo);
            let walk = walk_of(&m, &memo);
            assert_eq!(
                walk.bound_of(eq),
                Some(Bound::Is(
                    x,
                    Interval::new(
                        BigInt::zero(),
                        BigInt::from(1u64 << low) - BigInt::one(),
                        width
                    )
                )),
                "low={low}"
            );
        }
    }
}

/// Property: whatever the walk decides, holds.  Random formulas over `x`
/// at width 4 and a Boolean `b`, from a small pool of bounded atoms so that
/// bounds and literals recur, checked on all 32 assignments – eight seeds of
/// 600 formulas each.  (The first seed caught `¬(a ⊕ b)` read as `¬a ⊕ ¬b`.)
#[test]
fn what_the_walk_decides_holds() {
    use super::{Memo, decide, evaluate};
    let mut m = TermManager::new();
    let w4 = m.sorts.bitvec(4);
    let bool_sort = m.sorts.bool_sort;
    let x = m.mk_var("x", w4);
    let b = m.mk_var("b", bool_sort);
    let atoms: Vec<TermId> = {
        let mut v = Vec::new();
        for (k, c) in [
            (0u64, 5u64),
            (0, 0),
            (1, 7),
            (3, 9),
            (0, 15),
            (2, 3),
            (0, 8),
            (1, 14),
        ] {
            let xs = if k == 0 {
                x
            } else {
                let kc = m.mk_bitvec(k, 4);
                raw(TermKind::BvAdd(x, kc), w4, &mut m)
            };
            let cc = m.mk_bitvec(c, 4);
            v.push(raw(TermKind::BvUle(xs, cc), bool_sort, &mut m));
            v.push(raw(TermKind::BvUlt(cc, xs), bool_sort, &mut m));
            v.push(raw(TermKind::Eq(xs, cc), bool_sort, &mut m));
            v.push(raw(TermKind::BvSle(xs, cc), bool_sort, &mut m));
            v.push(raw(TermKind::BvSlt(xs, cc), bool_sort, &mut m));
        }
        let w3 = m.sorts.bitvec(3);
        let ext = raw(
            TermKind::BvExtract {
                high: 3,
                low: 1,
                arg: x,
            },
            w3,
            &mut m,
        );
        v.push(raw(TermKind::Eq(ext, m.mk_bitvec(0, 3)), bool_sort, &mut m));
        v.push(b);
        v.push(raw(TermKind::Not(b), bool_sort, &mut m));
        v
    };
    fn build(
        next: &mut impl FnMut() -> u64,
        m: &mut TermManager,
        atoms: &[TermId],
        bool_sort: SortId,
        depth: u32,
    ) -> TermId {
        if depth == 0 || next().is_multiple_of(4) {
            return atoms[(next() % atoms.len() as u64) as usize];
        }
        let pick = next() % 8;
        if pick == 0 {
            let a = build(next, m, atoms, bool_sort, depth - 1);
            return raw(TermKind::Not(a), bool_sort, m);
        }
        if pick == 1 {
            let c = build(next, m, atoms, bool_sort, depth - 1);
            let a = build(next, m, atoms, bool_sort, depth - 1);
            let d = build(next, m, atoms, bool_sort, depth - 1);
            return raw(TermKind::Ite(c, a, d), bool_sort, m);
        }
        let a = build(next, m, atoms, bool_sort, depth - 1);
        let d = build(next, m, atoms, bool_sort, depth - 1);
        if pick == 2 {
            // A nested conjunction of the same mode, as the inputs carry.
            let e = build(next, m, atoms, bool_sort, depth - 1);
            let inner = raw(TermKind::And([a, d].into_iter().collect()), bool_sort, m);
            return raw(
                TermKind::And([inner, e].into_iter().collect()),
                bool_sort,
                m,
            );
        }
        match pick {
            3 | 4 => raw(TermKind::Or([a, d].into_iter().collect()), bool_sort, m),
            5 => raw(TermKind::Xor(a, d), bool_sort, m),
            _ => raw(TermKind::Implies(a, d), bool_sort, m),
        }
    }
    let mut memo = Memo::default();
    let mut decided = 0;
    for seed in 1..=8u64 {
        let mut state = 0x9e37_79b9_7f4a_7c15 ^ (seed.wrapping_mul(0x1234_5678_9abc_def1));
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for _ in 0..600 {
            let f = build(&mut next, &mut m, &atoms, bool_sort, 6);
            let _ = evaluate(f, &m, &mut memo);
            let says = decide(f, &m, &mut memo);
            // `b` is read through its own variable slot: both polarities.
            let all: Vec<bool> = [0u32, 1]
                .iter()
                .flat_map(|bv| (0u32..16).map(|xv| eval_bool(f, (x, b), (xv, *bv), &m)))
                .collect();
            match says {
                Some(true) => {
                    assert!(
                        all.iter().all(|v| *v),
                        "seed {seed}: decided valid, is not: {:?}",
                        m.get(f).map(|d| &d.kind)
                    )
                }
                Some(false) => assert!(
                    all.iter().all(|v| !v),
                    "seed {seed}: decided refuted, is not: {:?}",
                    m.get(f).map(|d| &d.kind)
                ),
                None => {}
            }
            decided += usize::from(says.is_some());
        }
    }
    assert!(decided > 160, "the property exercised the walk: {decided}");
}

/// A conjunction nested 3,000 deep, the `BBB-32` shape: flattened as the
/// walk goes, so the three conjuncts that decide it are found without
/// recursion and without a circuit.
#[test]
fn a_deeply_nested_conjunction_is_flattened() {
    let mut script = String::from(
        "(set-logic QF_BV)\n(declare-fun x () (_ BitVec 32))\n(declare-fun b () Bool)\n(assert (not (and true ",
    );
    for _ in 0..3_000 {
        script.push_str("(and true ");
    }
    script.push_str(
        "(and (or (not (bvult #x00000000 x)) (not (bvult #x00000000 x)))
                    (or (not b) (= x #x00000002))
                    (or b (bvult #x00000002 x))))",
    );
    for _ in 0..3_000 {
        script.push(')');
    }
    script.push_str("))\n(check-sat)");
    let mut ctx = Context::new();
    assert_eq!(solve_str(&mut ctx, &script), "sat");
    assert!(!ctx.solver().bv.has_circuits(), "nothing was blasted");
}

/// The `tacas07` core: `x = 0`, `(or (not b) (= x 2))`, `(or b (bvult 2 x))`
/// under a negated conjunction is `true` – no circuit.  The neighbour with
/// `0` for `2` is satisfiable and not decided.
#[test]
fn the_tacas07_core_is_decided_and_its_neighbour_is_not() {
    let mut ctx = Context::new();
    assert_eq!(
        solve_str(
            &mut ctx,
            "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 32))
            (declare-fun b () Bool)
            (assert (not (and (or (not (bvult #x00000000 x)) (not (bvult #x00000000 x)))
                              (or (not b) (= x #x00000002))
                              (or b (bvult #x00000002 x)))))
            (check-sat)"
        ),
        "sat"
    );
    assert!(!ctx.solver().bv.has_circuits(), "nothing was blasted");

    let mut ctx = Context::new();
    let out = ctx
        .execute_script(
            "(set-logic QF_BV)
            (declare-fun x () (_ BitVec 32))
            (declare-fun b () Bool)
            (assert (not (and (or (not (bvult #x00000000 x)) (not (bvult #x00000000 x)))
                              (or (not b) (= x #x00000000))
                              (or b (bvult #x00000000 x)))))
            (check-sat)
            (get-value (x b))",
        )
        .expect("script executes");
    let out: Vec<String> = out
        .iter()
        .map(|r| r.split_whitespace().collect::<Vec<_>>().join(" "))
        .collect();
    assert_eq!(out[0], "sat", "{out:?}");
    // A model of the neighbour: some conjunct of the negated conjunction
    // is false at it.
    let model = &out[1];
    let x_hex = model
        .split("(x #x")
        .nth(1)
        .and_then(|r| r.split(')').next())
        .expect("x in the model");
    let x_val = u32::from_str_radix(x_hex, 16).expect("hex");
    let b_val = model.contains("(b true)");
    let p = x_val == 0;
    let second = !b_val || x_val == 0;
    let third = b_val || x_val > 0;
    assert!(
        !(p && second && third),
        "the model {model} satisfies the conjunction"
    );
    assert!(ctx.solver().bv.has_circuits(), "kept, and blasted");
}

/// The issue's two cells, pinned by content: each is decided before any
/// circuit is built, and searched with the ask off.
#[test]
fn the_tacas07_cells_are_decided_before_the_blast() {
    use nixie_testcorpus::{read_bytes, require_path};

    let cells = [
        (
            "smt-lib/non-incremental/QF_BV/tacas07/BBB-32.smt2",
            0x01cd_a23d_db2e_0d4e_u64,
        ),
        (
            "smt-lib/non-incremental/QF_BV/tacas07/rfunit_flat-64.smt2",
            0x6424_1e8c_5f57_ab64_u64,
        ),
    ];
    for (rel, want) in cells {
        let path = require_path(rel);
        let bytes = read_bytes(rel);
        let mut hash = 0xcbf2_9ce4_8422_2325_u64;
        for byte in bytes {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x100_0000_01b3);
        }
        assert_eq!(hash, want, "{rel}: the pinned cell's content changed");
        let script = std::fs::read_to_string(&path).expect("reads the cell");

        let mut ctx = Context::new();
        let out = ctx.execute_script(&script).expect("executes");
        assert_eq!(
            out.iter().map(String::as_str).collect::<Vec<_>>(),
            ["sat"],
            "{rel}"
        );
        assert!(
            !ctx.solver().bv.has_circuits(),
            "{rel}: nothing was blasted"
        );

        // The matched null.
        let mut ctx = crate::Context::with_config(crate::SolverConfig {
            knobs: crate::knobs::SolverKnobs {
                bv_assert_ask: false,
                ..Default::default()
            },
            ..Default::default()
        });
        let out = ctx.execute_script(&script).expect("executes");
        assert_eq!(
            out.iter().map(String::as_str).collect::<Vec<_>>(),
            ["sat"],
            "{rel}"
        );
        assert!(
            ctx.solver().bv.has_circuits(),
            "{rel}: blasted with the ask off"
        );
    }
}
