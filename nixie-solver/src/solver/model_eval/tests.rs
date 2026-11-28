//! `tests`: tests for `model_eval`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::{
    EagerKind, EvalOutcome, EvalVal, combine_eager, combine_eq, combine_eq_certify,
    combine_int_div_mod, encode_depth_limit,
};
use crate::solver::Solver;
use crate::solver::types::Model;
use nixie_core::ast::{TermId, TermKind, TermManager};
use num_rational::Rational64;
use smallvec::SmallVec;

/// `2^62` fits `i64`, but `2^62 + 2^62 = 2^63` does not – the smallest
/// round number that makes `Rational64` addition overflow.
const HALF_MAX: i64 = 1 << 62;

/// Build an arithmetic node whose operands are literals WITHOUT the
/// builder's constant folding.  The builder folds two-literal `+`, `-`,
/// `*` and negation exactly in `BigInt` at construction now, so the
/// evaluator's own checked-i64 paths -- still live for *model values*
/// mixed with literals, e.g. a variable pinned to `2^62` in the model
/// appearing under another `+` -- can only be pointed at the shape by
/// constructing the node directly.
fn unfolded(kind: TermKind, manager: &mut TermManager) -> TermId {
    let sort = manager.sorts.int_sort;
    manager.intern_term(kind, sort)
}

/// The stack the in-budget regression tests in this module run their
/// evaluation on.  1 MiB is what an embedder's worker thread typically
/// gets, and a native stack overflow aborts the process – so "the closure
/// returned at all" is itself part of each assertion.
const WORKER_STACK: usize = 1 << 20;

/// The stack the *past-the-budget* test below runs on.
///
/// Formerly an eighth of [`WORKER_STACK`], "pinning ~21 B per level" of
/// the *recursive* evaluator this driver replaced.  The pin was
/// misconceived twice over: the driver's native usage is **constant** in
/// the term's depth (see the module doc), and the small thread's real
/// load is the closure's own frame – `outcome` + `gate_refuses` inlined
/// together in the release profile exceed 128 KiB *at any depth*
/// (verified: the closure overflowed 128 KiB with a 64-level chain), so
/// the old constant was testing release codegen luck, not the evaluator.
/// [`WORKER_STACK`] holds the closure in both profiles (the sibling
/// in-budget test's own evidence).
const DEEP_WORKER_STACK: usize = 1 << 20;

/// Run `body` on a fresh thread with `stack_size` bytes of stack.
fn on_stack<T: Send + 'static>(stack_size: usize, body: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(stack_size)
        .spawn(body)
        .expect("spawn worker thread")
        .join()
        .expect("worker thread must return, not abort")
}

/// Run `body` on a fresh [`WORKER_STACK`] thread and return its result.
fn on_worker_stack<T: Send + 'static>(body: impl FnOnce() -> T + Send + 'static) -> T {
    on_stack(WORKER_STACK, body)
}

/// A solver holding exactly `assertions`, with an empty (but present)
/// model, ready for the gate.
fn solver_with(assertions: Vec<TermId>) -> Solver {
    let mut solver = Solver::new();
    solver.assertions = assertions;
    solver.model = Some(Model::new());
    solver
}

/// The gate's answer for a single assertion.
fn gate_refuses(manager: &TermManager, assertion: TermId) -> bool {
    solver_with(vec![assertion]).model_refutes_assertions(manager)
}

/// The evaluator's outcome for a single term.
fn outcome(manager: &TermManager, term: TermId) -> EvalOutcome {
    let solver = solver_with(Vec::new());
    let model = Model::new();
    solver.eval_in_model_outcome(term, &model, manager, 0)
}

#[test]
fn bv_certificate_reads_exact_wide_values_and_normalizes_raw_residues() {
    let mut manager = TermManager::new();
    let width = 129;
    let sort = manager.sorts.bitvec(width);
    let x = manager.mk_var("x", sort);
    let negative = manager.intern_term(
        TermKind::BitVecConst {
            value: (-1).into(),
            width,
        },
        sort,
    );
    let canonical = manager.mk_bitvec(-1, width);
    let equal = manager.mk_eq(x, canonical);
    let zero = manager.mk_bitvec(0, width);
    let unequal = manager.mk_eq(x, zero);
    let mut model = Model::new();
    model.set(x, negative);
    let solver = solver_with(Vec::new());
    for certificate in [false, true] {
        solver.eq_collision_verifies.set(certificate);
        assert_eq!(
            solver.eval_in_model_outcome(equal, &model, &manager, 0),
            EvalOutcome::boolean(true)
        );
        assert_eq!(
            solver.eval_in_model_outcome(unequal, &model, &manager, 0),
            EvalOutcome::boolean(false)
        );
    }
}

#[test]
fn opaque_bv_model_values_must_match_the_declared_width() {
    let mut manager = TermManager::new();
    let sort = manager.sorts.bitvec(8);
    let f = manager.mk_apply("f", [], sort);
    let wrong = manager.mk_bitvec(15, 4);
    let mut model = Model::new();
    model.set(f, wrong);
    let solver = solver_with(Vec::new());
    assert_eq!(
        solver.eval_in_model_outcome(f, &model, &manager, 0),
        EvalOutcome::UNDETERMINED
    );
}

#[test]
fn bv_doubling_dag_is_memoized_on_the_shared_frame_stack() {
    let mut manager = TermManager::new();
    let sort = manager.sorts.bitvec(129);
    let x = manager.mk_var("x", sort);
    let one = manager.mk_bitvec(1, 129);
    let mut term = x;
    for _ in 0..72 {
        term = manager.intern_term(TermKind::BvAdd(term, term), sort);
    }
    let mut model = Model::new();
    model.set(x, one);
    let solver = solver_with(Vec::new());
    assert_eq!(
        solver.eval_in_model_outcome(term, &model, &manager, 0),
        EvalOutcome::bits(num_bigint::BigInt::from(1) << 72usize, 129)
    );
}

#[test]
fn alternating_boolean_bv_conditionals_do_not_reenter_the_native_stack() {
    on_worker_stack(|| {
        let mut manager = TermManager::new();
        let sort = manager.sorts.bitvec(8);
        let bool_sort = manager.sorts.bool_sort;
        let x = manager.mk_var("x", sort);
        let one = manager.mk_bitvec(1, 8);
        let zero = manager.mk_bitvec(0, 8);
        let mut term = x;
        for _ in 0..5_000 {
            let cond = manager.intern_term(TermKind::Eq(term, one), bool_sort);
            term = manager.intern_term(TermKind::Ite(cond, term, zero), sort);
        }
        let mut model = Model::new();
        model.set(x, one);
        let solver = solver_with(Vec::new());
        assert_eq!(
            solver.eval_in_model_outcome(term, &model, &manager, 0),
            EvalOutcome::UNDETERMINED
        );
    });
}

/// An overflowing `+` under an assertion the model genuinely **violates**.
///
/// `(< (+ 2^62 2^62) 0)` is false – `2^63` is positive – so the gate must
/// refuse the model.  Unchecked, this wrapped to `i64::MIN < 0` in release
/// and reported `true`, hiding the violation; in debug it aborted with
/// `attempt to add with overflow` before answering anything at all.  The
/// exact channel evaluates the sum to `NumBig(2^63)` and the comparison
/// DECIDES it – the refusal is now semantic, not a width concession.
#[test]
fn overflowing_addition_never_hides_a_violated_assertion() {
    let mut manager = TermManager::new();
    let half = manager.mk_int(HALF_MAX);
    let sum = unfolded(
        TermKind::Add(SmallVec::from_iter([half, half])),
        &mut manager,
    );
    let zero = manager.mk_int(0);
    let assertion = manager.mk_lt(sum, zero);

    assert!(matches!(
        outcome(&manager, sum),
        EvalOutcome::Value(EvalVal::NumBig(_))
    ));
    assert!(gate_refuses(&manager, assertion));
}

/// `eval_linear` (the congruence-equality candidate helper) evaluates
/// `2^62 + 2^62`, `2^63 · 2` and `-2^63 - 1` EXACTLY.  Its old bare
/// `Rational64` folds wrapped here (`2^62 + 2^62 → i64::MIN`), so the
/// congruence blocker could pair (or split) applications on fabricated
/// values – the last unchecked narrow-accumulation site in the
/// evaluator's periphery (the handoff's item, closed by the
/// checked-then-exact `LinVal` channel mirroring `combine_eager`).
#[test]
fn eval_linear_folds_exact_beyond_narrow_width() {
    use super::{LinVal, eval_linear};
    use num_bigint::BigInt;
    use num_rational::BigRational;
    let mut manager = TermManager::new();
    let arith = nixie_theories::arithmetic::ArithSolver::new(true);

    // `2^62 + 2^62` – the addition that used to wrap.
    let half = manager.mk_int(1i64 << 62);
    let sum = unfolded(
        TermKind::Add(SmallVec::from_iter([half, half])),
        &mut manager,
    );
    let want = LinVal::Wide(BigRational::from(BigInt::from(1i64) << 63));
    assert_eq!(eval_linear(sum, &arith, &manager, 0).as_ref(), Some(&want));

    // `(2^62 + 2^62) · 2` – exact multiplication past every width.
    let two = manager.mk_int(2);
    let prod = unfolded(TermKind::Mul(SmallVec::from_iter([sum, two])), &mut manager);
    let want2 = LinVal::Wide(BigRational::from(BigInt::from(1i64) << 64));
    assert_eq!(
        eval_linear(prod, &arith, &manager, 0).as_ref(),
        Some(&want2)
    );

    // `-(2^63) - 1` – negation of the wrapped corner, then an exact
    // subtraction; the narrow `-i64::MIN` used to wrap back to itself.
    let one = manager.mk_int(1);
    let neg = unfolded(TermKind::Neg(sum), &mut manager);
    let diff = unfolded(TermKind::Sub(neg, one), &mut manager);
    let want3 = LinVal::Wide(BigRational::from(
        BigInt::from(-1i64 << 63) - BigInt::from(1),
    ));
    assert_eq!(
        eval_linear(diff, &arith, &manager, 0).as_ref(),
        Some(&want3)
    );

    // A wide `IntConst` leaf is an exact value (never `None`, never
    // truncated).
    let wide_leaf = unfolded(TermKind::IntConst(BigInt::from(1i64) << 63), &mut manager);
    assert_eq!(
        eval_linear(wide_leaf, &arith, &manager, 0).as_ref(),
        Some(&LinVal::Wide(BigRational::from(BigInt::from(1i64) << 63)))
    );

    // Exact comparison across the width boundary: `Wide(2^63) ==
    // Narrow(2^63)`... unrepresentable in narrow; instead check that
    // `Wide(2^63 + 1) != Wide(2^63 - 1)` and that a narrow/wide pair
    // with equal VALUES compares equal (`Narrow(2) == Wide(2)`).
    assert_ne!(
        LinVal::Narrow(2.into()),
        LinVal::Wide(BigRational::from(BigInt::from(3)))
    );
    assert_eq!(
        LinVal::Narrow(2.into()),
        LinVal::Wide(BigRational::from(BigInt::from(2)))
    );
}

/// The same overflow under an assertion the model **satisfies**.
///
/// `(>= (+ 2^62 2^62) 0)` is true, and the EXACT channel now evaluates
/// it – the gate can vouch for the model on `2^63`-scale arithmetic.
/// (The width-limited channel refused here by design – precision, not
/// soundness – and the caller answered `Unknown` for a formula it could
/// have called `Sat`; the exact evaluation retires that precision loss.
/// Unchecked – before the checked era – this wrapped the other way and
/// refuted the model on garbage.)
#[test]
fn overflowing_addition_now_vouches_for_a_satisfied_model() {
    let mut manager = TermManager::new();
    let half = manager.mk_int(HALF_MAX);
    let sum = unfolded(
        TermKind::Add(SmallVec::from_iter([half, half])),
        &mut manager,
    );
    let zero = manager.mk_int(0);
    let assertion = manager.mk_ge(sum, zero);

    assert!(!gate_refuses(&manager, assertion));
}

/// Every arithmetic operator the evaluator folds leaves the fixed-width
/// channel when the result does not fit – and the exact continuation
/// CARRIES the value instead of conceding: the outcome is the exact
/// value (`NumBig`), never a wrapped number, and comparisons on it stay
/// decisive.  (The pre-exact channel reported `Unrepresentable`, which
/// the gate treated as a nongenuine block – retiring that concession is
/// what lets boundary-valued models certify; the WRAPPED behaviour
/// before the checked era is what this file's header documents.)
#[test]
fn every_arithmetic_operator_reports_overflow() {
    let mut manager = TermManager::new();
    let half = manager.mk_int(HALF_MAX);
    let two = manager.mk_int(2);
    let min = manager.mk_int(i64::MIN);
    let max = manager.mk_int(i64::MAX);

    let product = unfolded(
        TermKind::Mul(SmallVec::from_iter([half, two])),
        &mut manager,
    );
    let difference = unfolded(TermKind::Sub(min, max), &mut manager);
    let negation = unfolded(TermKind::Neg(min), &mut manager);

    for term in [product, difference, negation] {
        match outcome(&manager, term) {
            EvalOutcome::Value(EvalVal::NumBig(_)) => {}
            EvalOutcome::Unrepresentable => {}
            other => panic!("overflow must leave the narrow channel exactly, got {other:?}"),
        }
    }
    // And the exact values are the TRUE ones (`-i64::MIN = 2^63`).
    let negation = unfolded(TermKind::Neg(min), &mut manager);
    match outcome(&manager, negation) {
        EvalOutcome::Value(EvalVal::NumBig(b)) => assert_eq!(
            *b,
            num_rational::BigRational::from(num_bigint::BigInt::from(9_223_372_036_854_775_808u64))
        ),
        other => panic!("exact negation expected, got {other:?}"),
    }
}

/// An overflow the surrounding formula never depends on must not leak out.
///
/// `(or true (< (+ 2^62 2^62) 0))` is decided by its first disjunct, and
/// `(and false …)` by its first conjunct, so neither may be downgraded.
/// This is what the three-valued outcome buys over a "saw an overflow
/// anywhere" flag.
#[test]
fn short_circuited_overflow_does_not_downgrade() {
    let mut manager = TermManager::new();
    let half = manager.mk_int(HALF_MAX);
    let sum = unfolded(
        TermKind::Add(SmallVec::from_iter([half, half])),
        &mut manager,
    );
    let zero = manager.mk_int(0);
    let overflowing = manager.mk_lt(sum, zero);
    // `mk_or` / `mk_and` drop a literal `true` / `false` operand outright,
    // so the deciding operand has to be a comparison the *evaluator*
    // folds rather than one the builder does.
    let one = manager.mk_int(1);
    let truth = manager.mk_lt(zero, one);

    let disjunction = manager.mk_or([truth, overflowing]);
    assert_eq!(
        outcome(&manager, disjunction),
        EvalOutcome::Value(EvalVal::Bool(true))
    );
    assert!(!gate_refuses(&manager, disjunction));

    // `(and <overflow> false)` is `false` whatever the overflow was: the
    // gate refuses, but as a genuine refutation rather than a shrug.
    let falsehood = manager.mk_lt(one, zero);
    let conjunction = manager.mk_and([overflowing, falsehood]);
    assert_eq!(
        outcome(&manager, conjunction),
        EvalOutcome::Value(EvalVal::Bool(false))
    );
    assert!(gate_refuses(&manager, conjunction));
}

/// An unevaluable term that is *not* an overflow stays inconclusive.
///
/// `distinct`, a numeric equality collision and a strict comparison at its
/// boundary are all `Undetermined`, and none of them may downgrade a `Sat`
/// – that distinction is the whole reason the outcome is three-valued and
/// not two.
#[test]
fn ordinary_inconclusiveness_never_downgrades() {
    let mut manager = TermManager::new();
    let one = manager.mk_int(1);
    let zero = manager.mk_int(0);
    // Terms are hash-consed, so `mk_int(1)` twice is the *same* term and
    // `mk_eq` would fold it to `true`.  `(+ 0 1)` used to be a distinct
    // term with the same value (exactly the collision the gate
    // distrusts); the builder folds it to `1` now, so build the add
    // node unfolded to keep the distinct-but-equal shape.
    let other_one = unfolded(
        TermKind::Add(SmallVec::from_iter([zero, one])),
        &mut manager,
    );

    let collision = manager.mk_eq(one, other_one);
    let boundary = manager.mk_lt(one, other_one);
    let unconstrained = manager.mk_var("x", manager.sorts.int_sort);
    let opaque = manager.mk_ge(unconstrained, one);

    for term in [collision, boundary, opaque] {
        assert_eq!(outcome(&manager, term), EvalOutcome::Undetermined);
        assert!(!gate_refuses(&manager, term));
    }
}

/// The evaluator still computes what it always did for ordinary terms.
#[test]
fn arithmetic_and_comparisons_still_fold() {
    let mut manager = TermManager::new();
    let two = manager.mk_int(2);
    let three = manager.mk_int(3);
    let seven = manager.mk_int(7);

    let sum = manager.mk_add([two, three]);
    assert_eq!(
        outcome(&manager, sum),
        EvalOutcome::Value(EvalVal::Num(Rational64::from_integer(5)))
    );
    let product = manager.mk_mul([two, three]);
    assert_eq!(
        outcome(&manager, product),
        EvalOutcome::Value(EvalVal::Num(Rational64::from_integer(6)))
    );
    let difference = manager.mk_sub(three, seven);
    assert_eq!(
        outcome(&manager, difference),
        EvalOutcome::Value(EvalVal::Num(Rational64::from_integer(-4)))
    );
    let negated = manager.mk_neg(seven);
    assert_eq!(
        outcome(&manager, negated),
        EvalOutcome::Value(EvalVal::Num(Rational64::from_integer(-7)))
    );

    let less = manager.mk_lt(sum, product);
    assert_eq!(
        outcome(&manager, less),
        EvalOutcome::Value(EvalVal::Bool(true))
    );
    let at_least = manager.mk_ge(difference, seven);
    assert_eq!(
        outcome(&manager, at_least),
        EvalOutcome::Value(EvalVal::Bool(false))
    );
    let implication = manager.mk_implies(less, at_least);
    assert_eq!(
        outcome(&manager, implication),
        EvalOutcome::Value(EvalVal::Bool(false))
    );
    let choice = manager.mk_ite(less, difference, seven);
    assert_eq!(
        outcome(&manager, choice),
        EvalOutcome::Value(EvalVal::Num(Rational64::from_integer(-4)))
    );
}

/// A deeply nested assertion is evaluated on the heap, not the native
/// stack, and still produces the *exact* right verdict.
///
/// The chain is built with an iterative loop (a recursive test helper would
/// move the overflow into the test itself) and evaluated on a 1 MiB thread.
/// Each level is one `Sub` frame, which the recursive evaluator paid for
/// with a native frame; 1900 of them are well inside the depth budget and
/// were comfortably enough to exhaust that stack.
#[test]
fn deeply_nested_assertion_evaluates_on_a_worker_stack() {
    // Track the real budget so the pin survives future limit changes:
    // stay just inside the live encoder depth cap (the chain is DEPTH
    // levels deep, and the `(>= chain 1)` assertion adds one more).
    let depth: i64 = encode_depth_limit() as i64 - 50;

    let refused = on_worker_stack(move || {
        let mut manager = TermManager::new();
        let one = manager.mk_int(1);
        // Built node-by-node (`intern_term`), not via `mk_sub`: the
        // builder folds a literal-minus-literal chain flat at
        // construction, and the depth this test exists to exercise would
        // never exist.
        let mut chain = manager.mk_int(0);
        for _ in 0..depth {
            chain = unfolded(TermKind::Sub(chain, one), &mut manager);
        }
        // `chain` is exactly `-depth`, so `(>= chain 0)` is false: the gate
        // must refute, and refute for the right reason.
        let value = outcome(&manager, chain);
        let assertion = manager.mk_ge(chain, one);
        (value, gate_refuses(&manager, assertion))
    });

    assert_eq!(
        refused.0,
        EvalOutcome::Value(EvalVal::Num(Rational64::from_integer(-depth)))
    );
    assert!(refused.1);
}

/// A chain past the evaluator's depth budget answers `Undetermined` – the
/// same answer the recursive version gave – rather than aborting the
/// process on the way there.
///
/// The depth stays far past `ENCODE_DEPTH_LIMIT` (512) – twelve times
/// over – so the budget, not the stack, is what answers.
#[test]
fn assertion_past_the_depth_budget_stays_inconclusive() {
    const DEPTH: usize = 6_250;

    let (value, refused) = on_stack(DEEP_WORKER_STACK, || {
        let mut manager = TermManager::new();
        let one = manager.mk_int(1);
        // Direct node construction: `mk_sub` folds the all-literal chain
        // flat (see the sibling test above).
        let mut chain = manager.mk_int(0);
        for _ in 0..DEPTH {
            chain = unfolded(TermKind::Sub(chain, one), &mut manager);
        }
        let assertion = manager.mk_ge(chain, one);
        (outcome(&manager, chain), gate_refuses(&manager, assertion))
    });

    assert_eq!(value, EvalOutcome::Undetermined);
    assert!(!refused);
}

// ======== item 96's J5-(b2): div/mod evaluation + certificate equality ========

fn num_big(n: i64) -> EvalVal {
    EvalVal::NumBig(Box::new(num_rational::BigRational::from(
        num_bigint::BigInt::from(n),
    )))
}

#[test]
fn int_div_mod_euclidean_signs() {
    // SMT-LIB Euclidean semantics: 0 <= a mod b < |b| for BOTH divisor
    // signs; the quotient adjusts so a = b*q + r holds.
    let cases = [
        (7i64, 2i64, 3i64, 1i64), // 7 div 2 = 3, mod = 1
        (-7, 2, -4, 1),           // floor toward -inf
        (7, -2, -3, 1),           // remainder non-negative
        (-7, -2, 4, 1),           // both negative
        (6, 3, 2, 0),
        (-6, 3, -2, 0),
    ];
    for (a, b, q, r) in cases {
        let div = combine_int_div_mod(&num_big(a), &num_big(b), false);
        match div {
            EvalOutcome::Value(EvalVal::NumBig(v)) => {
                assert_eq!(*v.numer(), num_bigint::BigInt::from(q), "{a} div {b}")
            }
            other => panic!("{a} div {b} -> {other:?}"),
        }
        let m = combine_int_div_mod(&num_big(a), &num_big(b), true);
        match m {
            EvalOutcome::Value(EvalVal::NumBig(v)) => {
                assert_eq!(*v.numer(), num_bigint::BigInt::from(r), "{a} mod {b}")
            }
            other => panic!("{a} mod {b} -> {other:?}"),
        }
    }
}

#[test]
fn int_div_mod_fail_closed() {
    // Division by zero is UNINTERPRETED in SMT-LIB: never a guess.
    assert_eq!(
        combine_int_div_mod(&num_big(7), &num_big(0), false),
        EvalOutcome::Undetermined
    );
    // A non-integral operand value (a broken model read) must not be
    // laundered into an integer quotient.
    let half = EvalVal::NumBig(Box::new(num_rational::BigRational::new(
        num_bigint::BigInt::from(1),
        num_bigint::BigInt::from(2),
    )));
    assert_eq!(
        combine_int_div_mod(&half, &num_big(2), false),
        EvalOutcome::Undetermined
    );
}

#[test]
fn certificate_strict_at_equality_decides_on_concrete_operands() {
    use super::CERTIFY_LIVE_READ;
    let n4 = EvalVal::Num(num_rational::Rational64::from_integer(4));
    let big4 = num_big(4);
    // All-concrete operands: `4 > 4` is decisively FALSE (a genuine
    // violation under the published point).
    CERTIFY_LIVE_READ.with(|f| f.set(false));
    assert_eq!(
        combine_eager(
            EagerKind::CmpStrictCertify { less: false },
            &[n4.clone(), n4.clone()]
        ),
        EvalOutcome::Value(EvalVal::Bool(false))
    );
    // Big/narrow mixes compare exactly.
    assert_eq!(
        combine_eager(
            EagerKind::CmpStrictCertify { less: false },
            &[n4.clone(), big4]
        ),
        EvalOutcome::Value(EvalVal::Bool(false))
    );
    assert_eq!(
        combine_eager(
            EagerKind::CmpStrictCertify { less: false },
            &[num_big(5), n4]
        ),
        EvalOutcome::Value(EvalVal::Bool(true))
    );
    // A LIVE read may have dropped a positive delta: equality stays
    // ambiguous (the soften) – the provenance flag governs.
    CERTIFY_LIVE_READ.with(|f| f.set(true));
    let nn = EvalVal::Num(num_rational::Rational64::from_integer(4));
    assert_eq!(
        combine_eager(
            EagerKind::CmpStrictCertify { less: false },
            &[nn.clone(), nn]
        ),
        EvalOutcome::Undetermined
    );
    CERTIFY_LIVE_READ.with(|f| f.set(false));
}

#[test]
fn certificate_equality_decides_both_ways() {
    use EvalOutcome::Value;
    // An exact collision VERIFIES (the equality holds under the
    // assignment); distinct values falsify – narrow and big both.
    assert_eq!(
        combine_eq_certify(&EvalVal::Bool(true), &EvalVal::Bool(true)),
        Value(EvalVal::Bool(true))
    );
    let n2 = EvalVal::Num(num_rational::Rational64::from_integer(-2));
    assert_eq!(
        combine_eq_certify(&n2, &n2),
        Value(EvalVal::Bool(true)),
        "the -2 = -2 collision that was J5-(b2)'s blocker"
    );
    let n3 = EvalVal::Num(num_rational::Rational64::from_integer(3));
    assert_eq!(combine_eq_certify(&n2, &n3), Value(EvalVal::Bool(false)));
    assert_eq!(
        combine_eq_certify(&num_big(-2), &num_big(-2)),
        Value(EvalVal::Bool(true))
    );
    assert_eq!(
        combine_eq_certify(&num_big(-2), &num_big(3)),
        Value(EvalVal::Bool(false))
    );
    // And the REFUTATION-side combine keeps collisions Undetermined
    // (a collision must never veto a `not (= ..)` candidate).
    assert_eq!(combine_eq(n2.clone(), n2), EvalOutcome::Undetermined);
}
