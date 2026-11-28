//! `tests`: tests for `check_fp_model`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_rational::Rational64;

/// `eval_real_core` with a fresh memo, mirroring how `eval_fp_core`
/// drives it.
fn eval_real(finder: &FpModelFinder<'_>, term: TermId) -> Option<f64> {
    let mut memo: FxHashMap<TermId, Option<f64>> = FxHashMap::default();
    finder.eval_real_core(term, &mut memo)
}

// ========  ========
// Semantic pins: small inputs with known-exact answers.
// ========  ========

#[test]
fn eval_real_pins_the_arithmetic_shapes() {
    let mut manager = TermManager::new();
    let bool_sort = manager.sorts.bool_sort;
    let three_halves = manager.mk_real(Rational64::new(3, 2));
    let five_halves = manager.mk_real(Rational64::new(5, 2));
    let two = manager.mk_int(2);
    let one = manager.mk_int(1);
    let sum = manager.mk_add(vec![three_halves, five_halves]); // 4.0
    let product = manager.mk_mul(vec![sum, two]); // 8.0
    let diff = manager.mk_sub(product, one); // 7.0
    let neg = manager.mk_neg(diff); // -7.0
    let quotient = manager.mk_div(neg, two); // -3.5
    let zero = manager.mk_int(0);
    let div_by_zero = manager.mk_div(three_halves, zero);
    let opaque = manager.mk_var("p", bool_sort);
    let sum_with_opaque = manager.mk_add(vec![three_halves, opaque]);

    let finder = FpModelFinder::new(&manager);
    assert_eq!(eval_real(&finder, quotient), Some(-3.5));
    assert_eq!(
        eval_real(&finder, div_by_zero),
        None,
        "division by zero must stay an honest unknown"
    );
    assert_eq!(
        eval_real(&finder, sum_with_opaque),
        None,
        "an unsupported operand makes the whole sum unknown"
    );
}

#[test]
fn eval_fp_pins_arithmetic_over_pinned_variables() {
    let mut manager = TermManager::new();
    let fp_sort = manager.sorts.float_sort(11, 53);
    let x = manager.mk_var("x", fp_sort);
    let y = manager.mk_var("y", fp_sort);
    let add = manager.mk_fp_add(RoundingMode::RNE, x, y);
    let neg = manager.mk_fp_neg(add);
    let abs = manager.mk_fp_abs(neg);
    let free = manager.mk_var("free", fp_sort);
    let add_free = manager.mk_fp_add(RoundingMode::RNE, x, free);

    let mut finder = FpModelFinder::new(&manager);
    finder.values.insert(x, FpValue::from_f64(1.5));
    finder.values.insert(y, FpValue::from_f64(2.25));

    assert_eq!(finder.eval_fp(add), Some(FpValue::from_f64(3.75)));
    assert_eq!(finder.eval_fp(neg), Some(FpValue::from_f64(-3.75)));
    assert_eq!(finder.eval_fp(abs), Some(FpValue::from_f64(3.75)));
    assert_eq!(
        finder.eval_fp(free),
        None,
        "an unpinned variable stays unknown"
    );
    assert_eq!(finder.eval_fp(add_free), None, "unknown operands propagate");
}

/// Each conversion applies the rounding mode of its *own* term: `1/3` is
/// not representable in float32, so rounding toward positive and toward
/// zero must land on adjacent, strictly ordered values.  This pins that
/// the worklist applies modes immediately before each operation instead
/// of letting one leak across scheduled operations.
#[test]
fn eval_fp_applies_each_conversions_own_rounding_mode() {
    let mut manager = TermManager::new();
    let third = manager.mk_real(Rational64::new(1, 3));
    let rtp = manager.mk_real_to_fp(RoundingMode::RTP, third, 8, 24);
    let rtz = manager.mk_real_to_fp(RoundingMode::RTZ, third, 8, 24);

    let mut finder = FpModelFinder::new(&manager);
    let vp = finder.eval_fp(rtp).and_then(|v| v.to_f32());
    let vz = finder.eval_fp(rtz).and_then(|v| v.to_f32());
    assert!(
        vp.zip(vz).is_some_and(|(p, z)| p > z),
        "RTP must round 1/3 up and RTZ down; got {vp:?} vs {vz:?}"
    );
}

#[test]
fn eval_bool_pins_connective_semantics_including_unknowns() {
    let mut manager = TermManager::new();
    let fp_sort = manager.sorts.float_sort(11, 53);
    let bool_sort = manager.sorts.bool_sort;
    let x = manager.mk_var("x", fp_sort);
    let p = manager.mk_var("p", bool_sort);
    let is_zero = manager.mk_fp_is_zero(x);
    let is_neg = manager.mk_fp_is_negative(x);
    let not_zero = manager.mk_not(is_zero);
    let and_unknown = manager.mk_and(vec![is_zero, p]);
    let and_false = manager.mk_and(vec![p, is_neg]);
    let or_unknown = manager.mk_or(vec![is_neg, p]);
    let or_true = manager.mk_or(vec![p, is_zero]);

    let mut finder = FpModelFinder::new(&manager);
    finder
        .values
        .insert(x, FpValue::pos_zero(FpFormat::new(11, 53)));

    assert_eq!(finder.eval_bool(is_zero), Some(true));
    assert_eq!(finder.eval_bool(is_neg), Some(false), "+0 is not negative");
    assert_eq!(finder.eval_bool(not_zero), Some(false));
    assert_eq!(finder.eval_bool(and_unknown), None);
    assert_eq!(
        finder.eval_bool(and_false),
        Some(false),
        "a definite false dominates an unknown sibling"
    );
    assert_eq!(finder.eval_bool(or_unknown), None);
    assert_eq!(
        finder.eval_bool(or_true),
        Some(true),
        "a definite true dominates an unknown sibling"
    );
}

#[test]
fn eval_bool_eq_uses_fp_first_then_boolean_fallback() {
    let mut manager = TermManager::new();
    let fp_sort = manager.sorts.float_sort(11, 53);
    let x = manager.mk_var("x", fp_sort);
    let y = manager.mk_var("y", fp_sort);
    let n1 = manager.mk_var("n1", fp_sort);
    let n2 = manager.mk_var("n2", fp_sort);
    let eq_fp = manager.mk_eq(x, y);
    let eq_nan = manager.mk_eq(n1, n2);
    let is_zero_x = manager.mk_fp_is_zero(x);
    let t = manager.mk_true();
    let eq_bool = manager.mk_eq(t, is_zero_x);

    let mut finder = FpModelFinder::new(&manager);
    finder.values.insert(x, FpValue::from_f64(2.5));
    finder.values.insert(y, FpValue::from_f64(2.5));
    let format = FpFormat::new(11, 53);
    finder.values.insert(n1, FpValue::nan(format));
    finder.values.insert(n2, FpValue::nan(format));

    assert_eq!(
        finder.eval_bool(eq_fp),
        Some(true),
        "FP structural-equality path"
    );
    assert_eq!(
        finder.eval_bool(eq_nan),
        Some(true),
        "all NaNs are structurally equal under SMT-LIB `=`"
    );
    assert_eq!(
        finder.eval_bool(eq_bool),
        Some(false),
        "Boolean fallback: (= true (fp.isZero 2.5)) is false"
    );
}

/// End-to-end pin of the construct-and-verify pipeline over the new
/// evaluators: a witness is found and verified for a satisfiable set, and
/// the finder declines (never guesses) when its witness fails to verify.
#[test]
fn find_verifies_a_witness_and_declines_a_contradiction() {
    let mut manager = TermManager::new();
    let fp_sort = manager.sorts.float_sort(11, 53);
    let x = manager.mk_var("x", fp_sort);
    let is_zero = manager.mk_fp_is_zero(x);
    let is_neg = manager.mk_fp_is_negative(x);
    let is_normal = manager.mk_fp_is_normal(x);

    let mut finder = FpModelFinder::new(&manager);
    assert!(
        finder.find(&[is_zero, is_neg]),
        "-0 witnesses isZero ∧ isNegative"
    );

    let mut finder = FpModelFinder::new(&manager);
    assert!(
        !finder.find(&[is_zero, is_normal]),
        "the zero witness cannot satisfy isNormal; the finder must decline"
    );
}

// ========  ========
// Shared-DAG regressions: doubling DAGs that were exponential without the
// per-call memo must now be linear.
// ========  ========

#[test]
fn eval_real_shared_add_dag_is_linear_not_exponential() {
    const LEVELS: i32 = 60;
    let mut manager = TermManager::new();
    let mut term = manager.mk_real(Rational64::new(3, 2));
    for _ in 0..LEVELS {
        term = manager.mk_add(vec![term, term]);
    }

    let finder = FpModelFinder::new(&manager);
    assert_eq!(
        eval_real(&finder, term),
        Some(1.5 * (2.0f64).powi(LEVELS)),
        "60 exact doublings of 1.5"
    );
}

#[test]
fn eval_fp_shared_add_dag_is_linear_not_exponential() {
    const LEVELS: i32 = 60;
    let mut manager = TermManager::new();
    let fp_sort = manager.sorts.float_sort(11, 53);
    let x = manager.mk_var("x", fp_sort);
    let mut term = x;
    for _ in 0..LEVELS {
        term = manager.mk_fp_add(RoundingMode::RNE, term, term);
    }

    let mut finder = FpModelFinder::new(&manager);
    finder.values.insert(x, FpValue::from_f64(1.5));
    assert_eq!(
        finder.eval_fp(term),
        Some(FpValue::from_f64(1.5 * (2.0f64).powi(LEVELS))),
        "60 exact doublings of 1.5 through the IEEE engine"
    );
}

#[test]
fn eval_bool_shared_and_dag_is_linear_not_exponential() {
    const LEVELS: usize = 60;
    let mut manager = TermManager::new();
    let fp_sort = manager.sorts.float_sort(11, 53);
    let bool_sort = manager.sorts.bool_sort;
    let x = manager.mk_var("x", fp_sort);
    let mut term = manager.mk_fp_is_zero(x);
    for _ in 0..LEVELS {
        // Raw intern: `mk_and` flattens nested `And`s, which would defeat
        // the sharing this test exists to exercise.
        term = manager.intern_term(TermKind::And([term, term].into_iter().collect()), bool_sort);
    }

    let mut finder = FpModelFinder::new(&manager);
    finder
        .values
        .insert(x, FpValue::pos_zero(FpFormat::new(11, 53)));
    assert_eq!(finder.eval_bool(term), Some(true));
}

// ========  ========
// Deep-nesting regressions on a 128 KiB stack.
//
// Each `(STACK_SIZE, DEPTH)` pair below was scaled down from
// (1 MiB, 100 000) by a factor of 8 on both sides.  What these tests pin
// is the ~10 bytes of stack available per nesting level – no native frame
// fits in that, so a recursive evaluator still dies – not the absolute
// depth, and the smaller pair costs a 64th of the construction work.
// Never raise one of the two without the other.
// ========  ========

#[test]
fn eval_real_survives_a_deep_neg_chain_on_a_small_stack() {
    const STACK_SIZE: usize = 1 << 17; // 128 KiB
    const DEPTH: usize = 12_500;

    let handle = std::thread::Builder::new()
        .stack_size(STACK_SIZE)
        .spawn(|| {
            let mut manager = TermManager::new();
            let mut term = manager.mk_real(Rational64::new(3, 2));
            for _ in 0..DEPTH {
                term = manager.mk_neg(term);
            }
            let finder = FpModelFinder::new(&manager);
            assert_eq!(
                eval_real(&finder, term),
                Some(1.5),
                "an even number of negations returns the original value"
            );
        })
        .expect("spawning a 128 KiB-stack thread should succeed");
    handle
        .join()
        .expect("eval_real must return on a 128 KiB stack instead of overflowing");
}

#[test]
fn eval_fp_survives_a_deep_conversion_chain_on_a_small_stack() {
    const STACK_SIZE: usize = 1 << 17; // 128 KiB
    const DEPTH: usize = 12_500;

    let handle = std::thread::Builder::new()
        .stack_size(STACK_SIZE)
        .spawn(|| {
            let mut manager = TermManager::new();
            let three_halves = manager.mk_real(Rational64::new(3, 2));
            let mut term = manager.mk_real_to_fp(RoundingMode::RNE, three_halves, 11, 53);
            for _ in 0..DEPTH {
                term = manager.mk_fp_to_fp(RoundingMode::RNE, term, 11, 53);
            }
            let mut finder = FpModelFinder::new(&manager);
            assert_eq!(
                finder.eval_fp(term),
                Some(FpValue::from_f64(1.5)),
                "identity conversions must preserve 1.5 through every level"
            );
        })
        .expect("spawning a 128 KiB-stack thread should succeed");
    handle
        .join()
        .expect("eval_fp must return on a 128 KiB stack instead of overflowing");
}

#[test]
fn eval_bool_survives_a_deep_eq_chain_on_a_small_stack() {
    const STACK_SIZE: usize = 1 << 17; // 128 KiB
    const DEPTH: usize = 12_500;

    let handle = std::thread::Builder::new()
        .stack_size(STACK_SIZE)
        .spawn(|| {
            let mut manager = TermManager::new();
            let fp_sort = manager.sorts.float_sort(11, 53);
            let x = manager.mk_var("x", fp_sort);
            let t = manager.mk_true();
            let mut term = manager.mk_fp_is_zero(x);
            for _ in 0..DEPTH {
                // `mk_eq` folds only constant pairs, so `(= true prev)`
                // nests one level per iteration.
                term = manager.mk_eq(t, term);
            }
            let mut finder = FpModelFinder::new(&manager);
            finder
                .values
                .insert(x, FpValue::pos_zero(FpFormat::new(11, 53)));
            assert_eq!(
                finder.eval_bool(term),
                Some(true),
                "every level of the (= true …) chain evaluates to true"
            );
        })
        .expect("spawning a 128 KiB-stack thread should succeed");
    handle
        .join()
        .expect("eval_bool must return on a 128 KiB stack instead of overflowing");
}
