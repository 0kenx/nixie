//! Regression tests for [`extended::collect_fp_constraints_extended`]'s
//! conversion from mutually-recursive native recursion to an explicit,
//! tagged worklist (see `extended.rs`'s module doc for the full rationale).
//!
//! Split out as a child module of `check_fp` (rather than appended inline) so
//! that `check_fp.rs` does not creep back up toward the workspace's
//! 2000-line ceiling; see `euf/solver/tests.rs` for the identical precedent.
use super::*;
use num_rational::Rational64;

/// Build a fresh, empty accumulator bundle -- the same type
/// `collect_fp_data_cached` (check_fp.rs) uses -- so every test spells out
/// only the fields it actually asserts on.
fn empty_data() -> FpConstraintData {
    FpConstraintData::new()
}

/// Calls `collect_fp_constraints_extended` with `data`'s fields as the
/// seventeen accumulator parameters, exactly mirroring
/// `collect_fp_data_cached`'s own call shape in check_fp.rs.
fn collect(
    solver: &FpGoal<'_>,
    term: TermId,
    manager: &TermManager,
    data: &mut FpConstraintData,
    positive: bool,
) {
    solver.collect_fp_constraints_extended(
        term,
        manager,
        &mut data.additions,
        &mut data.divisions,
        &mut data.multiplications,
        &mut data.comparisons,
        &mut data.equalities,
        &mut data.literals,
        &mut data.rounding_add_results,
        &mut data.is_zero,
        &mut data.is_positive,
        &mut data.is_negative,
        &mut data.not_nan,
        &mut data.gt_comparisons,
        &mut data.lt_comparisons,
        &mut data.conversions,
        &mut data.real_to_fp_conversions,
        &mut data.subtractions,
        positive,
    );
}

// ========  ========
// Shallow behavior preservation: small formulas with a known-exact answer.
// ========  ========

#[test]
fn is_zero_at_positive_polarity_is_collected() {
    let mut cache = FxHashMap::default();
    let solver = FpGoal {
        assertions: &[],
        fp_constraint_cache: &mut cache,
    };
    let mut manager = TermManager::new();
    let fp_sort = manager.sorts.float_sort(11, 53);
    let x = manager.mk_var("x", fp_sort);
    let term = manager.mk_fp_is_zero(x);

    let mut data = empty_data();
    collect(&solver, term, &manager, &mut data, true);

    assert_eq!(data.is_zero, [x].into_iter().collect());
    assert!(data.is_positive.is_empty());
    assert!(data.equalities.is_empty());
}

#[test]
fn is_nan_under_not_records_not_nan_not_is_nan() {
    // `(not (fp.isNaN w))`, asserted positively at the top: the walk enters
    // `Not`, flips polarity to `false`, and reaches `FpIsNaN` at negative
    // polarity, which is precisely the condition that records `not_nan`.
    let mut cache = FxHashMap::default();
    let solver = FpGoal {
        assertions: &[],
        fp_constraint_cache: &mut cache,
    };
    let mut manager = TermManager::new();
    let fp_sort = manager.sorts.float_sort(11, 53);
    let w = manager.mk_var("w", fp_sort);
    let is_nan = manager.mk_fp_is_nan(w);
    let term = manager.mk_not(is_nan);

    let mut data = empty_data();
    collect(&solver, term, &manager, &mut data, true);

    assert_eq!(data.not_nan, [w].into_iter().collect());
}

#[test]
fn de_morgan_not_and_asserts_neither_conjunct() {
    // `(not (and (fp.isZero a) (fp.isZero b)))` is `(or (not ..) (not ..))`,
    // so neither conjunct's isZero fact may be recorded -- the exact trap
    // `term_walk::asserted_children` exists to avoid, applied here through
    // the walk under test rather than through `asserted_children` directly.
    let mut cache = FxHashMap::default();
    let solver = FpGoal {
        assertions: &[],
        fp_constraint_cache: &mut cache,
    };
    let mut manager = TermManager::new();
    let fp_sort = manager.sorts.float_sort(11, 53);
    let a = manager.mk_var("a", fp_sort);
    let b = manager.mk_var("b", fp_sort);
    let is_zero_a = manager.mk_fp_is_zero(a);
    let is_zero_b = manager.mk_fp_is_zero(b);
    let and_term = manager.mk_and(vec![is_zero_a, is_zero_b]);
    let term = manager.mk_not(and_term);

    let mut data = empty_data();
    collect(&solver, term, &manager, &mut data, true);

    assert!(
        data.is_zero.is_empty(),
        "neither conjunct of a negated `and` is unconditionally asserted"
    );
}

#[test]
fn and_at_positive_polarity_asserts_every_conjunct() {
    // Control for the De Morgan test above: a *positive* `and` does hand out
    // both conjuncts.
    let mut cache = FxHashMap::default();
    let solver = FpGoal {
        assertions: &[],
        fp_constraint_cache: &mut cache,
    };
    let mut manager = TermManager::new();
    let fp_sort = manager.sorts.float_sort(11, 53);
    let a = manager.mk_var("a", fp_sort);
    let b = manager.mk_var("b", fp_sort);
    let is_zero_a = manager.mk_fp_is_zero(a);
    let is_zero_b = manager.mk_fp_is_zero(b);
    let term = manager.mk_and(vec![is_zero_a, is_zero_b]);

    let mut data = empty_data();
    collect(&solver, term, &manager, &mut data, true);

    assert_eq!(data.is_zero, [a, b].into_iter().collect());
}

#[test]
fn or_disjunct_predicate_is_not_asserted_but_conversion_is_still_discovered() {
    // `(or (fp.isZero p) (fp.to_fp ... real_to_fp(v)))`: `p` must NOT be
    // recorded as `is_zero` (a disjunct is conditional), but the FP/Real
    // conversion chain sitting in the *other* disjunct must still be found --
    // that discovery-only tracking is exactly what `Recurse` mode (the old
    // `collect_fp_constraints_extended_recurse`) is for, and `Or` is the one
    // arm in `Extended` mode that hands its children to `Recurse` instead of
    // continuing in `Extended` mode.
    let mut cache = FxHashMap::default();
    let solver = FpGoal {
        assertions: &[],
        fp_constraint_cache: &mut cache,
    };
    let mut manager = TermManager::new();
    let fp_sort = manager.sorts.float_sort(11, 53);
    let p = manager.mk_var("p", fp_sort);
    let is_zero_p = manager.mk_fp_is_zero(p);

    let real_val = manager.mk_real(Rational64::from_integer(7));
    let real_to_fp = manager.mk_real_to_fp(RoundingMode::RNE, real_val, 11, 53);
    let conv = manager.mk_fp_to_fp(RoundingMode::RNE, real_to_fp, 11, 53);

    let term = manager.mk_or(vec![is_zero_p, conv]);

    let mut data = empty_data();
    collect(&solver, term, &manager, &mut data, true);

    assert!(
        data.is_zero.is_empty(),
        "a disjunct's predicate must not be recorded as unconditionally asserted"
    );
    assert!(
        data.conversions.contains(&(real_to_fp, 11, 53, conv)),
        "the conversion chain nested in the other disjunct must still be discovered"
    );
}

#[test]
fn equality_with_fp_add_records_equality_and_operation_result() {
    // `(= lhs (fp.add RNE x y))`, positive: records the equality itself, and
    // -- because `lhs` is now known equal to an `FpAdd` term -- the addition
    // operands/result and the `(x, y, rm) -> lhs` rounding-result mapping
    // Check 5 (`check_fp_constraints`) depends on.
    let mut cache = FxHashMap::default();
    let solver = FpGoal {
        assertions: &[],
        fp_constraint_cache: &mut cache,
    };
    let mut manager = TermManager::new();
    let fp_sort = manager.sorts.float_sort(11, 53);

    // Built before `x`/`y`/`add_term` so it gets the smaller TermId, keeping
    // `mk_eq`'s canonicalization predictable: `Eq(lhs, add_term)` unchanged.
    let lhs = manager.mk_var("lhs", fp_sort);
    let x = manager.mk_var("x", fp_sort);
    let y = manager.mk_var("y", fp_sort);
    let add_term = manager.mk_fp_add(RoundingMode::RNE, x, y);
    let term = manager.mk_eq(lhs, add_term);

    let mut data = empty_data();
    collect(&solver, term, &manager, &mut data, true);

    assert_eq!(data.equalities, vec![(lhs, add_term)]);
    assert_eq!(
        data.additions,
        vec![(lhs, x, y, lhs, RoundingMode::RNE)],
        "the FpAdd result must be recorded against `lhs`, the other side of the equality"
    );
    assert_eq!(
        data.rounding_add_results.get(&(x, y, RoundingMode::RNE)),
        Some(&lhs)
    );
}

// ========  ========
// Deep structure: built iteratively, exercised on a 128 KiB stack.
//
// Each `(STACK_SIZE, DEPTH)` pair below was scaled down from (1 MiB, 100 000)
// by a factor of 8 on both sides.  What the tests pin is the ~10 bytes of
// stack available per nesting level – no native frame fits in that, so a
// recursive collector still dies – not the absolute depth, and the smaller
// pair costs a 64th of the construction work.  Never raise one alone.
// ========  ========

/// `fp.to_fp(fp.to_fp(...fp.to_fp(fp.real_to_fp(v))...))`, `depth` levels of
/// `FpToFp` deep, built with a plain iterative loop -- never a recursive
/// helper, which would overflow before the walk under test even ran.
///
/// `TermManager::mk_fp_to_fp` performs no simplification (unlike `mk_not` or
/// `mk_and`, which fold/flatten and so cannot be used to build genuine deep
/// *nesting*): each level's argument is the unique previous level's `TermId`,
/// so hash-consing cannot collapse the chain.
fn build_fp_to_fp_chain(manager: &mut TermManager, depth: usize) -> TermId {
    let real_val = manager.mk_real(Rational64::from_integer(1));
    let mut term = manager.mk_real_to_fp(RoundingMode::RNE, real_val, 11, 53);
    for _ in 0..depth {
        term = manager.mk_fp_to_fp(RoundingMode::RNE, term, 11, 53);
    }
    term
}

/// The point of the whole exercise: an embedder calling Nixie from a worker
/// thread with a conventional ~1 MiB stack must get a normal return, not a
/// process abort.  The pinned stack here is an eighth of that, paired with an
/// eighth of the depth, which pins the same bytes-per-frame ratio.
///
/// A Rust stack overflow is not a panic -- it is a fatal runtime abort that
/// `catch_unwind` cannot intercept -- so the only way to assert on it is to
/// run on a thread whose stack size is pinned small and observe that the
/// thread returns at all. Asserting the exact conversion count additionally
/// rules out a silently truncated walk, which for this collector would mean
/// a missed conflict (a false `Sat`), not merely a missed optimization.
#[test]
fn fp_to_fp_conversion_chain_survives_a_small_stack() {
    const STACK_SIZE: usize = 1 << 17; // 128 KiB
    const DEPTH: usize = 12_500;

    let handle = std::thread::Builder::new()
        .stack_size(STACK_SIZE)
        .spawn(|| {
            let mut cache = FxHashMap::default();
            let solver = FpGoal {
                assertions: &[],
                fp_constraint_cache: &mut cache,
            };
            let mut manager = TermManager::new();
            let deepest = build_fp_to_fp_chain(&mut manager, DEPTH);

            let mut data = empty_data();
            collect(&solver, deepest, &manager, &mut data, true);

            assert_eq!(
                data.conversions.len(),
                DEPTH,
                "one `fp.to_fp` conversion entry per level of a {DEPTH}-deep chain"
            );
            assert_eq!(
                data.real_to_fp_conversions.len(),
                1,
                "exactly one `real_to_fp` entry at the bottom of the chain"
            );
            assert_eq!(
                data.literals.len(),
                1,
                "the literal at the bottom of the chain must still be extracted"
            );
        })
        .expect("spawning a 128 KiB-stack thread should succeed");

    handle
        .join()
        .expect("the FP-conversion walk must return on a 128 KiB stack instead of overflowing it");
}

// ========  ========
// Precision-loss conversion chain checks (`check_fp_constraints`, Check 4).
// ========  ========

#[test]
fn precision_loss_fp_to_fp_chain_equated_with_direct_f64_is_conflict() {
    let mut manager = TermManager::new();
    let f32_sort = manager.sorts.float_sort(8, 24);
    let f64_sort = manager.sorts.float_sort(11, 53);

    // 1/3 loses precision when rounded through binary32 vs binary64.
    let one_third = manager.mk_real(Rational64::new(1, 3));
    let x32 = manager.mk_var("x32", f32_sort);
    let x64_indirect = manager.mk_var("x64_indirect", f64_sort);
    let x64_direct = manager.mk_var("x64_direct", f64_sort);

    let to_f32 = manager.mk_real_to_fp(RoundingMode::RNE, one_third, 8, 24);
    let widen = manager.mk_fp_to_fp(RoundingMode::RNE, x32, 11, 53);
    let to_f64 = manager.mk_real_to_fp(RoundingMode::RNE, one_third, 11, 53);

    let assertions = vec![
        manager.mk_eq(x32, to_f32),
        manager.mk_eq(x64_indirect, widen),
        manager.mk_eq(x64_direct, to_f64),
        manager.mk_eq(x64_indirect, x64_direct),
    ];

    let mut cache = FxHashMap::default();
    let mut goal = FpGoal {
        assertions: &assertions,
        fp_constraint_cache: &mut cache,
    };
    assert!(
        goal.check_fp_constraints(&manager),
        "equating binary32-widened 1/3 with direct binary64 1/3 must be a conflict"
    );
}

#[test]
fn exact_value_fp_to_fp_chain_equated_with_direct_f64_is_not_conflict() {
    let mut manager = TermManager::new();
    let f32_sort = manager.sorts.float_sort(8, 24);
    let f64_sort = manager.sorts.float_sort(11, 53);

    // 1/2 is exact in both binary32 and binary64.
    let half = manager.mk_real(Rational64::new(1, 2));
    let x32 = manager.mk_var("x32", f32_sort);
    let x64_indirect = manager.mk_var("x64_indirect", f64_sort);
    let x64_direct = manager.mk_var("x64_direct", f64_sort);

    let to_f32 = manager.mk_real_to_fp(RoundingMode::RNE, half, 8, 24);
    let widen = manager.mk_fp_to_fp(RoundingMode::RNE, x32, 11, 53);
    let to_f64 = manager.mk_real_to_fp(RoundingMode::RNE, half, 11, 53);

    let assertions = vec![
        manager.mk_eq(x32, to_f32),
        manager.mk_eq(x64_indirect, widen),
        manager.mk_eq(x64_direct, to_f64),
        manager.mk_eq(x64_indirect, x64_direct),
    ];

    let mut cache = FxHashMap::default();
    let mut goal = FpGoal {
        assertions: &assertions,
        fp_constraint_cache: &mut cache,
    };
    assert!(
        !goal.check_fp_constraints(&manager),
        "exact binary32 value 1/2 must not trigger a precision-loss conflict"
    );
}

#[test]
fn precision_loss_transitive_equality_chain_is_conflict() {
    let mut manager = TermManager::new();
    let f32_sort = manager.sorts.float_sort(8, 24);
    let f64_sort = manager.sorts.float_sort(11, 53);

    let one_tenth = manager.mk_real(Rational64::new(1, 10));
    let x32 = manager.mk_var("x32", f32_sort);
    let x64_a = manager.mk_var("x64_a", f64_sort);
    let x64_mid = manager.mk_var("x64_mid", f64_sort);
    let x64_b = manager.mk_var("x64_b", f64_sort);

    let to_f32 = manager.mk_real_to_fp(RoundingMode::RNE, one_tenth, 8, 24);
    let widen = manager.mk_fp_to_fp(RoundingMode::RNE, x32, 11, 53);
    let to_f64 = manager.mk_real_to_fp(RoundingMode::RNE, one_tenth, 11, 53);

    let assertions = vec![
        manager.mk_eq(x32, to_f32),
        manager.mk_eq(x64_a, widen),
        manager.mk_eq(x64_b, to_f64),
        manager.mk_eq(x64_a, x64_mid),
        manager.mk_eq(x64_mid, x64_b),
    ];

    let mut cache = FxHashMap::default();
    let mut goal = FpGoal {
        assertions: &assertions,
        fp_constraint_cache: &mut cache,
    };
    assert!(
        goal.check_fp_constraints(&manager),
        "transitively equated lossy and lossless conversions must be detected"
    );
}
