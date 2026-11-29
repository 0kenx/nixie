//! `tests`: tests for `interpretation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use num_bigint::BigInt;

#[test]
fn proposed_scalars_are_exact_and_never_read_the_tableau() {
    let mut tm = TermManager::new();
    let x = tm.mk_var("x", tm.sorts.int_sort);
    let five = tm.mk_int(5);
    let eq = tm.mk_eq(x, five);
    let lt = tm.mk_lt(x, five);
    let mut model = Model::new();
    model.set(x, five);
    let solver = Solver::new();
    assert_eq!(
        solver.eval_in_model_outcome(eq, &model, &tm, 0),
        EvalOutcome::UNDETERMINED
    );
    assert_eq!(
        solver.eval_under_interpretation(eq, &model, &tm),
        EvalOutcome::boolean(true)
    );
    assert_eq!(
        solver.eval_under_interpretation(lt, &model, &tm),
        EvalOutcome::boolean(false)
    );
    assert_eq!(
        solver.eval_under_interpretation(x, &Model::new(), &tm),
        EvalOutcome::UNDETERMINED
    );
}

#[test]
fn structural_select_does_not_change_the_axiom_reading() {
    let mut tm = TermManager::new();
    let int = tm.sorts.int_sort;
    let sort = tm.sorts.array(int, int);
    let big = tm.mk_int(BigInt::from(1) << 129usize);
    let one = tm.mk_int(1);
    let forty_two = tm.mk_int(42);
    let array = tm.mk_apply(nixie_core::reserved::CONST_ARRAY_FUNC, [big], sort);
    let stored = tm.mk_store(array, one, one);
    let read = tm.intern_term(TermKind::Select(stored, one), int);
    let zero = tm.mk_int(0);
    let miss = tm.intern_term(TermKind::Select(stored, zero), int);
    let mut model = Model::new();
    model.set(read, forty_two);
    let solver = Solver::new();
    assert_eq!(
        solver.eval_in_model_outcome(read, &model, &tm, 0),
        EvalOutcome::number(Rational64::from_integer(42))
    );
    assert_eq!(
        solver.eval_under_interpretation(read, &model, &tm),
        EvalOutcome::number(Rational64::from_integer(1))
    );
    assert_eq!(
        solver.eval_under_interpretation(miss, &model, &tm),
        parse_value_term(big, &tm)
    );
}

#[test]
fn compound_defaults_and_real_division_are_exact() {
    let mut tm = TermManager::new();
    let real = tm.sorts.real_sort;
    let int = tm.sorts.int_sort;
    let two = tm.mk_real(Rational64::from_integer(2));
    let three = tm.mk_real(Rational64::from_integer(3));
    let fraction = tm.intern_term(TermKind::Div(two, three), real);
    let sort = tm.sorts.array(int, real);
    let array = tm.mk_apply(nixie_core::reserved::CONST_ARRAY_FUNC, [fraction], sort);
    let unpinned = tm.mk_var("i", int);
    let read = tm.intern_term(TermKind::Select(array, unpinned), real);
    let value = Solver::new().eval_under_interpretation(read, &Model::new(), &tm);
    let EvalOutcome::Value(value) = value else {
        panic!("closed default must evaluate");
    };
    assert_eq!(
        value.to_big(),
        Some(num_rational::BigRational::new(2.into(), 3.into()))
    );
    let zero = tm.mk_real(Rational64::from_integer(0));
    let div_zero = tm.intern_term(TermKind::Div(two, zero), real);
    assert_eq!(
        Solver::new().eval_under_interpretation(div_zero, &Model::new(), &tm),
        EvalOutcome::UNDETERMINED
    );
}

#[test]
fn alias_chains_and_cycles_use_the_heap_in_both_readings() {
    std::thread::Builder::new()
        .stack_size(1024 * 1024)
        .spawn(|| {
            let mut tm = TermManager::new();
            let mut model = Model::new();
            let mut previous = tm.mk_int(7);
            for index in 0..20_000 {
                let var = tm.mk_var(&format!("alias{index}"), tm.sorts.int_sort);
                model.set(var, previous);
                previous = var;
            }
            let solver = Solver::new();
            solver.certify.eq_collision_verifies.set(true);
            assert_eq!(
                solver.eval_under_interpretation(previous, &model, &tm),
                EvalOutcome::UNDETERMINED
            );
            assert_eq!(
                solver.eval_in_model_outcome(previous, &model, &tm, 0),
                EvalOutcome::UNDETERMINED
            );
            model.set(previous, previous);
            assert_eq!(
                solver.eval_under_interpretation(previous, &model, &tm),
                EvalOutcome::UNDETERMINED
            );
            assert_eq!(
                solver.eval_in_model_outcome(previous, &model, &tm, 0),
                EvalOutcome::UNDETERMINED
            );
        })
        .expect("test worker")
        .join()
        .expect("heap walk must not overflow");
}

#[test]
fn proposed_scalar_values_must_match_their_sort() {
    let mut tm = TermManager::new();
    let bv8 = tm.sorts.bitvec(8);
    let x = tm.mk_var("x", bv8);
    let bad = tm.mk_bitvec(15u8, 4);
    let mut model = Model::new();
    model.set(x, bad);
    assert_eq!(
        Solver::new().eval_under_interpretation(x, &model, &tm),
        EvalOutcome::UNDETERMINED
    );
    let int = tm.mk_var("n", tm.sorts.int_sort);
    let half = tm.mk_real(Rational64::new(1, 2));
    model.set(int, half);
    assert_eq!(
        Solver::new().eval_under_interpretation(int, &model, &tm),
        EvalOutcome::UNDETERMINED
    );
}
