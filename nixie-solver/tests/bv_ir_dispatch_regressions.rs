//! The IR mode of the blast (`Knobs::bv_ir`, `NIXIE_BV_IR=1`) under the eager
//! QF_BV dispatch (`SolverConfig::bv_dispatch_unified = Some(false)`).
//!
//! Issue #173: the pair answered `unsat` on satisfiable goals
//! (`QF_BV/20221012-MCMPC/millionaires/…`, `QF_BV/sage/app1/bench_66`).  The
//! assert-time blast put the assertion's circuits into the embedded
//! bit-vector instance with their IR definitions deferred; the dispatch then
//! rebuilt that instance from variable 0 and blasted the *preprocessed*
//! assertion.  The deferred definitions – a map from variable to IR node –
//! survived the rebuild, so each one attached to whichever bit the second
//! blast gave its index.  Where the preprocessor had rewritten the term the
//! second blast allocated in a different order, and a free bit of `x` read
//! as a comparison over `x`.
//!
//! Each knob alone was unaffected: without the IR nothing is deferred, and on
//! the unified route a build window materializes its definitions before it
//! closes.  The unit test beside the fix
//! (`reset_drops_the_ir_definitions_of_the_var_space_it_discards` in
//! `nixie-theories`) pins the mechanism; these pin the verdicts.

use nixie_core::ast::{TermId, TermManager};
use nixie_solver::{Solver, SolverConfig, SolverResult};

/// A solver on the eager dispatch with the IR blast on.
fn ir_eager_solver() -> Solver {
    let mut config = SolverConfig {
        bv_dispatch_unified: Some(false),
        ..SolverConfig::default()
    };
    config.theory_knobs.bv_ir = true;
    Solver::with_config(config)
}

/// `(= #b1 (ite cond #b1 #b0))` – the shape MCMPC writes for every Boolean.
fn as_bit_is_one(cond: TermId, tm: &mut TermManager) -> TermId {
    let one = tm.mk_bitvec(1, 1);
    let zero = tm.mk_bitvec(0, 1);
    let ite = tm.mk_ite(cond, one, zero);
    tm.mk_eq(one, ite)
}

/// The reduction of `millionaires.t1.i28.d8701927` by delta debugging: one
/// assertion, `x <u c` written as `(not (bvule c x))` under an `ite`.
#[test]
fn a_negated_constant_bound_under_an_ite_is_sat() {
    for &(width, bound) in &[(32u32, 149_390_748u64), (8, 5)] {
        let mut tm = TermManager::new();
        let sort = tm.sorts.bitvec(width);
        let x = tm.mk_var("x", sort);
        let c = tm.mk_bitvec(bound, width);
        let ule = tm.mk_bv_ule(c, x);
        let cond = tm.mk_not(ule);
        let goal = as_bit_is_one(cond, &mut tm);

        let mut solver = ir_eager_solver();
        solver.assert(goal, &mut tm);
        assert_eq!(
            solver.check(&mut tm),
            SolverResult::Sat,
            "x <u {bound} at width {width} has {bound} models"
        );
    }
}

/// The same goal with its bound made empty is still refuted: the fix drops
/// stale definitions, not live ones.
#[test]
fn an_empty_constant_bound_under_an_ite_is_unsat() {
    let mut tm = TermManager::new();
    let sort = tm.sorts.bitvec(8);
    let x = tm.mk_var("x", sort);
    let five = tm.mk_bitvec(5u64, 8);
    let six = tm.mk_bitvec(6u64, 8);
    // x <u 5 and 6 <=u x.
    let below = {
        let ule = tm.mk_bv_ule(five, x);
        let cond = tm.mk_not(ule);
        as_bit_is_one(cond, &mut tm)
    };
    let above = {
        let cond = tm.mk_bv_ule(six, x);
        as_bit_is_one(cond, &mut tm)
    };

    let mut solver = ir_eager_solver();
    solver.assert(below, &mut tm);
    solver.assert(above, &mut tm);
    assert_eq!(solver.check(&mut tm), SolverResult::Unsat);
}
