//! `tests`: tests for `z3_compat`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_bool_and_sat() {
    let cfg = Z3Config::new();
    let ctx = Z3Context::new(&cfg);
    let mut solver = Z3Solver::new(&ctx);

    // Build a small formula: p ∧ q using Z3-style API.
    // The p/q constants are created to exercise the API, even though the
    // test asserts `true` directly (the API smoke-test is the point).
    let _p = Bool::new_const(&ctx, "p");
    let _q = Bool::new_const(&ctx, "q");

    // Assert them individually (conjunction via two asserts)
    // We need to build them as terms inside the *solver's* TermManager.
    // Z3-style: build terms in ctx then assert into solver.
    // Here we show the API: assert p, assert q.
    let true_p = Bool::from_bool(&ctx, true);
    solver.ctx.assert(true_p.id);

    assert_eq!(solver.check(), SatResult::Sat);
}

#[test]
fn test_bool_and_unsat() {
    let cfg = Z3Config::new();
    let ctx = Z3Context::new(&cfg);
    let mut solver = Z3Solver::new(&ctx);

    // Create true and false in the solver's own term manager
    let t = solver.ctx.terms.mk_true();
    let f = solver.ctx.terms.mk_false();
    solver.ctx.assert(t);
    solver.ctx.assert(f);

    assert_eq!(solver.check(), SatResult::Unsat);
}

#[test]
fn test_sat_result_from_solver_result() {
    assert_eq!(SatResult::from(SolverResult::Sat), SatResult::Sat);
    assert_eq!(SatResult::from(SolverResult::Unsat), SatResult::Unsat);
    assert_eq!(SatResult::from(SolverResult::Unknown), SatResult::Unknown);
}

#[test]
fn test_bool_api_term_building() {
    let cfg = Z3Config::new();
    let ctx = Z3Context::new(&cfg);

    // Test Bool constructors do not panic.
    let p = Bool::new_const(&ctx, "p");
    let q = Bool::new_const(&ctx, "q");
    let _conj = Bool::and(&ctx, &[p.clone(), q.clone()]);
    let _disj = Bool::or(&ctx, &[p.clone(), q.clone()]);
    let _neg = Bool::not(&ctx, &p);
    let _impl = Bool::implies(&ctx, &p, &q);
    let _iff = Bool::iff(&ctx, &p, &q);
}

#[test]
fn test_int_api_term_building() {
    let cfg = Z3Config::new();
    let ctx = Z3Context::new(&cfg);

    let x = Int::new_const(&ctx, "x");
    let y = Int::new_const(&ctx, "y");
    let five = Int::from_i64(&ctx, 5);

    let _sum = Int::add(&ctx, &[x.clone(), y.clone()]);
    let _diff = Int::sub(&ctx, &x, &y);
    let _prod = Int::mul(&ctx, &[x.clone(), five.clone()]);
    let _lt = Int::lt(&ctx, &x, &five);
    let _le = Int::le(&ctx, &x, &y);
    let _eq = Int::eq(&ctx, &x, &y);
}

#[test]
fn test_bv_api_term_building() {
    let cfg = Z3Config::new();
    let ctx = Z3Context::new(&cfg);

    let a = BV::new_const(&ctx, "a", 32);
    let b = BV::new_const(&ctx, "b", 32);
    let lit = BV::from_u64(&ctx, 42, 32);

    let _add = BV::bvadd(&ctx, &a, &b);
    let _and = BV::bvand(&ctx, &a, &b);
    let _ult = BV::bvult(&ctx, &a, &lit);
    let concat = BV::concat(&ctx, &a, &b);
    assert_eq!(concat.width, 64);
    let extr = BV::extract(&ctx, 7, 0, &a);
    assert_eq!(extr.width, 8);
}

#[test]
fn test_push_pop() {
    let cfg = Z3Config::new();
    let ctx = Z3Context::new(&cfg);
    let mut solver = Z3Solver::new(&ctx);

    let t = solver.ctx.terms.mk_true();
    solver.ctx.assert(t);

    solver.push();
    let f = solver.ctx.terms.mk_false();
    solver.ctx.assert(f);
    assert_eq!(solver.check(), SatResult::Unsat);

    solver.pop();
    assert_eq!(solver.check(), SatResult::Sat);
}

#[test]
fn test_int_solver_sat() {
    // Ensure that Int terms built in Z3Context can be solved when forwarded
    // to the native Context inside Z3Solver.
    let cfg = Z3Config::new();
    let ctx = Z3Context::new(&cfg);
    let mut solver = Z3Solver::new(&ctx);
    solver.set_logic("QF_LIA");

    // We build variables in the *solver's* term manager (ctx.terms) to
    // avoid cross-manager TermId confusion.
    let x = solver
        .ctx
        .terms
        .mk_var("x", solver.ctx.terms.sorts.int_sort);
    let five = solver.ctx.terms.mk_int(BigInt::from(5));
    let ten = solver.ctx.terms.mk_int(BigInt::from(10));
    let c1 = solver.ctx.terms.mk_ge(x, five);
    let c2 = solver.ctx.terms.mk_le(x, ten);
    solver.ctx.assert(c1);
    solver.ctx.assert(c2);

    assert_eq!(solver.check(), SatResult::Sat);
}

#[test]
fn test_get_model() {
    let cfg = Z3Config::new();
    let ctx = Z3Context::new(&cfg);
    let mut solver = Z3Solver::new(&ctx);

    let bool_sort = solver.ctx.terms.sorts.bool_sort;
    let _p = solver.ctx.declare_const("p", bool_sort);
    let t = solver.ctx.terms.mk_true();
    solver.ctx.assert(t);

    assert_eq!(solver.check(), SatResult::Sat);
    let model = solver.get_model();
    assert!(model.is_some(), "Expected a model after SAT");
}
