//! `tests`: tests for `check_nlsat`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_is_perfect_square() {
    assert!(is_perfect_square(0));
    assert!(is_perfect_square(1));
    assert!(is_perfect_square(4));
    assert!(is_perfect_square(9));
    assert!(is_perfect_square(16));
    assert!(is_perfect_square(25));
    assert!(!is_perfect_square(2));
    assert!(!is_perfect_square(3));
    assert!(!is_perfect_square(5));
    assert!(!is_perfect_square(6));
    assert!(!is_perfect_square(7));
    assert!(!is_perfect_square(8));
}

#[test]
fn linear_wraparound_skips_nia_until_a_nonlinear_assertion_is_in_scope() {
    let mut manager = TermManager::new();
    let mut solver = Solver::new();
    solver.set_logic("QF_ANIA");
    let x = manager.mk_var("x", manager.sorts.int_sort);
    let y = manager.mk_var("y", manager.sorts.int_sort);
    let scale = manager.mk_int(-3);
    let modulus = manager.mk_int(4_294_967_296_i64);
    let scaled = manager.mk_mul([scale, x]);
    let quotient = manager.mk_div(scaled, scale);
    let wrapped = manager.mk_mod(quotient, modulus);
    let assertion = manager.mk_eq(wrapped, y);
    solver.assert(assertion, &mut manager);
    assert_eq!(solver.nl_backend(&manager), None);

    let product = manager.mk_mul([scale, x, y]);
    for term in [
        manager.mk_mod(product, modulus),
        manager.mk_div(x, y),
        manager.mk_mod(x, y),
    ] {
        solver.push();
        let assertion = manager.mk_eq(term, scale);
        solver.assert(assertion, &mut manager);
        assert_eq!(solver.nl_backend(&manager), Some(NlBackend::Nia));
        solver.pop();
        assert_eq!(solver.nl_backend(&manager), None);
    }
}

#[test]
fn real_division_keeps_the_polynomial_backend_when_it_cannot_be_linearized() {
    let mut manager = TermManager::new();
    let x = manager.mk_var("x", manager.sorts.real_sort);
    let y = manager.mk_var("y", manager.sorts.real_sort);
    let two = manager.mk_real(Rational64::from_integer(2));
    let mut solver = Solver::new();
    solver.set_logic("QF_NRA");
    let half = manager.mk_rdiv(x, two);
    let assertion = manager.mk_eq(half, y);
    solver.assert(assertion, &mut manager);
    assert_eq!(solver.nl_backend(&manager), None);

    let zero = manager.mk_real(Rational64::zero());
    for divisor in [y, zero] {
        solver.push();
        let quotient = manager.mk_rdiv(x, divisor);
        let assertion = manager.mk_eq(quotient, two);
        solver.assert(assertion, &mut manager);
        assert_eq!(solver.nl_backend(&manager), Some(NlBackend::Nra));
        solver.pop();
    }
}

#[test]
fn constant_modulus_on_an_array_read_keeps_nonzero_quotients_available() {
    for logic in ["QF_ANIA", "QF_AUFLIA"] {
        let mut manager = TermManager::new();
        let int = manager.sorts.int_sort;
        let array = manager.sorts.array(int, int);
        let a = manager.mk_var("a", array);
        let zero = manager.mk_int(0);
        let read = manager.mk_select(a, zero);
        let value = manager.mk_int(513);
        let modulus = manager.mk_int(256);
        let remainder = manager.mk_mod(read, modulus);
        let one = manager.mk_int(1);
        let mut solver = Solver::new();
        solver.set_logic(logic);
        solver.assert(manager.mk_eq(read, value), &mut manager);
        solver.assert(manager.mk_eq(remainder, one), &mut manager);
        assert_eq!(solver.nl_backend(&manager), None);
        assert_eq!(solver.arith_enc.arith_purify.proxy_of(read), None);
        assert_eq!(solver.check(&mut manager), SolverResult::Sat, "{logic}");
        assert!(!solver.arith_enc.nl_dispatch_answered);
        solver.assert(manager.mk_eq(remainder, zero), &mut manager);
        assert_eq!(solver.check(&mut manager), SolverResult::Unsat, "{logic}");
    }
}

#[test]
fn nonlinear_scope_uses_array_bounds_asserted_before_the_product() {
    let mut ctx = crate::Context::new();
    let results = ctx
        .execute_script(
            "(set-logic QF_ANIA)
             (declare-const a (Array Int Int))
             (declare-const b (Array Int Int))
             (declare-const i Int)
             (assert (>= (select a i) 3))
             (assert (>= (select b i) 3))
             (check-sat)
             (push 1)
             (assert (= (* (select a i) (select b i)) 35))
             (check-sat)
             (pop 1)
             (assert (= (select a i) 4))
             (check-sat)",
        )
        .expect("valid incremental array arithmetic");
    assert_eq!(results, ["sat", "sat", "sat"]);
}
