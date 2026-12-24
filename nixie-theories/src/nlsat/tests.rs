//! `tests`: tests for `nlsat`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use nixie_core::ast::TermManager;

fn rat(n: i64) -> BigRational {
    BigRational::from_integer(n.into())
}

#[test]
fn verified_nira_witness_preserves_fractions_and_boolean_definitions() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let y = m.mk_var("y", m.sorts.real_sort);
    let b = m.mk_var("b", m.sorts.bool_sort);
    let one = m.mk_real(num_rational::Rational64::from_integer(1));
    let two = m.mk_real(num_rational::Rational64::from_integer(2));
    let lower = m.mk_gt(y, one);
    let upper = m.mk_lt(y, two);
    let definition = m.mk_eq(b, lower);
    let fraction = BigRational::new(3.into(), 2.into());
    let candidate = HashMap::from([(x, rat(2)), (y, fraction.clone())]);
    let ModelCheck::Verified(NlDispatchResult::Sat(verified)) =
        verify_nl_model(&candidate, &[], &[lower, upper, definition], &mut m)
    else {
        panic!("exact witness must verify");
    };
    assert_eq!(verified.assignments.get(&y), Some(&fraction));
    assert_eq!(verified.assignments.get(&x), Some(&rat(2)));
    assert_eq!(verified.truths.get(&b), Some(&true));
    for bad in [x, b, TermId::new(u32::MAX)] {
        let candidate = HashMap::from([(bad, fraction.clone())]);
        assert!(matches!(
            verify_nl_model(&candidate, &[], &[], &mut m),
            ModelCheck::Refuted
        ));
    }
}

#[test]
fn nonlinear_read_augmentation_uses_only_asserted_equalities() {
    let mut m = TermManager::new();
    let sort = m.sorts.array(m.sorts.int_sort, m.sorts.int_sort);
    let array = m.mk_var("a", sort);
    let x = m.mk_var("x", m.sorts.int_sort);
    let zero = m.mk_int(0);
    let read = m.mk_select(array, zero);
    let equality = m.mk_eq(x, read);
    let negated = m.mk_not(equality);
    let b = m.mk_var("b", m.sorts.bool_sort);
    let choice = m.mk_or([equality, b]);
    for assertion in [negated, choice] {
        let mut env = HashMap::from([(x, BigInt::from(1))]);
        augment_select_values(&mut env, &[assertion], &m);
        assert!(!env.contains_key(&read));
    }
    let mut env = HashMap::from([(x, BigInt::from(1))]);
    augment_select_values(&mut env, &[equality], &m);
    assert_eq!(env.get(&read), Some(&BigInt::from(1)));
}

// ======== Theory trait tests ========

#[test]
fn test_nlsat_theory_new() {
    let theory_nia = NlsatTheory::new(true);
    assert_eq!(theory_nia.id(), TheoryId::NIA);
    assert_eq!(theory_nia.name(), "NIA");
    assert!(theory_nia.is_integer);

    let theory_nra = NlsatTheory::new(false);
    assert_eq!(theory_nra.id(), TheoryId::NRA);
    assert_eq!(theory_nra.name(), "NRA");
    assert!(!theory_nra.is_integer);
}

#[test]
fn test_nlsat_theory_push_pop() {
    let mut theory = NlsatTheory::new(false);
    assert_eq!(theory.context_stack.len(), 0);
    theory.push();
    assert_eq!(theory.context_stack.len(), 1);
    theory.push();
    assert_eq!(theory.context_stack.len(), 2);
    theory.pop();
    assert_eq!(theory.context_stack.len(), 1);
    theory.pop();
    assert_eq!(theory.context_stack.len(), 0);
}

#[test]
fn test_nlsat_theory_reset() {
    let mut theory = NlsatTheory::new(false);
    let term = TermId::new(1);
    let _ = theory.assert_true(term);
    assert!(!theory.asserted_terms.is_empty());
    theory.reset();
    assert!(theory.asserted_terms.is_empty());
    assert!(theory.context_stack.is_empty());
}

#[test]
fn test_nlsat_theory_can_handle() {
    let theory = NlsatTheory::new(false);
    assert!(theory.can_handle(TermId::new(1)));
}

#[test]
fn test_nlsat_theory_check_placeholder() {
    let mut theory = NlsatTheory::new(false);
    let result = theory.check().expect("check should succeed");
    assert!(matches!(result, TheoryResult::Sat));
}

// ======== Translator unit tests ========

#[test]
fn test_translator_constant() {
    let mut manager = TermManager::new();
    let five = manager.mk_int(5);
    let mut nia = NiaSolver::new();
    let mut t = TermPolyTranslator::new(&manager, &mut nia, true);
    let poly = t.translate(five).expect("constant should translate");
    assert!(poly.is_constant());
    assert_eq!(poly.constant_value(), rat(5));
}

#[test]
fn test_translator_variable() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let mut nia = NiaSolver::new();
    let mut t = TermPolyTranslator::new(&manager, &mut nia, true);
    let poly = t.translate(x).expect("variable should translate");
    assert!(poly.is_linear());
    assert_eq!(poly.num_terms(), 1);
}

#[test]
fn test_translator_add() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let sum = manager.mk_add(vec![x, y]);
    let mut nia = NiaSolver::new();
    let mut t = TermPolyTranslator::new(&manager, &mut nia, true);
    let poly = t.translate(sum).expect("add should translate");
    assert_eq!(poly.num_terms(), 2);
}

#[test]
fn test_translator_mul_vars() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let product = manager.mk_mul(vec![x, y]);
    let mut nia = NiaSolver::new();
    let mut t = TermPolyTranslator::new(&manager, &mut nia, true);
    let poly = t.translate(product).expect("mul should translate");
    // x * y is a single monomial of degree 2
    assert_eq!(poly.num_terms(), 1);
    assert_eq!(poly.total_degree(), 2);
}

#[test]
fn test_translator_square() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let square = manager.mk_mul(vec![x, x]);
    let mut nia = NiaSolver::new();
    let mut t = TermPolyTranslator::new(&manager, &mut nia, true);
    let poly = t.translate(square).expect("x*x should translate");
    // x^2 – single term, degree 2
    assert_eq!(poly.num_terms(), 1);
    assert_eq!(poly.total_degree(), 2);
}

#[test]
fn test_translator_neg() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let neg_x = manager.mk_neg(x);
    let mut nia = NiaSolver::new();
    let mut t = TermPolyTranslator::new(&manager, &mut nia, true);
    let poly = t.translate(neg_x).expect("neg should translate");
    assert_eq!(poly.num_terms(), 1);
    assert_eq!(poly.leading_coeff(), rat(-1));
}

#[test]
fn test_translator_sub() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let two = manager.mk_int(2);
    let x_minus_2 = manager.mk_sub(x, two);
    let mut nia = NiaSolver::new();
    let mut t = TermPolyTranslator::new(&manager, &mut nia, true);
    let poly = t.translate(x_minus_2).expect("sub should translate");
    // x - 2 → two terms: x and -2
    assert_eq!(poly.num_terms(), 2);
}

#[test]
fn test_translator_triple_product() {
    // (* x y z) – degree-3 monomial
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let z = manager.mk_var("z", int_sort);
    let triple = manager.mk_mul(vec![x, y, z]);
    let mut nia = NiaSolver::new();
    let mut t = TermPolyTranslator::new(&manager, &mut nia, true);
    let poly = t
        .translate(triple)
        .expect("triple product should translate");
    assert_eq!(poly.num_terms(), 1);
    assert_eq!(poly.total_degree(), 3);
}

#[test]
fn test_translator_factored_product() {
    // (* (+ x 1) (- y 2)) → xy - 2x + y - 2
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let one = manager.mk_int(1);
    let two = manager.mk_int(2);
    let xp1 = manager.mk_add(vec![x, one]);
    let ym2 = manager.mk_sub(y, two);
    let product = manager.mk_mul(vec![xp1, ym2]);
    let mut nia = NiaSolver::new();
    let mut t = TermPolyTranslator::new(&manager, &mut nia, true);
    let poly = t
        .translate(product)
        .expect("factored product should translate");
    // (x+1)(y-2) = xy - 2x + y - 2  → 4 terms
    assert_eq!(poly.num_terms(), 4);
    assert_eq!(poly.total_degree(), 2);
}

// ======== term_is_nonlinear tests ========

#[test]
fn test_term_is_nonlinear_square() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let square = manager.mk_mul(vec![x, x]);
    assert!(term_is_nonlinear(square, &manager));
}

#[test]
fn test_term_is_nonlinear_product_xy() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let xy = manager.mk_mul(vec![x, y]);
    assert!(term_is_nonlinear(xy, &manager));
}

#[test]
fn test_term_is_nonlinear_linear_is_false() {
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let three = manager.mk_int(3);
    let three_x = manager.mk_mul(vec![three, x]);
    assert!(!term_is_nonlinear(three_x, &manager));
}

#[test]
fn test_term_is_nonlinear_constant() {
    let mut manager = TermManager::new();
    let c = manager.mk_int(42);
    assert!(!term_is_nonlinear(c, &manager));
}

// ======== dispatch integration tests ========

#[test]
fn test_dispatch_nia_x_squared_eq_4_sat() {
    // x * x = 4 → SAT (x=2 or x=-2)
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let square = manager.mk_mul(vec![x, x]);
    let four = manager.mk_int(4);
    let eq = manager.mk_eq(square, four);
    let result = dispatch_nia_constraints(
        &[eq],
        &mut manager,
        true,
        true,
        &crate::knobs::Knobs::default(),
    );
    // SAT or Unknown (unknown means solver fell through)
    assert!(
        matches!(result, Some(NlDispatchResult::Sat(_)) | None),
        "x*x=4 should be SAT or unknown, got {:?}",
        result
    );
}

#[test]
fn test_dispatch_nia_x_squared_neg_unsat() {
    // x * x = -1 → UNSAT (no integer square is negative)
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let square = manager.mk_mul(vec![x, x]);
    let neg_one = manager.mk_int(-1);
    let eq = manager.mk_eq(square, neg_one);
    let result = dispatch_nia_constraints(
        &[eq],
        &mut manager,
        true,
        true,
        &crate::knobs::Knobs::default(),
    );
    assert!(
        matches!(result, Some(NlDispatchResult::Unsat) | None),
        "x*x=-1 should be UNSAT or unknown, got {:?}",
        result
    );
}

#[test]
fn test_dispatch_nra_x_squared_neg_unsat() {
    // x * x < 0 → UNSAT (no real square is negative)
    let mut manager = TermManager::new();
    let real_sort = manager.sorts.real_sort;
    let x = manager.mk_var("x", real_sort);
    let square = manager.mk_mul(vec![x, x]);
    let zero = manager.mk_int(0);
    let lt = manager.mk_lt(square, zero);
    let result = dispatch_nra_constraints(&[lt], &mut manager);
    assert!(
        matches!(result, Some(NlDispatchResult::Unsat) | None),
        "x*x<0 should be UNSAT or unknown, got {:?}",
        result
    );
}

// ======== Tseitin-CNF dispatch (Boolean-structured goals) ========

#[test]
fn cnf_dispatch_disjunction_sat() {
    // x >= 1, y >= 1, and (x <= 0 or y <= 0 or x*y < 1) → UNSAT: every
    // disjunct is refuted (integers: x*y >= 1), each through the or-gate.
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let one = manager.mk_int(1);
    let xy = manager.mk_mul(vec![x, y]);
    let ge_x1 = manager.mk_ge(x, one);
    let ge_y1 = manager.mk_ge(y, one);
    let not_x1 = manager.mk_not(ge_x1);
    let not_y1 = manager.mk_not(ge_y1);
    let lt1 = manager.mk_lt(xy, one);
    let disj = manager.mk_or(vec![not_x1, not_y1, lt1]);
    let assertions = vec![ge_x1, ge_y1, disj];
    let result = dispatch_nia_constraints(
        &assertions,
        &mut manager,
        true,
        true,
        &crate::knobs::Knobs::default(),
    );
    assert_eq!(
        result,
        Some(NlDispatchResult::Unsat),
        "x,y>=1 with x<=0 or y<=0 or x*y<1 is UNSAT"
    );
}

#[test]
fn cnf_dispatch_disjunction_witness_side_sat() {
    // Same shape but satisfiable: allow x >= 1, and keep the or.
    // (x*y >= 4) and (x >= 1 or y >= 1) → SAT (x=4,y=1).
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let one = manager.mk_int(1);
    let four = manager.mk_int(4);
    let xy = manager.mk_mul(vec![x, y]);
    let ge4 = manager.mk_ge(xy, four);
    let ge_x1 = manager.mk_ge(x, one);
    let ge_y1 = manager.mk_ge(y, one);
    let disj = manager.mk_or(vec![ge_x1, ge_y1]);
    let assertions = vec![ge4, disj];
    let result = dispatch_nia_constraints(
        &assertions,
        &mut manager,
        true,
        true,
        &crate::knobs::Knobs::default(),
    );
    assert!(
        matches!(result, Some(NlDispatchResult::Sat(_))),
        "x*y>=4 with x>=1 or y>=1 is SAT, got {result:?}"
    );
}

#[test]
fn cnf_dispatch_negation_polarity_regression() {
    // Regression for the `Not`-polarity inversion: `(not (<= (x*x) 0))`
    // under a conjunction used to flip and produce a wrong UNSAT on
    // VeryMax `ex36.t2_fixed__p23678`. Satisfiable side: x = 5.
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let zero = manager.mk_int(0);
    let five = manager.mk_int(5);
    let sq = manager.mk_mul(vec![x, x]);
    let le0 = manager.mk_le(sq, zero);
    let not_le = manager.mk_not(le0);
    let eq5 = manager.mk_eq(x, five);
    let assertions = vec![not_le, eq5];
    let result = dispatch_nia_constraints(
        &assertions,
        &mut manager,
        true,
        true,
        &crate::knobs::Knobs::default(),
    );
    assert!(
        matches!(result, Some(NlDispatchResult::Sat(_))),
        "x*x>0 with x=5 is SAT, got {result:?}"
    );
}

#[test]
fn cnf_dispatch_negation_polarity_unsat_side() {
    // The dual of the polarity regression: the negated bound contradicts
    // (on the nonlinear monomial x*y, so the NIA dispatch engages).
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let zero = manager.mk_int(0);
    let xy = manager.mk_mul(vec![x, y]);
    let le = manager.mk_le(xy, zero);
    let not_le = manager.mk_not(le);
    let assertions = vec![not_le, le];
    let result = dispatch_nia_constraints(
        &assertions,
        &mut manager,
        true,
        true,
        &crate::knobs::Knobs::default(),
    );
    assert_eq!(
        result,
        Some(NlDispatchResult::Unsat),
        "x*y>0 and x*y<=0 is UNSAT"
    );
}

#[test]
fn cnf_dispatch_free_bool_sat_and_unsat() {
    // A free Boolean b equated to an arithmetic atom: b ↔ (x*x >= 4).
    // With x*x < 4 and b → UNSAT; without b → SAT.
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let bool_sort = manager.sorts.bool_sort;
    let x = manager.mk_var("x", int_sort);
    let b = manager.mk_var("b", bool_sort);
    let four = manager.mk_int(4);
    let sq = manager.mk_mul(vec![x, x]);
    let ge = manager.mk_ge(sq, four);
    let iff = manager.mk_eq(b, ge);
    let lt = manager.mk_lt(sq, four);
    let assertions = vec![iff, lt, b];
    let result = dispatch_nia_constraints(
        &assertions,
        &mut manager,
        true,
        true,
        &crate::knobs::Knobs::default(),
    );
    assert_eq!(
        result,
        Some(NlDispatchResult::Unsat),
        "b ↔ x²≥4 with x²<4 and b is UNSAT"
    );
}

#[test]
fn cnf_dispatch_distinct_pair() {
    // (distinct x y) with x = y = 3 and x*x = 9 (nonlinear, engages NIA)
    // → UNSAT.
    let mut manager = TermManager::new();
    let int_sort = manager.sorts.int_sort;
    let x = manager.mk_var("x", int_sort);
    let y = manager.mk_var("y", int_sort);
    let three = manager.mk_int(3);
    let nine = manager.mk_int(9);
    let xy = manager.mk_mul(vec![x, y]);
    let assertions = vec![
        manager.mk_distinct(vec![x, y]),
        manager.mk_eq(x, three),
        manager.mk_eq(y, three),
        manager.mk_eq(xy, nine),
    ];
    let result = dispatch_nia_constraints(
        &assertions,
        &mut manager,
        true,
        true,
        &crate::knobs::Knobs::default(),
    );
    assert_eq!(
        result,
        Some(NlDispatchResult::Unsat),
        "distinct x y with x=y=3 is UNSAT"
    );
}

#[test]
fn arithmetic_disequality_is_a_leaf_and_boolean_disequality_a_split() {
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let y = m.mk_var("y", m.sorts.int_sort);
    let z = m.mk_var("z", m.sorts.int_sort);
    let b = m.mk_var("b", m.sorts.bool_sort);
    let c = m.mk_var("c", m.sorts.bool_sort);
    let four = m.mk_int(4);
    let product = m.mk_mul(vec![x, y]);
    let product_is_four = m.mk_eq(product, four);
    let x_is_y = m.mk_eq(x, y);
    let x_ne_y = m.mk_not(x_is_y);
    let b_is_c = m.mk_eq(b, c);
    let xy_distinct = m.mk_distinct(vec![x, y]);
    let xyz_distinct = m.mk_distinct(vec![x, y, z]);
    let not_xy_distinct = m.mk_not(xy_distinct);
    let not_xyz_distinct = m.mk_not(xyz_distinct);
    let not_b_is_c = m.mk_not(b_is_c);
    let not_product_is_four = m.mk_not(product_is_four);
    // Over arithmetic the negation of an equation, and of a two-way
    // `distinct`, is the disequality atom the conjunction core takes.
    for leaf in [not_product_is_four, x_ne_y, not_xy_distinct, xy_distinct] {
        assert!(!has_boolean_structure(&[leaf], &m), "{leaf:?} is a leaf");
    }
    // Over Booleans the same two are case splits, and so is a `distinct`
    // of more than two arithmetic terms, negated or not.
    for split in [not_b_is_c, b_is_c, xyz_distinct, not_xyz_distinct] {
        assert!(has_boolean_structure(&[split], &m), "{split:?} is a split");
    }
}

#[test]
fn a_case_with_an_arithmetic_disequality_is_refuted_not_re_pushed() {
    // x, y >= 1 refutes every branch of the disjunction, and the disequality
    // holds throughout.  Counted as structure, the disequality was the one
    // assertion the splitter kept finding in every case, and its only
    // alternative for it was itself: the case budget went to re-pushing one
    // frame 2,000 times and the driver returned `None` without one real case.
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let y = m.mk_var("y", m.sorts.int_sort);
    let one = m.mk_int(1);
    let zero = m.mk_int(0);
    let seven = m.mk_int(7);
    let product = m.mk_mul(vec![x, y]);
    let x_at_least_one = m.mk_ge(x, one);
    let y_at_least_one = m.mk_ge(y, one);
    let x_at_most_zero = m.mk_le(x, zero);
    let y_at_most_zero = m.mk_le(y, zero);
    let product_below_one = m.mk_lt(product, one);
    let disjunction = m.mk_or(vec![x_at_most_zero, y_at_most_zero, product_below_one]);
    let product_is_seven = m.mk_eq(product, seven);
    let product_is_not_seven = m.mk_not(product_is_seven);
    let assertions = vec![
        x_at_least_one,
        y_at_least_one,
        disjunction,
        product_is_not_seven,
    ];
    let result =
        crate::nl_dpll::try_dpll_nia_case_split(&assertions, &assertions, &[], &mut m, true);
    assert_eq!(result, Some(NlDispatchResult::Unsat));
}

#[test]
fn negated_three_way_distinct_splits_into_its_pairs() {
    // not(distinct x y z) is (x = y or x = z or y = z); with all three pairs
    // unequal, every alternative is refuted at level 0 by the Gaussian pass.
    let mut m = TermManager::new();
    let x = m.mk_var("x", m.sorts.int_sort);
    let y = m.mk_var("y", m.sorts.int_sort);
    let z = m.mk_var("z", m.sorts.int_sort);
    let not_all_distinct = {
        let d = m.mk_distinct(vec![x, y, z]);
        m.mk_not(d)
    };
    let pairs = [(x, y), (x, z), (y, z)].map(|(a, b)| {
        let eq = m.mk_eq(a, b);
        m.mk_not(eq)
    });
    let assertions = vec![not_all_distinct, pairs[0], pairs[1], pairs[2]];
    let result =
        crate::nl_dpll::try_dpll_nia_case_split(&assertions, &assertions, &[], &mut m, true);
    assert_eq!(result, Some(NlDispatchResult::Unsat));
}
