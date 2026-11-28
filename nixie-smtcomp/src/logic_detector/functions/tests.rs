//! `tests`: tests for `functions`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
const QF_LIA_SRC: &str = "
(set-logic QF_LIA)
(declare-const x Int)
(assert (>= x 0))
(check-sat)
";
const QF_LIA_NO_HEADER: &str = "
(declare-const x Int)
(declare-const y Int)
(assert (>= (+ x y) 0))
(check-sat)
";
const UFLIA_SRC_NO_HEADER: &str = "
(declare-fun f (Int) Int)
(assert (forall ((x Int)) (= (f x) x)))
(check-sat)
";
const QF_AUFBV_SRC: &str = "
(declare-const a (Array (_ BitVec 8) (_ BitVec 8)))
(declare-fun g ((_ BitVec 8)) (_ BitVec 8))
(assert (= (g (select a #x00)) #xff))
(check-sat)
";
const QF_BV_SRC: &str = "
(declare-const x (_ BitVec 32))
(declare-const y (_ BitVec 32))
(assert (= (bvadd x y) #x00000000))
(check-sat)
";
const QF_LRA_SRC: &str = "
(declare-const x Real)
(assert (>= x 0.0))
(check-sat)
";
const QF_NIA_SRC: &str = "
(declare-const x Int)
(declare-const y Int)
(assert (= (* x y) 10))
(check-sat)
";
#[test]
fn test_detect_qf_lia() {
    assert_eq!(detect_logic(QF_LIA_SRC), "QF_LIA");
    assert_eq!(detect_logic(QF_LIA_NO_HEADER), "QF_LIA");
}
#[test]
fn test_detect_uflia() {
    assert_eq!(detect_logic(UFLIA_SRC_NO_HEADER), "UFLIA");
}
#[test]
fn test_detect_qf_aufbv() {
    assert_eq!(detect_logic(QF_AUFBV_SRC), "QF_AUFBV");
}
#[test]
fn test_fallback_all() {
    let src = "
(declare-const s String)
(declare-const f (_ FloatingPoint 8 24))
(declare-const b (_ BitVec 8))
(assert (forall ((x Int)) (> x 0)))
(check-sat)
";
    assert_eq!(detect_logic(src), "ALL");
}
#[test]
fn test_detect_qf_bv() {
    assert_eq!(detect_logic(QF_BV_SRC), "QF_BV");
}
#[test]
fn test_detect_qf_lra() {
    assert_eq!(detect_logic(QF_LRA_SRC), "QF_LRA");
}
#[test]
fn test_detect_qf_nia() {
    assert_eq!(detect_logic(QF_NIA_SRC), "QF_NIA");
}
#[test]
fn test_detect_explicit_wins_over_inference() {
    let src = "
(set-logic UFLIA)
(declare-const x Int)
(assert (>= x 0))
(check-sat)
";
    assert_eq!(detect_logic(src), "UFLIA");
}
#[test]
fn test_detect_qf_slia() {
    let src = "
(declare-const s String)
(declare-const n Int)
(assert (= (str.len s) n))
(check-sat)
";
    assert_eq!(detect_logic(src), "QF_SLIA");
}
#[test]
fn test_detect_qf_fp() {
    let src = "
(declare-const x (_ FloatingPoint 8 24))
(declare-const y (_ FloatingPoint 8 24))
(assert (fp.eq x y))
(check-sat)
";
    assert_eq!(detect_logic(src), "QF_FP");
}
#[test]
fn test_detect_uf_only() {
    let src = "
(declare-fun p (Bool) Bool)
(declare-const x Bool)
(assert (p x))
(check-sat)
";
    assert_eq!(detect_logic(src), "QF_UF");
}
#[test]
fn test_detect_dt_fragment() {
    let src = "
(declare-datatypes ((Color 0)) (((Red) (Green) (Blue))))
(declare-const c Color)
(assert (= c Red))
(check-sat)
";
    assert_eq!(detect_logic(src), "QF_DT");
}
#[test]
fn test_theory_bits_empty() {
    let bits = TheoryBits::default();
    assert!(bits.is_empty());
}
#[test]
fn test_theory_bits_nonempty() {
    let bits = TheoryBits {
        has_int: true,
        ..TheoryBits::default()
    };
    assert!(!bits.is_empty());
}
#[test]
fn test_comments_do_not_confuse_scanner() {
    let src = "
; this mentions Int and BitVec and forall but is a comment
(set-info :name \"contains Int Real BitVec forall\")
(declare-const b Bool)
(assert b)
(check-sat)
";
    let logic = detect_logic(src);
    assert_eq!(logic, "ALL");
}
#[test]
fn test_nonlinear_with_constant_is_linear() {
    let src = "
(declare-const x Int)
(assert (= (* 2 x) 6))
(check-sat)
";
    assert_eq!(detect_logic(src), "QF_LIA");
}
#[test]
fn test_uf_constant_only_is_not_uf() {
    let src = "
(declare-fun x () Int)
(assert (>= x 0))
(check-sat)
";
    assert_eq!(detect_logic(src), "QF_LIA");
}
#[test]
fn test_max_term_depth() {
    let src = "
(declare-const x Int)
(declare-const y Int)
(declare-const a Int)
(declare-const b Int)
(assert (= (+ (+ x y) (+ a b)) 0))
(check-sat)
";
    let features = extract_structural_features(src);
    assert!(
        features.max_term_depth >= 2,
        "expected max_term_depth >= 2, got {}",
        features.max_term_depth
    );
}
#[test]
fn test_clause_count() {
    let src = "
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(assert (>= x 0))
(assert (>= y 0))
(assert (>= z 0))
(check-sat)
";
    let features = extract_structural_features(src);
    assert_eq!(
        features.clause_count, 3,
        "expected clause_count == 3, got {}",
        features.clause_count
    );
}
#[test]
fn test_quantifier_nesting() {
    let src = "
(declare-fun p (Int Int) Bool)
(assert (forall ((x Int)) (forall ((y Int)) (p x y))))
(check-sat)
";
    let features = extract_structural_features(src);
    assert_eq!(
        features.max_quantifier_nesting, 2,
        "expected max_quantifier_nesting == 2, got {}",
        features.max_quantifier_nesting
    );
}
#[test]
fn test_bv_width_histogram() {
    let src = "
(declare-const a (_ BitVec 8))
(declare-const b (_ BitVec 32))
(assert (= (bvadd a a) a))
(check-sat)
";
    let features = extract_structural_features(src);
    let widths: Vec<u32> = features
        .bv_width_histogram
        .iter()
        .map(|&(w, _)| w)
        .collect();
    assert!(
        widths.contains(&8),
        "expected width 8 in histogram, got {:?}",
        features.bv_width_histogram
    );
    assert!(
        widths.contains(&32),
        "expected width 32 in histogram, got {:?}",
        features.bv_width_histogram
    );
}
#[test]
fn test_ite_depth() {
    let src = "
(declare-const c1 Bool)
(declare-const c2 Bool)
(declare-const a Int)
(declare-const b Int)
(declare-const c Int)
(assert (= (ite c1 (ite c2 a b) c) 0))
(check-sat)
";
    let features = extract_structural_features(src);
    assert_eq!(
        features.max_ite_depth, 2,
        "expected max_ite_depth == 2, got {}",
        features.max_ite_depth
    );
}
#[test]
fn test_let_depth() {
    let src = "
(declare-const x Int)
(assert
  (let ((a (+ x 1)))
    (let ((b (+ a 1)))
      (= b 3))))
(check-sat)
";
    let features = extract_structural_features(src);
    assert_eq!(
        features.max_let_depth, 2,
        "expected max_let_depth == 2, got {}",
        features.max_let_depth
    );
}
#[test]
fn test_structural_features_default_zero() {
    let features = extract_structural_features("(check-sat)");
    assert_eq!(features.max_term_depth, 1);
    assert_eq!(features.atom_count, 0);
    assert_eq!(features.clause_count, 0);
    assert_eq!(features.max_quantifier_nesting, 0);
    assert!(features.bv_width_histogram.is_empty());
    assert!(features.array_dim_histogram.is_empty());
    assert_eq!(features.max_ite_depth, 0);
    assert_eq!(features.max_let_depth, 0);
}
