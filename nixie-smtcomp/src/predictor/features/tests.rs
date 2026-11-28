//! `tests`: tests for `features`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use crate::loader::BenchmarkMeta;
use std::path::PathBuf;

fn make_meta_no_structural(logic: &str, size: u64) -> BenchmarkMeta {
    BenchmarkMeta {
        path: PathBuf::from("/tmp/test.smt2"),
        logic: Some(logic.to_string()),
        expected_status: None,
        file_size: size,
        category: None,
        structural_features: None,
    }
}

#[test]
fn test_feature_dim() {
    let f = Features::default();
    assert_eq!(f.to_vec().len(), FEATURE_DIM);
}

#[test]
fn test_from_meta_none_structural() {
    let meta = make_meta_no_structural("QF_LIA", 1000);
    let f = Features::from_meta(&meta);
    assert_eq!(f.atom_count, 0.0);
    assert_eq!(f.clause_count, 0.0);
    // QF_LIA has int
    assert_eq!(f.theory_bits[1], 1.0);
}

#[test]
fn test_log_file_size() {
    let meta = make_meta_no_structural("QF_LIA", 999);
    let f = Features::from_meta(&meta);
    let expected = 1000.0f64.log10();
    assert!((f.log_file_size - expected).abs() < 1e-9);
}

#[test]
fn test_round_trip_to_from_vec() {
    let f = Features {
        theory_bits: [1.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
        log_file_size: 3.5,
        atom_count: 42.0,
        clause_count: 10.0,
        max_term_depth: 5.0,
        max_quantifier_nesting: 2.0,
        max_ite_depth: 1.0,
        max_let_depth: 3.0,
        max_bv_width: 32.0,
        total_bv_volume: 128.0,
        max_array_dim: 2.0,
        total_array_volume: 6.0,
        theory_combination_score: 2.0,
    };
    let v = f.to_vec();
    let f2 = Features::from_vec(&v).expect("round-trip failed");
    assert!((f.log_file_size - f2.log_file_size).abs() < 1e-12);
    assert!((f.atom_count - f2.atom_count).abs() < 1e-12);
    assert!((f.total_array_volume - f2.total_array_volume).abs() < 1e-12);
}
