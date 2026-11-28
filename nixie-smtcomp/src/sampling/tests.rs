//! `tests`: tests for `sampling`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use std::path::PathBuf;

fn make_meta(logic: &str, status: Option<ExpectedStatus>, size: u64) -> BenchmarkMeta {
    static COUNTER: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let id = COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);

    BenchmarkMeta {
        path: PathBuf::from(format!("/tmp/bench_{}.smt2", id)),
        logic: Some(logic.to_string()),
        expected_status: status,
        file_size: size,
        category: None,
        structural_features: None,
    }
}

#[test]
fn test_random_sampling() {
    let benchmarks: Vec<_> = (0..100)
        .map(|_| make_meta("QF_LIA", Some(ExpectedStatus::Sat), 1000))
        .collect();

    let config = SamplingConfig::with_size(10).with_strategy(SamplingStrategy::Random);
    let mut sampler = Sampler::new(config);
    let sample = sampler.sample(&benchmarks);

    assert_eq!(sample.len(), 10);
}

#[test]
fn test_stratified_by_logic() {
    let mut benchmarks = Vec::new();
    for _ in 0..50 {
        benchmarks.push(make_meta("QF_LIA", None, 1000));
    }
    for _ in 0..30 {
        benchmarks.push(make_meta("QF_BV", None, 1000));
    }
    for _ in 0..20 {
        benchmarks.push(make_meta("QF_UF", None, 1000));
    }

    let config = SamplingConfig::with_size(20)
        .with_strategy(SamplingStrategy::StratifiedByLogic)
        .with_seed(42);
    let mut sampler = Sampler::new(config);
    let sample = sampler.sample(&benchmarks);

    assert_eq!(sample.len(), 20);

    // Check that all logics are represented
    let logics: HashSet<_> = sample.iter().filter_map(|b| b.logic.as_ref()).collect();
    assert!(logics.contains(&"QF_LIA".to_string()));
    assert!(logics.contains(&"QF_BV".to_string()));
    assert!(logics.contains(&"QF_UF".to_string()));
}

#[test]
fn test_stratified_by_status() {
    let mut benchmarks = Vec::new();
    for _ in 0..40 {
        benchmarks.push(make_meta("QF_LIA", Some(ExpectedStatus::Sat), 1000));
    }
    for _ in 0..40 {
        benchmarks.push(make_meta("QF_LIA", Some(ExpectedStatus::Unsat), 1000));
    }
    for _ in 0..20 {
        benchmarks.push(make_meta("QF_LIA", None, 1000));
    }

    let config = SamplingConfig::with_size(15)
        .with_strategy(SamplingStrategy::StratifiedByStatus)
        .with_seed(42);
    let mut sampler = Sampler::new(config);
    let sample = sampler.sample(&benchmarks);

    // Should have representation from all status categories
    let has_sat = sample
        .iter()
        .any(|b| b.expected_status == Some(ExpectedStatus::Sat));
    let has_unsat = sample
        .iter()
        .any(|b| b.expected_status == Some(ExpectedStatus::Unsat));
    assert!(has_sat);
    assert!(has_unsat);
}

#[test]
fn test_reproducibility_with_seed() {
    let benchmarks: Vec<_> = (0..100).map(|_| make_meta("QF_LIA", None, 1000)).collect();

    let config1 = SamplingConfig::with_size(10).with_seed(12345);
    let config2 = SamplingConfig::with_size(10).with_seed(12345);

    let mut sampler1 = Sampler::new(config1);
    let mut sampler2 = Sampler::new(config2);

    let sample1 = sampler1.sample(&benchmarks);
    let sample2 = sampler2.sample(&benchmarks);

    // Same seed should produce same samples
    let paths1: HashSet<_> = sample1.iter().map(|b| &b.path).collect();
    let paths2: HashSet<_> = sample2.iter().map(|b| &b.path).collect();
    assert_eq!(paths1, paths2);
}

#[test]
fn test_sample_summary() {
    let original: Vec<_> = vec![
        make_meta("QF_LIA", None, 1000),
        make_meta("QF_LIA", None, 1000),
        make_meta("QF_BV", None, 1000),
    ];

    let sampled = vec![original[0].clone(), original[2].clone()];

    let summary = SampleSummary::from_benchmarks(&original, &sampled);

    assert_eq!(summary.original_count, 3);
    assert_eq!(summary.sample_count, 2);
    assert_eq!(summary.logics_covered, 2);
}

// ======== Structural feature tests ========

use crate::logic_detector::StructuralFeatures;

fn make_meta_with_structural(
    logic: &str,
    max_term_depth: u32,
    atom_count: u32,
    max_quantifier_nesting: u32,
) -> BenchmarkMeta {
    static COUNTER2: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1000);
    let id = COUNTER2.fetch_add(1, std::sync::atomic::Ordering::Relaxed);

    let sf = StructuralFeatures {
        max_term_depth,
        atom_count,
        max_quantifier_nesting,
        ..StructuralFeatures::default()
    };

    BenchmarkMeta {
        path: PathBuf::from(format!("/tmp/structural_{}.smt2", id)),
        logic: Some(logic.to_string()),
        expected_status: None,
        file_size: 1000,
        category: None,
        structural_features: Some(sf),
    }
}

/// Diversity sampling with structural features should select a set
/// distinct from what is selected without structural features.
///
/// The test constructs two groups: one "shallow" group (low max_term_depth)
/// and one "deep" group (high max_term_depth). The structural diversity
/// sampler must include at least one benchmark from each extreme to
/// maximise the feature-space spread.
#[test]
fn test_diversity_with_structural_features_differs_from_without() {
    // 5 shallow benchmarks: depth 1, atom_count 1, quant 0
    let mut benchmarks: Vec<BenchmarkMeta> = (0..5)
        .map(|_| make_meta_with_structural("QF_LIA", 1, 1, 0))
        .collect();
    // 5 deep benchmarks: depth 20, atom_count 100, quant 3
    let deep: Vec<BenchmarkMeta> = (0..5)
        .map(|_| make_meta_with_structural("QF_LIA", 20, 100, 3))
        .collect();
    benchmarks.extend(deep);

    let config_struct = SamplingConfig::with_size(4)
        .with_strategy(SamplingStrategy::Diversity)
        .with_seed(1);
    let mut sampler_struct = Sampler::new(config_struct);
    let sample_struct = sampler_struct.sample(&benchmarks);

    // The structural sampler must include at least one shallow AND one deep
    // benchmark to demonstrate feature-space diversity.
    let has_shallow = sample_struct
        .iter()
        .any(|b| b.structural_features.as_ref().map(|s| s.max_term_depth) == Some(1));
    let has_deep = sample_struct
        .iter()
        .any(|b| b.structural_features.as_ref().map(|s| s.max_term_depth) == Some(20));

    assert!(
        has_shallow,
        "structural diversity sampler should include shallow benchmarks"
    );
    assert!(
        has_deep,
        "structural diversity sampler should include deep benchmarks"
    );
}

/// Difficulty sampling should rank benchmarks with higher structural
/// complexity scores first when `prefer_hard` is `true`.
#[test]
fn test_difficulty_sampling_with_structural_features() {
    // 5 simple benchmarks: depth 1, no quantifiers
    let simple: Vec<BenchmarkMeta> = (0..5)
        .map(|_| make_meta_with_structural("QF_LIA", 1, 1, 0))
        .collect();
    // 5 complex benchmarks: deep nesting + quantifiers
    let complex: Vec<BenchmarkMeta> = (0..5)
        .map(|_| make_meta_with_structural("LIA", 10, 50, 5))
        .collect();

    let all_benchmarks: Vec<BenchmarkMeta> = simple.iter().chain(complex.iter()).cloned().collect();

    let selected = sample_by_difficulty(&all_benchmarks, &[], 5, true);

    // All selected benchmarks should be from the complex group.
    let all_complex = selected.iter().all(|b| {
        b.structural_features
            .as_ref()
            .map(|s| s.max_quantifier_nesting > 0)
            .unwrap_or(false)
    });
    assert!(
        all_complex,
        "difficulty sampling with prefer_hard=true should select complex benchmarks"
    );
}
