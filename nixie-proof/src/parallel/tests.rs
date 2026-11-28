//! `tests`: tests for `parallel`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_parallel_config_new() {
    let config = ParallelConfig::new();
    assert_eq!(config.num_threads, None);
    assert_eq!(config.batch_size, 100);
    assert!(!config.report_progress);
}

#[test]
fn test_parallel_config_with_settings() {
    let config = ParallelConfig::new()
        .with_threads(4)
        .with_batch_size(50)
        .with_progress(true);
    assert_eq!(config.num_threads, Some(4));
    assert_eq!(config.batch_size, 50);
    assert!(config.report_progress);
}

#[test]
fn test_parallel_processor_new() {
    let processor = ParallelProcessor::new();
    assert_eq!(processor.config.batch_size, 100);
}

#[test]
fn test_check_proof_parallel_empty() {
    let processor = ParallelProcessor::new();
    let proof = Proof::new();
    assert!(processor.check_proof_parallel(&proof).is_ok());
}

#[test]
fn test_check_proof_parallel_valid_proof() {
    let processor = ParallelProcessor::new();
    let mut proof = Proof::new();
    let ax1 = proof.add_axiom("x = x");
    let ax2 = proof.add_axiom("y = y");
    proof.add_inference("and", vec![ax1, ax2], "x = x and y = y");

    assert!(processor.check_proof_parallel(&proof).is_ok());
}

#[test]
fn test_check_proof_parallel_rejects_dangling_premise() {
    // PF-02 regression: a proof step that references a premise ID
    // which was never added to the proof is corrupted and must be
    // rejected, not rubber-stamped as valid. Since `Proof` allocates
    // node IDs monotonically without gaps, any premise ID that does not
    // exist is necessarily >= the referencing node's own ID, which is
    // detected as a forward/dangling reference (`CyclicDependency`).
    let processor = ParallelProcessor::new();
    let mut proof = Proof::new();
    let ax1 = proof.add_axiom("x = x");
    // Fabricate a bogus premise ID that does not exist in the proof.
    let bogus_premise = ProofNodeId(ax1.0 + 999);
    proof.add_inference("bogus_rule", vec![bogus_premise], "garbage conclusion");

    let result = processor.check_proof_parallel(&proof);
    assert!(result.is_err());
    let errors = result.expect_err("corrupted proof must fail parallel check");
    assert!(!errors.is_empty());
    assert!(errors.iter().any(|e| matches!(
        e,
        CheckError::MissingPremise(_) | CheckError::CyclicDependency
    )));
}

#[test]
fn test_check_proof_parallel_rejects_self_referential_premise() {
    // A node cannot legitimately reference itself (or a later node) as
    // a premise; node IDs are allocated monotonically, so this can only
    // happen in a corrupted proof.
    let processor = ParallelProcessor::new();
    let mut proof = Proof::new();
    let ax1 = proof.add_axiom("x = x");
    // Self-referential premise: the new node references its own future ID.
    let self_id = ProofNodeId(ax1.0 + 1);
    proof.add_inference("self_rule", vec![self_id], "self-referential");

    let result = processor.check_proof_parallel(&proof);
    assert!(result.is_err());
    let errors = result.expect_err("corrupted proof must fail parallel check");
    assert!(
        errors
            .iter()
            .any(|e| matches!(e, CheckError::CyclicDependency))
    );
}

#[test]
fn test_validate_dependencies_parallel() {
    let processor = ParallelProcessor::new();
    let mut proof = Proof::new();
    proof.add_axiom("x = x");
    assert!(processor.validate_dependencies_parallel(&proof).is_ok());
}

#[test]
fn test_find_nodes_parallel() {
    let processor = ParallelProcessor::new();
    let mut proof = Proof::new();
    let id1 = proof.add_axiom("x = x");
    let _id2 = proof.add_axiom("y = y");

    let results = processor.find_nodes_parallel(&proof, |n| n.id == id1);
    assert_eq!(results.len(), 1);
    assert_eq!(results[0], id1);
}

#[test]
fn test_parallel_stats_computer_new() {
    let computer = ParallelStatsComputer::new();
    assert_eq!(computer.config.batch_size, 100);
}

#[test]
fn test_compute_rule_frequency() {
    let computer = ParallelStatsComputer::new();
    let mut proof = Proof::new();
    let ax1 = proof.add_axiom("x = x");
    let ax2 = proof.add_axiom("y = y");
    proof.add_inference("resolution", vec![ax1, ax2], "x = x or y = y");

    let freq = computer.compute_rule_frequency(&proof);
    assert!(freq.contains_key("resolution"));
    assert_eq!(*freq.get("resolution").expect("key should exist in map"), 1);
}

#[test]
fn test_find_unique_conclusions() {
    let computer = ParallelStatsComputer::new();
    let mut proof = Proof::new();
    proof.add_axiom("x = x");
    proof.add_axiom("y = y");
    proof.add_axiom("x = x"); // Duplicate

    let conclusions = computer.find_unique_conclusions(&proof);
    assert_eq!(conclusions.len(), 2);
    assert!(conclusions.contains("x = x"));
    assert!(conclusions.contains("y = y"));
}

#[test]
fn test_compute_depth_histogram() {
    let computer = ParallelStatsComputer::new();
    let mut proof = Proof::new();
    let ax1 = proof.add_axiom("x = x");
    let ax2 = proof.add_axiom("y = y");
    proof.add_inference("resolution", vec![ax1, ax2], "x = x or y = y");

    let histogram = computer.compute_depth_histogram(&proof);
    assert!(histogram.contains_key(&0)); // Axioms at depth 0
    assert!(histogram.contains_key(&1)); // Resolution at depth 1
}
