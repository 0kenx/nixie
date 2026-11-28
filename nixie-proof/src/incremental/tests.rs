//! `tests`: tests for `incremental`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_incremental_builder_creation() {
    let builder = IncrementalProofBuilder::new();
    assert!(builder.is_enabled());
    assert_eq!(builder.scope_level(), 0);
}

#[test]
fn test_record_axiom() {
    let mut builder = IncrementalProofBuilder::new();
    let clause_id = 1;
    builder.record_axiom(clause_id, "p");

    assert!(builder.get_clause_proof(clause_id).is_some());
    assert_eq!(builder.proof().len(), 1);
}

#[test]
fn test_record_inference() {
    let mut builder = IncrementalProofBuilder::new();
    let c1 = 1;
    let c2 = 2;
    let c3 = 3;

    builder.record_axiom(c1, "p");
    builder.record_axiom(c2, "q");
    builder.record_inference(c3, "and", &[c1, c2], "p /\\ q");

    assert_eq!(builder.proof().len(), 3);
}

#[test]
fn test_push_pop_scope() {
    let mut builder = IncrementalProofBuilder::new();

    builder.push_scope();
    assert_eq!(builder.scope_level(), 1);

    let c1 = 1;
    builder.record_axiom(c1, "p");

    builder.pop_scope();
    assert_eq!(builder.scope_level(), 0);
    assert!(builder.get_clause_proof(c1).is_none()); // Mapping removed
}

#[test]
fn test_disabled_recording() {
    let mut builder = IncrementalProofBuilder::new();
    builder.disable();

    let c1 = 1;
    builder.record_axiom(c1, "p");

    // Proof should still be empty when disabled
    assert_eq!(builder.proof().len(), 0);
}

#[test]
fn test_take_proof() {
    let mut builder = IncrementalProofBuilder::new();
    builder.record_axiom(1, "p");
    builder.record_axiom(2, "q");

    let proof = builder.take_proof();
    assert_eq!(proof.len(), 2);
    assert_eq!(builder.proof().len(), 0);
}

#[test]
fn test_proof_recorder() {
    let mut recorder = ProofRecorder::new();

    let c1 = recorder.record_input("p");
    let c2 = recorder.record_input("q");
    let c3 = recorder.record_derived("and", &[c1, c2], "p /\\ q");

    assert!(c3 > c2);

    let proof = recorder.take_proof();
    assert_eq!(proof.len(), 3);
}

#[test]
fn test_proof_recorder_batch() {
    let mut recorder = ProofRecorder::new();
    recorder.enable_batch_mode();

    let _c1 = recorder.record_input("p");
    let _c2 = recorder.record_input("q");

    // Nothing added yet (batched)
    assert_eq!(recorder.builder().proof().len(), 0);

    recorder.flush();

    // Now added
    assert_eq!(recorder.builder().proof().len(), 2);
}

#[test]
fn test_incremental_stats() {
    let mut builder = IncrementalProofBuilder::new();
    builder.record_axiom(1, "p");
    builder.push_scope();
    builder.record_axiom(2, "q");

    let stats = builder.stats();
    assert_eq!(stats.total_nodes, 2);
    assert_eq!(stats.scope_level, 1);
    assert!(stats.enabled);
}

// Property-based tests
mod proptests {
    use super::*;
    use proptest::prelude::*;

    fn var_name() -> impl Strategy<Value = String> {
        "[a-z][0-9]*".prop_map(|s| s.to_string())
    }

    proptest! {
        /// Recording axioms should increase proof size (unless duplicated)
        #[test]
        fn prop_record_axiom_increases_size(
            conclusions in prop::collection::vec(var_name(), 1..10)
        ) {
            let mut builder = IncrementalProofBuilder::new();
            let mut seen = std::collections::HashSet::new();

            for (i, conclusion) in conclusions.iter().enumerate() {
                let initial_len = builder.proof().len();
                builder.record_axiom(i as u32 + 1, conclusion);

                // Size increases only if this is a new unique conclusion
                if seen.insert(conclusion.clone()) {
                    prop_assert!(builder.proof().len() > initial_len);
                } else {
                    // Duplicate conclusions are deduplicated
                    prop_assert_eq!(builder.proof().len(), initial_len);
                }
            }
        }

        /// Scope level should track push/pop correctly
        #[test]
        fn prop_scope_level_tracking(depth in 0..10_usize) {
            let mut builder = IncrementalProofBuilder::new();
            prop_assert_eq!(builder.scope_level(), 0);

            for i in 0..depth {
                builder.push_scope();
                prop_assert_eq!(builder.scope_level(), i + 1);
            }

            for i in (0..depth).rev() {
                builder.pop_scope();
                prop_assert_eq!(builder.scope_level(), i);
            }
        }

        /// Pop should remove clause mappings added in that scope
        #[test]
        fn prop_pop_removes_scope_mappings(
            base_count in 1..4_usize,
            scope_count in 1..4_usize
        ) {
            let mut builder = IncrementalProofBuilder::new();

            // Add some base clauses with unique IDs
            for i in 0..base_count {
                builder.record_axiom(i as u32 + 1, format!("base{}", i));
            }
            let base_mappings = builder.stats().clause_mappings;

            // Push scope and add more with unique IDs
            builder.push_scope();
            for i in 0..scope_count {
                builder.record_axiom((base_count + i) as u32 + 100, format!("scope{}", i));
            }

            // Pop should revert clause mappings to base count
            builder.pop_scope();
            prop_assert_eq!(builder.stats().clause_mappings, base_mappings);
        }

        /// Disabled builder should not add to proof
        #[test]
        fn prop_disabled_no_recording(
            conclusions in prop::collection::vec(var_name(), 1..10)
        ) {
            let mut builder = IncrementalProofBuilder::new();
            builder.disable();

            for (i, conclusion) in conclusions.iter().enumerate() {
                builder.record_axiom(i as u32 + 1, conclusion);
            }

            prop_assert_eq!(builder.proof().len(), 0);
        }

        /// Stats should be consistent with builder state
        #[test]
        fn prop_stats_consistency(
            conclusions in prop::collection::vec(var_name(), 1..8),
            scope_depth in 0..5_usize
        ) {
            let mut builder = IncrementalProofBuilder::new();

            for _ in 0..scope_depth {
                builder.push_scope();
            }

            for (i, conclusion) in conclusions.iter().enumerate() {
                builder.record_axiom(i as u32 + 1, conclusion);
            }

            let stats = builder.stats();
            prop_assert_eq!(stats.scope_level, scope_depth);
            prop_assert!(stats.enabled);
            prop_assert_eq!(stats.total_nodes, builder.proof().len());
        }

        /// Take proof should empty the builder
        #[test]
        fn prop_take_proof_empties(
            conclusions in prop::collection::vec(var_name(), 1..8)
        ) {
            let mut builder = IncrementalProofBuilder::new();

            for (i, conclusion) in conclusions.iter().enumerate() {
                builder.record_axiom(i as u32 + 1, conclusion);
            }

            let proof_len = builder.proof().len();
            let taken = builder.take_proof();

            prop_assert_eq!(taken.len(), proof_len);
            prop_assert_eq!(builder.proof().len(), 0);
        }

        /// ProofRecorder should maintain clause ID ordering for unique conclusions
        #[test]
        fn prop_recorder_id_ordering(count in 2..8_usize) {
            let mut recorder = ProofRecorder::new();
            let mut last_id = None;

            // Use unique conclusions to avoid deduplication
            for i in 0..count {
                let id = recorder.record_input(format!("unique{}", i));
                if let Some(prev_id) = last_id {
                    prop_assert!(id > prev_id);
                }
                last_id = Some(id);
            }
        }

        /// Batch mode should delay additions
        #[test]
        fn prop_batch_mode_delays(
            conclusions in prop::collection::vec(var_name(), 1..8)
        ) {
            let mut recorder = ProofRecorder::new();
            recorder.enable_batch_mode();

            for conclusion in &conclusions {
                recorder.record_input(conclusion);
            }

            // Nothing added yet in batch mode
            prop_assert_eq!(recorder.builder().proof().len(), 0);

            recorder.flush();

            // Now everything is added (accounting for deduplication)
            let unique_count = conclusions.iter().collect::<std::collections::HashSet<_>>().len();
            prop_assert_eq!(recorder.builder().proof().len(), unique_count);
        }

        /// Recording derived clauses maintains dependencies
        #[test]
        fn prop_derived_dependencies(
            conclusions in prop::collection::vec(var_name(), 2..6)
        ) {
            let mut recorder = ProofRecorder::new();
            let mut clause_ids = Vec::new();

            // Record inputs
            for conclusion in &conclusions {
                clause_ids.push(recorder.record_input(conclusion));
            }

            // Record derived clause from first two inputs
            if clause_ids.len() >= 2 {
                let derived_id = recorder.record_derived(
                    "and",
                    &clause_ids[..2],
                    "derived"
                );

                // Derived ID should be larger than inputs
                prop_assert!(derived_id > clause_ids[0]);
                prop_assert!(derived_id > clause_ids[1]);
            }
        }
    }
}
