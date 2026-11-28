//! `tests`: tests for `distributed`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_shared_state_work_queue() {
    let state = SharedState::new();

    // Enqueue work items with different priorities
    state.enqueue_work(WorkItem {
        pob_id: PobId(0),
        pob: Pob::new(PobId(0), PredId(0), TermId(0), 0, 0),
        priority: 10,
    });

    state.enqueue_work(WorkItem {
        pob_id: PobId(1),
        pob: Pob::new(PobId(1), PredId(0), TermId(1), 0, 0),
        priority: 20, // Higher priority
    });

    // Should dequeue higher priority first
    let work = state.dequeue_work().expect("test operation should succeed");
    assert_eq!(work.pob_id, PobId(1));
    assert_eq!(work.priority, 20);
}

#[test]
fn test_distributed_stats_aggregate() {
    let mut stats = DistributedStats::new();

    stats.worker_stats.insert(
        0,
        SpacerStats {
            num_frames: 5,
            num_lemmas: 10,
            num_pobs: 20,
            ..Default::default()
        },
    );

    stats.worker_stats.insert(
        1,
        SpacerStats {
            num_frames: 7, // Max should be 7
            num_lemmas: 15,
            num_pobs: 25,
            ..Default::default()
        },
    );

    let aggregated = stats.aggregate();
    assert_eq!(aggregated.num_frames, 7); // Max of 5 and 7
    assert_eq!(aggregated.num_lemmas, 25); // Sum: 10 + 15
    assert_eq!(aggregated.num_pobs, 45); // Sum: 20 + 25
}

#[test]
fn test_shared_state_reads_whole_values_after_a_holder_panics() {
    let state = Arc::new(SharedState::new());
    state.set_result(SpacerResult::Unknown);
    state.send_message(WorkerMessage::FrameCreated { level: 3 });

    // A statistics closure that panics after its first update poisons
    // the statistics lock; the counts it already wrote stay readable.
    let panicking = Arc::clone(&state);
    let outcome = thread::spawn(move || {
        panicking.update_stats(|s| {
            s.total_lemmas = 7;
            panic!("statistics update interrupted");
        });
    })
    .join();
    assert!(outcome.is_err());

    assert_eq!(state.get_stats().total_lemmas, 7);
    state.update_stats(|s| s.sync_events += 1);
    assert_eq!(state.get_stats().sync_events, 1);
    assert_eq!(state.get_result(), Some(SpacerResult::Unknown));
    assert!(matches!(
        state.receive_message(),
        Some(WorkerMessage::FrameCreated { level: 3 })
    ));
    assert_eq!(state.work_queue_size(), 0);
}
