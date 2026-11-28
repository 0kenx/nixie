//! `tests`: tests for `diagnostics`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_trace_buffer_creation() {
    let trace = TraceBuffer::new(TraceLevel::Normal);
    assert_eq!(trace.level(), TraceLevel::Normal);
    assert_eq!(trace.events().len(), 0);
}

#[test]
fn test_trace_event_recording() {
    let mut trace = TraceBuffer::new(TraceLevel::Verbose);
    trace.record(TraceEvent::Init);
    trace.record(TraceEvent::FrameCreated { level: 1 });

    assert_eq!(trace.events().len(), 2);
}

#[test]
fn test_trace_off() {
    let mut trace = TraceBuffer::new(TraceLevel::Off);
    trace.record(TraceEvent::Init);

    assert_eq!(trace.events().len(), 0); // No events when off
}

#[test]
fn test_stats_format_text() {
    let stats = SpacerStats {
        num_frames: 10,
        num_lemmas: 20,
        num_pobs: 30,
        ..Default::default()
    };

    let text = StatsReporter::format_text(&stats);
    assert!(text.contains("Frames:"));
    assert!(text.contains("10"));
}

#[test]
fn test_stats_format_json() {
    let stats = SpacerStats {
        num_frames: 5,
        num_lemmas: 15,
        ..Default::default()
    };

    let json = StatsReporter::format_json(&stats);
    assert!(json.contains("\"frames\": 5"));
    assert!(json.contains("\"lemmas\": 15"));
}

#[test]
fn test_invariant_format_text() {
    let pred_id = PredId::new(0);
    let lemmas = vec![TermId::new(1), TermId::new(2)];
    let invariants = vec![(pred_id, lemmas)];
    let pred_names = vec!["Inv".to_string()];

    let text = InvariantFormatter::format_text(&invariants, &pred_names);
    assert!(text.contains("Inv"));
    assert!(text.contains("2 lemma"));
}

#[test]
fn test_invariant_format_json() {
    let pred_id = PredId::new(0);
    let lemmas = vec![TermId::new(10), TermId::new(20)];
    let invariants = vec![(pred_id, lemmas)];

    let json = InvariantFormatter::format_json(&invariants);
    assert!(json.contains("\"predicate\": 0"));
    assert!(json.contains("10"));
    assert!(json.contains("20"));
}
