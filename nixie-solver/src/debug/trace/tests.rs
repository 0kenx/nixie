//! `tests`: tests for `trace`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_tracer_record_decision() {
    let mut tracer = SolverTracer::with_defaults();
    tracer.record(TraceEvent::Decision {
        var: 1,
        value: true,
        level: 0,
    });
    assert_eq!(tracer.num_events(), 1);
    assert_eq!(tracer.total_seen(), 1);
}

#[test]
fn test_tracer_filter() {
    let config = TraceConfig {
        filter: TraceFilter::conflicts_only(),
        max_events: 1000,
        include_index: true,
    };
    let mut tracer = SolverTracer::new(config);

    tracer.record(TraceEvent::Decision {
        var: 1,
        value: true,
        level: 0,
    });
    tracer.record(TraceEvent::Conflict {
        conflicting_clause: 5,
        learned_clause: Some(10),
        learned_size: Some(3),
    });
    tracer.record(TraceEvent::Propagation {
        literal: 2,
        reason_clause: 3,
    });

    // Only conflict should be recorded
    assert_eq!(tracer.num_events(), 1);
    assert_eq!(tracer.total_seen(), 3);
    assert_eq!(tracer.events()[0].event_type(), "conflict");
}

#[test]
fn test_tracer_max_events() {
    let config = TraceConfig {
        filter: TraceFilter::default(),
        max_events: 2,
        include_index: false,
    };
    let mut tracer = SolverTracer::new(config);

    for i in 0..5 {
        tracer.record(TraceEvent::Decision {
            var: i,
            value: true,
            level: i,
        });
    }

    assert_eq!(tracer.num_events(), 2);
    assert_eq!(tracer.total_seen(), 5);
}

#[test]
fn test_tracer_disabled() {
    let mut tracer = SolverTracer::with_defaults();
    tracer.set_enabled(false);
    tracer.record(TraceEvent::Decision {
        var: 1,
        value: true,
        level: 0,
    });
    assert_eq!(tracer.num_events(), 0);
    assert_eq!(tracer.total_seen(), 1);
}

#[test]
fn test_format_trace_text() {
    let mut tracer = SolverTracer::with_defaults();
    tracer.record(TraceEvent::Decision {
        var: 1,
        value: true,
        level: 0,
    });
    tracer.record(TraceEvent::Propagation {
        literal: -2,
        reason_clause: 3,
    });
    tracer.record(TraceEvent::Conflict {
        conflicting_clause: 5,
        learned_clause: Some(10),
        learned_size: Some(2),
    });
    tracer.record(TraceEvent::TheoryCheck {
        theory: "EUF".to_string(),
        result: "consistent".to_string(),
        time_us: 42,
    });
    tracer.record(TraceEvent::Restart {
        reason: "glucose".to_string(),
        new_strategy: None,
    });
    tracer.record(TraceEvent::Backtrack {
        from_level: 3,
        to_level: 1,
    });

    let text = tracer.format_trace();
    assert!(text.contains("DECIDE  v1 = true @ level 0"));
    assert!(text.contains("PROP    x2 = F (reason: clause #3)"));
    assert!(text.contains("CONFLICT clause #5"));
    assert!(text.contains("THEORY  EUF -> consistent (42us)"));
    assert!(text.contains("RESTART reason=glucose"));
    assert!(text.contains("BACKTRACK level 3 -> 1"));
}

#[test]
fn test_write_trace_json() {
    let mut tracer = SolverTracer::with_defaults();
    tracer.record(TraceEvent::Decision {
        var: 1,
        value: true,
        level: 0,
    });
    tracer.record(TraceEvent::Conflict {
        conflicting_clause: 5,
        learned_clause: None,
        learned_size: None,
    });

    let json = tracer.write_trace_json();
    assert!(json.contains("\"total_events_seen\": 2"));
    assert!(json.contains("\"recorded_events\": 2"));
    assert!(json.contains("\"type\":\"decision\""));
    assert!(json.contains("\"type\":\"conflict\""));
    assert!(json.contains("\"learned_clause\":null"));
}

#[test]
fn test_events_of_type() {
    let mut tracer = SolverTracer::with_defaults();
    tracer.record(TraceEvent::Decision {
        var: 1,
        value: true,
        level: 0,
    });
    tracer.record(TraceEvent::Decision {
        var: 2,
        value: false,
        level: 1,
    });
    tracer.record(TraceEvent::Conflict {
        conflicting_clause: 5,
        learned_clause: None,
        learned_size: None,
    });

    let decisions = tracer.events_of_type("decision");
    assert_eq!(decisions.len(), 2);

    let conflicts = tracer.count_events_of_type("conflict");
    assert_eq!(conflicts, 1);
}

#[test]
fn test_tracer_clear() {
    let mut tracer = SolverTracer::with_defaults();
    tracer.record(TraceEvent::Decision {
        var: 1,
        value: true,
        level: 0,
    });
    assert_eq!(tracer.num_events(), 1);
    tracer.clear();
    assert_eq!(tracer.num_events(), 0);
    assert_eq!(tracer.total_seen(), 0);
}

#[test]
fn test_event_json_escaping() {
    let event = TraceEvent::AssertionAdded {
        index: 0,
        description: "x > 0 AND y = \"hello\"".to_string(),
    };
    let json = event.to_json();
    assert!(json.contains(r#"\"hello\""#));
}

#[test]
fn test_clause_learned_event() {
    let mut tracer = SolverTracer::with_defaults();
    tracer.record(TraceEvent::ClauseLearned {
        clause_id: 42,
        num_literals: 5,
        glue: 3,
    });
    let text = tracer.format_trace();
    assert!(text.contains("LEARNED clause #42 (lits=5, glue=3)"));

    let json = tracer.write_trace_json();
    assert!(json.contains("\"clause_id\":42"));
}

#[test]
fn test_every_string_field_is_json_escaped() {
    // Regression: only `description` used to be escaped, so a quote in a
    // theory name / result / restart reason produced invalid JSON.
    let theory_json = TraceEvent::TheoryCheck {
        theory: "EU\"F".to_string(),
        result: "back\\slash".to_string(),
        time_us: 1,
    }
    .to_json();
    assert!(theory_json.contains(r#"EU\"F"#), "{theory_json}");
    assert!(theory_json.contains(r#"back\\slash"#), "{theory_json}");

    let restart_json = TraceEvent::Restart {
        reason: "glu\"cose".to_string(),
        new_strategy: Some("lu\"by".to_string()),
    }
    .to_json();
    assert!(restart_json.contains(r#"glu\"cose"#), "{restart_json}");
    assert!(restart_json.contains(r#"lu\"by"#), "{restart_json}");

    let control_json = TraceEvent::AssertionAdded {
        index: 0,
        description: "a\nb\tc".to_string(),
    }
    .to_json();
    assert!(control_json.contains(r"a\nb\tc"), "{control_json}");
}

#[test]
fn test_high_level_filter() {
    let config = TraceConfig {
        filter: TraceFilter::high_level(),
        max_events: 1000,
        include_index: true,
    };
    let mut tracer = SolverTracer::new(config);

    tracer.record(TraceEvent::Decision {
        var: 1,
        value: true,
        level: 0,
    });
    tracer.record(TraceEvent::Propagation {
        literal: 2,
        reason_clause: 1,
    });
    tracer.record(TraceEvent::Conflict {
        conflicting_clause: 3,
        learned_clause: None,
        learned_size: None,
    });
    tracer.record(TraceEvent::TheoryCheck {
        theory: "LRA".to_string(),
        result: "ok".to_string(),
        time_us: 10,
    });

    // Decision, Conflict should be recorded; Propagation, TheoryCheck filtered
    assert_eq!(tracer.num_events(), 2);
}
