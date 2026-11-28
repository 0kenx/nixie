//! `tests`: tests for `completion`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_completer_creation() {
    let completer = ModelCompleter::default_config();
    assert_eq!(completer.stats().vars_completed, 0);
}

#[test]
fn test_add_witness() {
    let mut completer = ModelCompleter::default_config();
    completer.add_witness(0, Value::Int(42));

    assert!(completer.witnesses.contains_key(&0));
}

#[test]
fn test_complete_with_witnesses() {
    let config = CompletionConfig {
        strategy: CompletionStrategy::Witness,
        ..Default::default()
    };
    let mut completer = ModelCompleter::new(config);
    completer.add_witness(0, Value::Int(10));
    completer.add_witness(1, Value::Bool(true));

    let partial = Model::new();
    let _completed = completer.complete(&partial);

    // Check witnesses were used
    assert!(completer.stats().witnesses_used > 0);
}

#[test]
fn test_default_completion() {
    let config = CompletionConfig {
        strategy: CompletionStrategy::Default,
        default_int: 100,
        ..Default::default()
    };

    let completer = ModelCompleter::new(config);
    let default_val = completer.default_value();

    assert_eq!(default_val, Value::Int(100));
}
