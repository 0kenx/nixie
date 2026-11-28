//! `tests`: tests for `streaming`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_data_chunk() {
    let chunk = DataChunk::new(vec![1, 2, 3, 4], 0);
    assert_eq!(chunk.size(), 4);
    assert_eq!(chunk.sequence(), 0);
    assert!(!chunk.is_last());
}

#[test]
fn test_data_chunk_last() {
    let chunk = DataChunk::new(vec![1, 2, 3], 0).mark_last();
    assert!(chunk.is_last());
}

#[test]
fn test_data_chunk_progress() {
    let chunk = DataChunk::new(vec![1, 2], 2).with_total(10);
    assert_eq!(chunk.progress(), Some(20.0));
}

#[test]
fn test_model_entry() {
    let entry = ModelEntry::new("x".to_string(), "42".to_string(), "Int".to_string());

    assert_eq!(entry.get_name(), "x");
    assert_eq!(entry.get_value(), "42");
    assert_eq!(entry.get_sort(), "Int");
}

#[test]
fn test_stream_controller() {
    let controller = StreamController::new(10);

    let chunk1 = DataChunk::new(vec![1, 2, 3], 0);
    let chunk2 = DataChunk::new(vec![4, 5, 6], 1);

    assert!(controller.enqueue(chunk1));
    assert!(controller.enqueue(chunk2));

    assert_eq!(controller.buffer_length(), 2);
    assert_eq!(controller.total_bytes(), 6);
}

#[test]
fn test_stream_controller_backpressure() {
    let controller = StreamController::new(2);

    controller.enqueue(DataChunk::new(vec![1], 0));
    controller.enqueue(DataChunk::new(vec![2], 1));

    // Buffer full, should return false
    assert!(!controller.enqueue(DataChunk::new(vec![3], 2)));
}

#[test]
fn test_stream_controller_dequeue() {
    let controller = StreamController::new(10);

    controller.enqueue(DataChunk::new(vec![1, 2], 0));
    controller.enqueue(DataChunk::new(vec![3, 4], 1));

    let chunk = controller.dequeue().expect("test operation should succeed");
    assert_eq!(chunk.sequence(), 0);
    assert_eq!(controller.buffer_length(), 1);
}

#[test]
fn test_result_aggregator() {
    let mut aggregator = ResultAggregator::new();

    aggregator.add_chunk(DataChunk::new(vec![1, 2, 3], 0));
    aggregator.add_chunk(DataChunk::new(vec![4, 5], 1));

    assert_eq!(aggregator.chunk_count(), 2);
    assert_eq!(aggregator.total_size(), 5);
}

#[test]
fn test_streaming_solver() {
    let solver = StreamingSolver::new();
    assert_eq!(solver.chunk_size, 4096);
}

// NOTE on test setup below: `WasmSolver`/`StreamingSolver`'s public
// `declareConst()` (a direct `Context::declare_const` call) and a
// *separate* subsequent `assertFormula()` call (which reparses via
// `Context::execute_script`) do not currently compose -- each
// `execute_script` call gets a brand-new `nixie_core` parser whose
// declared-symbol table starts empty, so a symbol declared outside
// that same script/parse is reported as "unknown constant or
// symbol". This is a pre-existing defect in `nixie-core`'s
// parser/`nixie-solver::Context::execute_script` (outside this
// package's owned files), not something introduced or fixed here.
// To keep these tests focused on `next_model_entry`/cache-invalidation
// behavior rather than tripping over that unrelated bug, fixture
// declare+assert pairs are issued together in a single
// `execute_script` call via the (module-private, so accessible from
// this same-module `tests` submodule) `ctx` field.

#[test]
fn test_next_model_entry_streams_real_entries() {
    let mut solver = StreamingSolver::new();
    solver.set_logic("QF_LIA");
    solver
        .ctx
        .execute_script("(declare-const x Int)(declare-const y Int)(assert (> x 0))")
        .expect("setup script");
    assert_eq!(solver.check_sat(), "sat");

    let mut names = Vec::new();
    while let Some(entry) = solver.next_model_entry() {
        names.push(entry.get_name());
    }
    // Both declared variables must show up in the streamed model.
    names.sort();
    assert_eq!(names, vec!["x", "y"]);

    // Exhausted: further calls yield None instead of looping/panicking.
    assert!(solver.next_model_entry().is_none());
}

#[test]
fn test_next_model_entry_none_without_sat_model() {
    let solver = StreamingSolver::new();
    assert!(solver.next_model_entry().is_none());
}

#[test]
fn test_next_model_entry_invalidated_by_new_assertion() {
    let mut solver = StreamingSolver::new();
    solver.set_logic("QF_LIA");
    solver
        .ctx
        .execute_script("(declare-const x Int)(assert (> x 0))")
        .expect("setup script");
    assert_eq!(solver.check_sat(), "sat");

    // Partially consume the stream, then mutate solver state through
    // the real public API (this is what's actually under test: that
    // `declareConst` invalidates a cached/in-progress model stream).
    assert!(solver.next_model_entry().is_some());
    solver.declare_const("z", "Bool").expect("declare z");

    // A stale cursor/model must not leak across the state change: the
    // cache must be re-derived (via a fresh checkSat) rather than
    // silently resuming a defunct iteration.
    assert_eq!(solver.check_sat(), "sat");
    assert!(solver.next_model_entry().is_some());
}

#[test]
fn test_start_model_stream_returns_connected_controller() {
    let mut solver = StreamingSolver::new();
    let controller = solver.start_model_stream();

    // The controller stored internally must be the *same* shared
    // state as the one handed back to the caller: enqueueing on the
    // internal controller must be observable through the returned
    // handle.
    solver
        .controller
        .as_ref()
        .expect("controller stored")
        .enqueue(DataChunk::new(vec![1, 2, 3], 0));

    assert_eq!(controller.buffer_length(), 1);
    let chunk = controller
        .dequeue()
        .expect("chunk visible via returned handle");
    assert_eq!(chunk.sequence(), 0);
}
