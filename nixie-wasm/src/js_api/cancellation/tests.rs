//! `tests`: tests for `cancellation`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

// ======== Local mode: pure Rust (`Rc<Cell<bool>>`), no JS host required ========

#[test]
fn test_local_token_default_not_cancelled() {
    let token = CancellationToken::new();
    assert!(!token.is_cancelled());
}

#[test]
fn test_local_token_cancel_and_reset() {
    let token = CancellationToken::new();
    token.cancel();
    assert!(token.is_cancelled());
    token.reset();
    assert!(!token.is_cancelled());
}

#[test]
fn test_local_token_clone_shares_state() {
    // A clone must observe cancellation requested via the original --
    // this is the same-thread "handle to shared flag" contract that
    // `WorkerHandler` and `PreemptibleSolver` rely on internally.
    let token = CancellationToken::new();
    let clone = token.clone();
    assert!(!clone.is_cancelled());
    token.cancel();
    assert!(clone.is_cancelled());
}

#[test]
fn test_local_token_is_not_shared() {
    let token = CancellationToken::new();
    assert!(!token.is_shared());
    assert!(token.buffer().is_none());
}

#[test]
fn test_default_impl_matches_new() {
    let token = CancellationToken::default();
    assert!(!token.is_cancelled());
    assert!(!token.is_shared());
}

// -- Shared mode: touches `js_sys::SharedArrayBuffer`/`Atomics`, which
// panic outside a wasm32 + JS host runtime (verified empirically: see
// `async_utils` test comments). Gated exactly like the existing
// `WorkerPool` tests in `js_api::worker_support`.

#[test]
#[cfg(target_arch = "wasm32")]
fn test_shared_array_buffer_supported_does_not_panic() {
    // Availability depends on the JS host's cross-origin-isolation
    // state; only "does not panic" is asserted here.
    let _ = CancellationToken::shared_array_buffer_supported();
}

#[test]
#[cfg(target_arch = "wasm32")]
fn test_shared_token_round_trips_when_supported() {
    if !CancellationToken::shared_array_buffer_supported() {
        return;
    }
    let token = match CancellationToken::new_shared() {
        Ok(t) => t,
        Err(_) => return,
    };
    assert!(token.is_shared());
    assert!(!token.is_cancelled());

    let buffer = token.buffer().expect("shared token must expose a buffer");
    let attached = CancellationToken::from_buffer(buffer);
    assert!(!attached.is_cancelled());

    token.cancel();
    assert!(
        attached.is_cancelled(),
        "a write through one handle to the SharedArrayBuffer must be \
             visible through another handle attached to the same buffer"
    );

    attached.reset();
    assert!(!token.is_cancelled());
}
