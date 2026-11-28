//! `tests`: tests for `async_utils`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_yield_periodic_counter() {
    let mut counter = 0;

    // First call should not trigger yield
    assert_eq!(counter, 0);

    // Increment counter
    for i in 1..=10 {
        counter += 1;
        if counter >= 5 {
            // Would yield here and reset counter
            assert_eq!(i, 5);
            break;
        }
    }
    // Counter was at 5 when we broke
    assert_eq!(counter, 5);
}

#[test]
fn test_cancellable() {
    let (flag, cancel) = create_cancellable();
    assert!(!is_cancelled(&flag));

    cancel();
    assert!(is_cancelled(&flag));
}

// `now_ms`/`set_timeout_global`/`clear_timeout_global` call real JS
// globals (`performance`, `setTimeout`) and panic if invoked outside a
// wasm32 + JS host runtime (verified empirically: js-sys aborts with
// "cannot call wasm-bindgen imported functions on non-wasm targets").
// Gated exactly like the existing `WorkerPool` tests in
// `js_api::worker_support`; run via a wasm32 JS test harness.
#[test]
#[cfg(target_arch = "wasm32")]
fn test_now_ms_does_not_panic() {
    // No real browser `performance` exists in a bare wasm32 test
    // harness, so this exercises the "unavailable -> 0.0" fallback
    // path without erroring.
    let t = now_ms();
    assert!(t >= 0.0);
}

#[test]
#[cfg(target_arch = "wasm32")]
fn test_set_timeout_global_does_not_panic() {
    // Whether a `setTimeout` global exists depends on the JS host
    // running this wasm32 test binary (browsers/Node have it; a bare
    // wasmtime harness may not) -- the contract under test is "never
    // panics regardless", not a specific Ok/Err outcome. Clear the
    // timer immediately on success so the callback can never fire
    // after this closure (and the test process) has gone away.
    let cb = Closure::once(|| {});
    if let Ok(id) = set_timeout_global(&cb, 0) {
        clear_timeout_global(id);
    }
}
