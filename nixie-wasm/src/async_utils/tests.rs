//! `tests`: tests for `async_utils`, kept in a file of their own so the
//! production module holds no test code (issue #64).

#[cfg(target_arch = "wasm32")]
use super::*;

// `set_timeout_global`/`clear_timeout_global` call real JS
// globals (`performance`, `setTimeout`) and panic if invoked outside a
// wasm32 + JS host runtime (verified empirically: js-sys aborts with
// "cannot call wasm-bindgen imported functions on non-wasm targets").
// Gated exactly like the existing `WorkerPool` tests in
// `js_api::worker_support`; run via a wasm32 JS test harness.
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
