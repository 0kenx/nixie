//! Async utilities for WASM
//!
//! Provides utilities for yielding to the JavaScript event loop during
//! long-running operations, allowing the browser to remain responsive.

use wasm_bindgen::JsCast;
use wasm_bindgen::prelude::*;
use wasm_bindgen_futures::JsFuture;

/// Yield to the JavaScript event loop
///
/// This allows other tasks (like UI updates) to run before continuing.
/// Should be called periodically during long-running operations.
pub async fn yield_now() {
    // Use setTimeout with 0ms to yield to the event loop
    let promise = js_sys::Promise::resolve(&JsValue::NULL);
    let _ = JsFuture::from(promise).await;
}

/// Schedule `callback` to run after `timeout_ms` via the global
/// `setTimeout`.
///
/// Resolved through JS reflection (`globalThis.setTimeout`) rather than
/// `web_sys::Window::set_timeout_with_callback_and_timeout_and_arguments_0`
/// so it works both on the main thread and inside a Web Worker (there is
/// no `web_sys::Window` inside a worker's global scope). Returns the timer
/// id (pass to [`clear_timeout_global`] to cancel), or an `Err` if the
/// current JS global has no callable `setTimeout`.
pub fn set_timeout_global(
    callback: &Closure<dyn FnMut()>,
    timeout_ms: i32,
) -> Result<i32, JsValue> {
    let global = js_sys::global();
    let set_timeout = js_sys::Reflect::get(&global, &JsValue::from_str("setTimeout"))?;
    let set_timeout: js_sys::Function = set_timeout
        .dyn_into()
        .map_err(|_| JsValue::from_str("global `setTimeout` is not callable"))?;
    let result = set_timeout.call2(
        &global,
        callback.as_ref().unchecked_ref(),
        &JsValue::from_f64(f64::from(timeout_ms)),
    )?;
    result
        .as_f64()
        .map(|f| f as i32)
        .ok_or_else(|| JsValue::from_str("setTimeout did not return a numeric timer id"))
}

/// Cancel a timer previously scheduled by [`set_timeout_global`].
///
/// Silently does nothing if the current JS global has no `clearTimeout`
/// (rather than erroring) since callers use this defensively/best-effort
/// (e.g. "clear the timeout if the operation already finished").
pub fn clear_timeout_global(timer_id: i32) {
    let global = js_sys::global();
    if let Ok(clear_timeout) = js_sys::Reflect::get(&global, &JsValue::from_str("clearTimeout"))
        && let Some(clear_timeout) = clear_timeout.dyn_ref::<js_sys::Function>()
    {
        let _ = clear_timeout.call1(&global, &JsValue::from_f64(f64::from(timer_id)));
    }
}

#[cfg(test)]
mod tests;
