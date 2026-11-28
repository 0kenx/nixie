//! `tests`: tests for `worker_support`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_worker_message_type() {
    assert_eq!(WorkerMessageType::Init.name(), "init");
    assert_eq!(
        WorkerMessageType::from_str("execute"),
        Some(WorkerMessageType::Execute)
    );
    assert_eq!(WorkerMessageType::from_str("invalid"), None);
}

#[test]
fn test_worker_task() {
    let task = WorkerTask::new("task1".to_string(), "solve".to_string(), JsValue::NULL);

    assert_eq!(task.get_id(), "task1");
    assert_eq!(task.get_type(), "solve");
}

#[test]
#[cfg(target_arch = "wasm32")]
fn test_worker_pool() {
    let pool = WorkerPool::new(4);
    pool.init();

    assert_eq!(pool.worker_count, 4);
    assert_eq!(pool.queue_length(), 0);
}

#[test]
#[cfg(target_arch = "wasm32")]
fn test_worker_pool_submit() {
    let pool = WorkerPool::new(2);
    pool.init();

    let task = WorkerTask::new("task1".to_string(), "solve".to_string(), JsValue::NULL);

    pool.submit(task);
    assert_eq!(pool.queue_length(), 1);
}

#[test]
fn test_worker_handler() {
    let handler = WorkerHandler::new();
    assert_eq!(handler.tasks_processed(), 0);
}

// `WorkerHandler`'s cancellation plumbing delegates to a local-mode
// `CancellationToken` (pure `Rc<Cell<bool>>`, no JS calls) unless/until
// `attach_cancellation_buffer` is used, so this can run natively --
// unlike `handle_message`/`handle_solve` below, which build
// `js_sys::Object`/`JsValue` and therefore require a wasm32 JS host
// (see the empirical note in `async_utils`'s tests).
#[test]
fn test_worker_handler_cancellation_plumbing() {
    let handler = WorkerHandler::new();
    assert!(!handler.is_cancelled());

    handler.cancel();
    assert!(handler.is_cancelled());

    handler.reset_cancellation();
    assert!(!handler.is_cancelled());
}

#[test]
#[cfg(target_arch = "wasm32")]
fn test_handle_message_init_ready() {
    let mut handler = WorkerHandler::new();
    let msg = js_sys::Object::new();
    let _ = js_sys::Reflect::set(&msg, &"id".into(), &1.into());
    let _ = js_sys::Reflect::set(&msg, &"type".into(), &"init".into());

    let response = handler.handle_message(msg.into());
    let ty = js_sys::Reflect::get(&response, &"type".into())
        .ok()
        .and_then(|v| v.as_string());
    let status = js_sys::Reflect::get(&response, &"status".into())
        .ok()
        .and_then(|v| v.as_string());
    let id = js_sys::Reflect::get(&response, &"id".into())
        .ok()
        .and_then(|v| v.as_f64());
    assert_eq!(ty.as_deref(), Some("result"));
    assert_eq!(status.as_deref(), Some("ready"));
    assert_eq!(id, Some(1.0));
}

#[test]
#[cfg(target_arch = "wasm32")]
fn test_handle_message_unknown_type_is_error() {
    let mut handler = WorkerHandler::new();
    let msg = js_sys::Object::new();
    let _ = js_sys::Reflect::set(&msg, &"id".into(), &7.into());
    let _ = js_sys::Reflect::set(&msg, &"type".into(), &"bogus".into());

    let response = handler.handle_message(msg.into());
    let ty = js_sys::Reflect::get(&response, &"type".into())
        .ok()
        .and_then(|v| v.as_string());
    assert_eq!(ty.as_deref(), Some("error"));
}

#[test]
#[cfg(target_arch = "wasm32")]
fn test_handle_message_solve_end_to_end() {
    let mut handler = WorkerHandler::new();
    let msg = js_sys::Object::new();
    let _ = js_sys::Reflect::set(&msg, &"id".into(), &2.into());
    let _ = js_sys::Reflect::set(&msg, &"type".into(), &"solve".into());

    let data = js_sys::Object::new();
    let _ = js_sys::Reflect::set(&data, &"logic".into(), &"QF_LIA".into());
    let decls = js_sys::Array::new();
    let decl = js_sys::Object::new();
    let _ = js_sys::Reflect::set(&decl, &"name".into(), &"x".into());
    let _ = js_sys::Reflect::set(&decl, &"sort".into(), &"Int".into());
    decls.push(&decl);
    let _ = js_sys::Reflect::set(&data, &"declarations".into(), &decls);
    let assertions = js_sys::Array::new();
    assertions.push(&"(> x 0)".into());
    let _ = js_sys::Reflect::set(&data, &"assertions".into(), &assertions);
    let _ = js_sys::Reflect::set(&msg, &"data".into(), &data);

    let response = handler.handle_message(msg.into());
    let status = js_sys::Reflect::get(&response, &"status".into())
        .ok()
        .and_then(|v| v.as_string());
    assert_eq!(status.as_deref(), Some("sat"));
}

#[test]
#[cfg(target_arch = "wasm32")]
fn test_handle_solve_returns_cancelled_when_pre_cancelled() {
    // `handle_solve`'s very first check must short-circuit with
    // `status: "cancelled"` (not run any declarations/assertions/
    // check_sat) when the cooperative token is already cancelled.
    // Called directly (bypassing `handle_message`, which resets
    // cancellation at the start of its "solve" arm) to isolate this
    // specific guarantee.
    let mut handler = WorkerHandler::new();
    handler.cancel();

    let data = js_sys::Object::new();
    let _ = js_sys::Reflect::set(&data, &"logic".into(), &"QF_LIA".into());

    let result = handler.handle_solve(data.into());
    let status = js_sys::Reflect::get(&result, &"status".into())
        .ok()
        .and_then(|v| v.as_string());
    assert_eq!(status.as_deref(), Some("cancelled"));
}

#[test]
#[cfg(target_arch = "wasm32")]
fn test_handle_message_solve_resets_stale_cancellation() {
    // A cancellation left over from a *previous* solve must not leak
    // into the next one dispatched via `handle_message` -- otherwise
    // every solve after the first cancelled one would spuriously
    // report "cancelled" forever.
    let mut handler = WorkerHandler::new();
    handler.cancel();
    assert!(handler.is_cancelled());

    let msg = js_sys::Object::new();
    let _ = js_sys::Reflect::set(&msg, &"id".into(), &4.into());
    let _ = js_sys::Reflect::set(&msg, &"type".into(), &"solve".into());
    let data = js_sys::Object::new();
    let _ = js_sys::Reflect::set(&data, &"logic".into(), &"QF_LIA".into());
    let _ = js_sys::Reflect::set(&msg, &"data".into(), &data);

    let response = handler.handle_message(msg.into());
    let status = js_sys::Reflect::get(&response, &"status".into())
        .ok()
        .and_then(|v| v.as_string());
    assert_ne!(status.as_deref(), Some("cancelled"));
    assert!(!handler.is_cancelled());
}
