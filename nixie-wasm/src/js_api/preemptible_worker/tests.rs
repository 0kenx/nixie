//! `tests`: tests for `preemptible_worker`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_solve_without_worker_does_not_panic() {
    // `new()` always spawns a worker; simulate the "worker missing"
    // guard path (e.g. after a failed respawn) by clearing the
    // private `worker` field directly -- `tests` is a child module of
    // `preemptible_worker`, so it can see private fields.
    let solver = PreemptibleSolver::new(
        "./nixie_wasm.js".to_string(),
        "./nixie_wasm_bg.wasm".to_string(),
    )
    .expect("worker spawn should succeed in a JS host with Worker/Blob/Url support");
    if let Some(w) = solver.worker.borrow_mut().take() {
        w.terminate();
    }
    assert!(!solver.is_ready());

    // `solve()` with no worker must construct and return a rejected
    // promise rather than hang or panic.
    let _ = solver.solve("(check-sat)".to_string());
}

#[test]
fn test_reject_all_pending_clears_map() {
    let pending: Rc<RefCell<HashMap<u32, PendingCall>>> = Rc::new(RefCell::new(HashMap::new()));
    let promise = Promise::new(&mut |resolve, reject| {
        pending.borrow_mut().insert(
            0,
            PendingCall {
                resolve,
                reject,
                timer_id: None,
            },
        );
    });
    let _ = promise;
    assert_eq!(pending.borrow().len(), 1);
    reject_all_pending(&pending, "test teardown");
    assert!(pending.borrow().is_empty());
}

#[test]
fn test_spawn_worker_into_populates_slots() {
    let worker: Rc<RefCell<Option<web_sys::Worker>>> = Rc::new(RefCell::new(None));
    let on_message: Rc<RefCell<Option<OnMessageClosure>>> = Rc::new(RefCell::new(None));
    let on_error: Rc<RefCell<Option<OnErrorClosure>>> = Rc::new(RefCell::new(None));
    let pending: Rc<RefCell<HashMap<u32, PendingCall>>> = Rc::new(RefCell::new(HashMap::new()));

    let result = spawn_worker_into(
        &worker,
        &on_message,
        &on_error,
        &pending,
        "./nixie_wasm.js",
        "./nixie_wasm_bg.wasm",
    );
    assert!(result.is_ok());
    assert!(worker.borrow().is_some());
    assert!(on_message.borrow().is_some());
    assert!(on_error.borrow().is_some());

    // Clean up the spawned worker so the test does not leak a
    // background thread.
    if let Some(w) = worker.borrow_mut().take() {
        w.terminate();
    }
}
