//! `tests`: tests for `worker_glue`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;

#[test]
fn test_bootstrap_embeds_both_urls() {
    let js = generate_worker_bootstrap_js("./nixie_wasm.js", "./nixie_wasm_bg.wasm");
    assert!(js.contains("./nixie_wasm.js"), "missing glue URL");
    assert!(
        js.contains("./nixie_wasm_bg.wasm"),
        "missing wasm binary URL"
    );
}

#[test]
fn test_bootstrap_uses_importscripts_and_handle_message() {
    let js = generate_worker_bootstrap_js("a.js", "a_bg.wasm");
    assert!(
        js.contains("importScripts("),
        "must use classic-worker loading"
    );
    assert!(
        js.contains("h.handleMessage(msg)"),
        "must dispatch through WorkerHandler::handle_message"
    );
    assert!(js.contains("new WorkerHandler()"));
}

#[test]
fn test_bootstrap_documents_hard_vs_cooperative_timeout() {
    let js = generate_worker_bootstrap_js("a.js", "a_bg.wasm");
    assert!(
        js.contains("COOPERATIVE"),
        "must call out that in-script cancellation is cooperative only"
    );
    assert!(
        js.contains("terminate()"),
        "must point to the hard-preemption mechanism"
    );
}

#[test]
fn test_bootstrap_escapes_url_with_special_characters() {
    // URLs can legitimately contain query strings; make sure the
    // generated script stays syntactically valid JS (the embedded
    // strings must be properly quoted/escaped, not string-concatenated
    // in a way that could break out of the literal).
    let js = generate_worker_bootstrap_js("./pkg/a.js?v=1", "./pkg/a_bg.wasm?v=1");
    assert!(js.contains(r#"importScripts("./pkg/a.js?v=1")"#));
    assert!(js.contains(r#"init("./pkg/a_bg.wasm?v=1")"#));
}
