//! `tests`: tests for `lsp`, kept in a file of their own so the
//! production file carries its invariants alone (engineering page §2.3).

use super::*;
use tower::ServiceExt;

#[tokio::test]
async fn test_a_panicking_request_is_answered_and_the_connection_serves_the_next_one() {
    // The boundary (ADR 0024): open a document carrying the sentinel, ask
    // for a hover on it, and the panic in the handler is one error response;
    // `shutdown` on the same service is then served.
    let (service, _socket) = LspService::new(NixieBackend::new);
    let mut service = PanicBoundary(service);
    let uri: Url = "file:///panic-test.smt2".parse().expect("a uri");

    // The protocol's handshake: a request before `initialize` is refused
    // with ServerNotInitialized, which is not the boundary under test.
    let initialize = Request::build("initialize")
        .id(0)
        .params(serde_json::json!({ "capabilities": {} }))
        .finish();
    service.ready().await.expect("ready");
    assert!(
        service
            .call(initialize)
            .await
            .expect("served")
            .expect("answered")
            .is_ok()
    );
    // (`initialized` is not sent: its handler logs through the client socket,
    // which nothing drains in this test and would block on the channel.)
    let open = Request::build("textDocument/didOpen")
        .params(serde_json::json!({
            "textDocument": { "uri": uri, "languageId": "smt2", "version": 0,
                              "text": format!("(set-logic QF_LIA) {PANIC_TEST_SENTINEL}") }
        }))
        .finish();
    service.ready().await.expect("ready");
    let answered = service.call(open).await.expect("served");
    assert!(answered.is_none(), "a notification is not answered");

    let hover = Request::build("textDocument/hover")
        .id(1)
        .params(serde_json::json!({
            "textDocument": { "uri": uri },
            "position": { "line": 0, "character": 0 }
        }))
        .finish();
    service.ready().await.expect("ready");
    let response = service
        .call(hover)
        .await
        .expect("served")
        .expect("a request is answered");
    let error = response.error().expect("the panic is an error response");
    assert_eq!(error.code, Error::internal_error().code);

    let shutdown = Request::build("shutdown").id(2).finish();
    service.ready().await.expect("ready");
    let response = service
        .call(shutdown)
        .await
        .expect("served")
        .expect("answered");
    assert!(response.is_ok(), "the next request is served: {response:?}");
}
