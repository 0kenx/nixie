//! `tests`: tests for `server`, kept in a file of their own so the
//! production module holds no test code (issue #64).

use super::*;
use axum::body::{Body, to_bytes};
use axum::http::Request;
use tower::ServiceExt;

#[test]
fn test_determine_status() {
    assert_eq!(determine_status(&["sat".to_string()]), "sat");
    assert_eq!(determine_status(&["unsat".to_string()]), "unsat");
    assert_eq!(determine_status(&["unknown".to_string()]), "unknown");
    assert_eq!(determine_status(&["SAT".to_string()]), "sat");
}

#[test]
fn test_parse_define_fun() {
    let result = parse_define_fun("(define-fun x () Int 42)");
    assert!(result.is_some());
    let (name, value) = result.expect("test operation should succeed");
    assert_eq!(name, "x");
    assert_eq!(value, "42");
}

#[test]
fn test_parse_define_fun_skips_a_function_interpretation() {
    // `#P2b-34` made `(get-model)` print an interpretation for every
    // declared function.  Those lines carry a parameter list and a term
    // body, and name no variable -- the naive "last token" reading would
    // have bound `f` to the `ite`'s else-branch.
    let line = "  (define-fun f ((x!0 (_ BitVec 8))) (_ BitVec 8)                     (ite (= x!0 #x01) #x07 #x00))";
    assert!(parse_define_fun(line).is_none());
    // The constant form on the same model block is still read.
    let result = parse_define_fun("  (define-fun x () Int 42)");
    assert_eq!(
        result,
        Some(("x".to_string(), "42".to_string())),
        "a zero-arity define-fun is a variable binding"
    );
}

#[test]
fn test_extract_model_from_multiline_model_block() {
    // `(get-model)` returns its whole block as ONE string with embedded
    // newlines, e.g. via `Context::format_model`. `extract_model` must
    // still find the bindings inside it.
    let output = vec!["(model\n\n  (define-fun p () Bool true)\n)".to_string()];
    let model = extract_model(&output).expect("should find a binding");
    assert_eq!(model.get("p"), Some(&"true".to_string()));
}

#[test]
fn test_find_error_line() {
    assert_eq!(find_error_line(&["sat".to_string()]), None);
    assert_eq!(
        find_error_line(&["(error \"bad\")".to_string()]),
        Some("(error \"bad\")".to_string())
    );
}

async fn body_json<T: for<'de> Deserialize<'de>>(response: axum::response::Response) -> T {
    let bytes = to_bytes(response.into_body(), usize::MAX)
        .await
        .expect("read body");
    serde_json::from_slice(&bytes).expect("valid json")
}

#[tokio::test]
async fn test_check_sat_with_declarations_does_not_error() {
    // Previously, assertions referencing any variable would fail to
    // parse because no declarations were ever sent, and that failure
    // was masked as "unknown" rather than surfaced as an error.
    let app = create_router();
    let body = serde_json::json!({
        "declarations": ["(declare-const x Int)"],
        "assertions": ["(> x 0)"]
    });
    let request = Request::builder()
        .method("POST")
        .uri("/check-sat")
        .header("content-type", "application/json")
        .body(Body::from(serde_json::to_vec(&body).expect("serialize")))
        .expect("build request");
    let response = app.oneshot(request).await.expect("request should succeed");
    assert_eq!(response.status(), StatusCode::OK);
    let parsed: CheckSatResponse = body_json(response).await;
    assert_eq!(parsed.result, "sat");
    assert!(parsed.error.is_none());
}

#[tokio::test]
async fn test_check_sat_undeclared_variable_is_a_real_error_not_unknown() {
    let app = create_router();
    // No declarations at all: `x` is undeclared.
    let body = serde_json::json!({
        "assertions": ["(> x 0)"]
    });
    let request = Request::builder()
        .method("POST")
        .uri("/check-sat")
        .header("content-type", "application/json")
        .body(Body::from(serde_json::to_vec(&body).expect("serialize")))
        .expect("build request");
    let response = app.oneshot(request).await.expect("request should succeed");
    assert_eq!(response.status(), StatusCode::BAD_REQUEST);
    let parsed: CheckSatResponse = body_json(response).await;
    assert_eq!(parsed.result, "error");
    assert!(parsed.error.is_some());
}

#[tokio::test]
async fn test_model_is_isolated_per_session() {
    let app = create_router();

    // Client A solves a SAT problem under session "a".
    let solve_a = serde_json::json!({
        "script": "(declare-const p Bool)\n(assert p)\n(check-sat)\n",
        "session_id": "session-a"
    });
    let request = Request::builder()
        .method("POST")
        .uri("/solve")
        .header("content-type", "application/json")
        .body(Body::from(serde_json::to_vec(&solve_a).expect("serialize")))
        .expect("build request");
    let response = app.clone().oneshot(request).await.expect("request ok");
    assert_eq!(response.status(), StatusCode::OK);

    // Client B, under a *different* session, has solved nothing yet.
    let model_b = serde_json::json!({ "session_id": "session-b" });
    let request = Request::builder()
        .method("POST")
        .uri("/model")
        .header("content-type", "application/json")
        .body(Body::from(serde_json::to_vec(&model_b).expect("serialize")))
        .expect("build request");
    let response = app.clone().oneshot(request).await.expect("request ok");
    let parsed: ModelResponse = body_json(response).await;
    // Client B must NOT see client A's model.
    assert!(!parsed.available);

    // Client A can still retrieve its own model under its own session.
    let model_a = serde_json::json!({ "session_id": "session-a" });
    let request = Request::builder()
        .method("POST")
        .uri("/model")
        .header("content-type", "application/json")
        .body(Body::from(serde_json::to_vec(&model_a).expect("serialize")))
        .expect("build request");
    let response = app.oneshot(request).await.expect("request ok");
    let parsed: ModelResponse = body_json(response).await;
    assert!(parsed.available);
}

#[tokio::test]
async fn test_a_panicking_request_is_answered_and_the_server_serves_the_next_one() {
    // The boundary (ADR 0024): a handler that panics is one failed request,
    // not a dead server. `create_router` carries the test route only under
    // `cfg(test)`.
    let app = create_router();
    let request = Request::builder()
        .method("POST")
        .uri("/test-panic")
        .body(Body::empty())
        .expect("build request");
    let response = app
        .clone()
        .oneshot(request)
        .await
        .expect("the boundary answers");
    assert_eq!(response.status(), StatusCode::INTERNAL_SERVER_ERROR);
    let parsed: serde_json::Value = body_json(response).await;
    let error = parsed["error"].as_str().expect("an error text");
    assert!(
        error.starts_with("internal: ") && error.contains("deliberate panic"),
        "the panic's message is carried: {error}"
    );
    // The same router serves the next request.
    let request = Request::builder()
        .method("GET")
        .uri("/health")
        .body(Body::empty())
        .expect("build request");
    let response = app.oneshot(request).await.expect("request ok");
    assert_eq!(response.status(), StatusCode::OK);
}
