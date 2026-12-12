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

/// POST `body` to `uri` and return the response.
async fn post(app: axum::Router, uri: &str, body: serde_json::Value) -> axum::response::Response {
    let request = Request::builder()
        .method("POST")
        .uri(uri)
        .header("content-type", "application/json")
        .body(Body::from(serde_json::to_vec(&body).expect("serialize")))
        .expect("build request");
    app.oneshot(request).await.expect("request should succeed")
}

/// Pigeonhole as a QF_UF goal: `pigeons > holes`, UNSAT, as plain clauses.
/// (8,7) is a search of tens of milliseconds; (10,9) one of seconds – far
/// past any budget the `timeout_ms` tests hand it.
fn boolean_pigeonhole(pigeons: usize, holes: usize) -> String {
    let mut script = String::from("(set-logic QF_UF)\n");
    for p in 0..pigeons {
        for h in 0..holes {
            script.push_str(&format!("(declare-const p{p}_{h} Bool)\n"));
        }
    }
    for p in 0..pigeons {
        let some: Vec<String> = (0..holes).map(|h| format!("p{p}_{h}")).collect();
        script.push_str(&format!("(assert (or {}))\n", some.join(" ")));
    }
    for h in 0..holes {
        for a in 0..pigeons {
            for b in (a + 1)..pigeons {
                script.push_str(&format!("(assert (or (not p{a}_{h}) (not p{b}_{h})))\n"));
            }
        }
    }
    script
}

/// A `timeout_ms` reaches the solver: a search of seconds answers `unknown`
/// within its 100 ms budget, on each endpoint that takes the field (issue
/// #144: they used to be deserialized and dropped).
#[tokio::test]
async fn test_timeout_ms_ends_a_long_search_with_unknown_on_every_endpoint() {
    let app = create_router();
    let long = format!("{}(check-sat)", boolean_pigeonhole(10, 9));
    for (uri, field) in [("/solve", "script"), ("/check-sat", "script")] {
        let started = std::time::Instant::now();
        let response = post(
            app.clone(),
            uri,
            serde_json::json!({ field: long, "timeout_ms": 100 }),
        )
        .await;
        assert_eq!(response.status(), StatusCode::OK, "{uri}");
        let status = match body_json::<serde_json::Value>(response).await {
            value if uri == "/solve" => value["status"].as_str().unwrap_or_default().to_string(),
            value => value["result"].as_str().unwrap_or_default().to_string(),
        };
        assert_eq!(status, "unknown", "{uri}: a spent budget answers unknown");
        assert!(
            started.elapsed() < std::time::Duration::from_secs(3),
            "{uri}: the budget bounds the search, not the patience of the client"
        );
    }

    // Time out in the optimizer's first feasibility probe.
    let long = long.replace("(set-logic QF_UF)", "(declare-const x Int)(assert (> x 0))");
    let started = std::time::Instant::now();
    let response = post(
        app,
        "/optimize",
        serde_json::json!({ "script": long, "objective": "x", "timeout_ms": 100 }),
    )
    .await;
    let parsed: serde_json::Value = body_json(response).await;
    assert_eq!(parsed["status"], "unknown", "/optimize");
    assert!(started.elapsed() < std::time::Duration::from_secs(3));
}

/// No `timeout_ms`, and a `0`, leave the solver unbounded: the same instance
/// is refuted.
#[tokio::test]
async fn test_no_timeout_and_a_zero_timeout_are_unbounded() {
    let app = create_router();
    let script = boolean_pigeonhole(8, 7);
    for body in [
        serde_json::json!({ "script": script }),
        serde_json::json!({ "script": script, "timeout_ms": 0 }),
    ] {
        let response = post(app.clone(), "/check-sat", body).await;
        let parsed: CheckSatResponse = body_json(response).await;
        assert_eq!(parsed.result, "unsat");
        assert!(parsed.error.is_none());
    }
}

/// A budget the search does not need changes no answer.
#[tokio::test]
async fn test_a_generous_timeout_ms_changes_no_answer() {
    let app = create_router();
    let response = post(
        app,
        "/solve",
        serde_json::json!({
            "script": "(declare-const x Int)(assert (and (> x 2) (< x 5)))(check-sat)",
            "timeout_ms": 5_000
        }),
    )
    .await;
    let parsed: serde_json::Value = body_json(response).await;
    assert_eq!(parsed["status"], "sat", "{parsed}");
    assert!(parsed.get("error").is_none(), "{parsed}");
}

/// The request's budget is a leading `(set-option :timeout N)`: a script's
/// own option takes over from where it appears.
#[tokio::test]
async fn test_a_scripts_own_timeout_option_takes_over() {
    let app = create_router();
    let response = post(
        app,
        "/solve",
        serde_json::json!({
            "script": format!("{}(set-option :timeout 0)(check-sat)", boolean_pigeonhole(8, 7)),
            "timeout_ms": 1
        }),
    )
    .await;
    let parsed: serde_json::Value = body_json(response).await;
    assert_eq!(
        parsed["status"], "unsat",
        "the script lifted the request's budget"
    );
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

#[tokio::test]
async fn test_horn_route_on_solve_and_check_sat() {
    let app = create_router();
    let horn_safe = "(set-logic HORN)
(declare-fun Inv (Int) Bool)
(assert (forall ((x Int)) (=> (= x 0) (Inv x))))
(assert (forall ((x Int) (y Int)) (=> (and (Inv x) (< x 10) (= y (+ x 1))) (Inv y))))
(assert (forall ((x Int)) (=> (and (Inv x) (> x 10)) false)))
(check-sat)";
    let response = post(
        app.clone(),
        "/solve",
        serde_json::json!({ "script": horn_safe, "timeout_ms": 5_000 }),
    )
    .await;
    assert_eq!(response.status(), StatusCode::OK);
    let parsed: serde_json::Value = body_json(response).await;
    assert_eq!(parsed["status"], "sat", "{parsed}");

    let response = post(
        app,
        "/check-sat",
        serde_json::json!({
            "script": horn_safe.replace("(> x 10)", "(= x 10)"),
            "timeout_ms": 5_000
        }),
    )
    .await;
    assert_eq!(response.status(), StatusCode::OK);
    let parsed: CheckSatResponse = body_json(response).await;
    assert_eq!(parsed.result, "unsat");
    assert!(parsed.error.is_none());
}

#[tokio::test]
async fn optimize_returns_a_witness_for_both_directions_and_expressions() {
    let app = create_router();
    let script = "(declare-const x Int)(assert (> x 5))(assert (< x 20))";
    for (direction, objective, suffix, value, x) in [
        ("minimize", "x", "(check-sat)", "6", "6"),
        ("maximize", "x", "(check-sat)", "19", "19"),
        ("minimize", "(+ x 2)", "", "8", "6"),
        (
            "maximize",
            "(f x)",
            "(define-fun f ((a Int)) Int (+ a 1))",
            "20",
            "19",
        ),
    ] {
        let response = post(
            app.clone(),
            "/optimize",
            serde_json::json!({
                "script": format!("{script}{suffix}"), "direction":direction, "objective":objective,
            }),
        )
        .await;
        let result: serde_json::Value = body_json(response).await;
        assert_eq!(result["status"], "optimal", "{result}");
        assert_eq!(result["optimal_value"], value, "{result}");
        assert_eq!(result["model"]["x"], x, "{result}");
        let cached: ModelResponse =
            body_json(post(app.clone(), "/model", serde_json::json!({})).await).await;
        assert_eq!(cached.model.expect("stored optimizer model")["x"], x);
    }
}

#[tokio::test]
async fn optimize_distinguishes_infeasible_unbounded_and_invalid_input() {
    let app = create_router();
    for (script, expected) in [
        ("(declare-const x Int)(assert false)", "unsat"),
        ("(declare-const x Int)(assert (< x 0))", "unbounded"),
    ] {
        let response = post(
            app.clone(),
            "/optimize",
            serde_json::json!({"script":script, "objective":"x"}),
        )
        .await;
        let result: serde_json::Value = body_json(response).await;
        assert_eq!(result["status"], expected, "{result}");
        assert!(result.get("model").is_none() && result.get("optimal_value").is_none());
    }
    for (direction, objective) in [
        ("minimum", "x"),
        ("minimize", "unknown_name"),
        ("minimize", "x (check-sat)"),
        ("maximize", "(> x 2)"),
    ] {
        let response = post(
            app.clone(),
            "/optimize",
            serde_json::json!({
                "script":"(declare-const x Int)", "direction": direction, "objective": objective,
            }),
        )
        .await;
        assert_eq!(response.status(), StatusCode::BAD_REQUEST);
        let result: serde_json::Value = body_json(response).await;
        assert_eq!(result["status"], "error", "{result}");
    }
}

/// A single-thread runtime must still poll the handler's owner. Observe the
/// worker's verdict separately so detaching a still-running worker fails too.
#[tokio::test]
async fn dropping_handler_interrupts_worker_and_releases_session() {
    use tokio::sync::oneshot;
    use tokio::time::{Duration, timeout};
    let session = Arc::new(Session::default());
    let script = format!("{}(check-sat)", boolean_pigeonhole(11, 10));
    let (started, ready) = oneshot::channel();
    let (finished, verdict) = oneshot::channel();
    let request = tokio::spawn(run_search(session.clone(), move |flag| {
        started.send(()).expect("announce worker");
        let (response, last) = solve(&script, None, Some(10_000), flag);
        let _ = finished.send(response.status);
        (StatusCode::OK.into_response(), last)
    }));
    ready.await.expect("worker running");
    tokio::time::sleep(Duration::from_millis(50)).await;
    assert!(session.try_lock().is_err());
    request.abort();
    assert!(request.await.expect_err("handler cancelled").is_cancelled());
    assert!(session.try_lock().expect("retry can start").is_none());
    let result = timeout(Duration::from_secs(3), verdict)
        .await
        .expect("search stopped")
        .expect("worker verdict");
    assert_eq!(result, "unknown");
}

#[tokio::test]
async fn optimize_returns_feasible_value_when_improvement_times_out() {
    // x = 0 trivially satisfies every clause. Proving that no smaller x
    // works requires refuting the pigeonhole instance.
    let script = boolean_pigeonhole(11, 10)
        .replace(
            "(set-logic QF_UF)",
            "(declare-const x Int)(assert (<= x 0))",
        )
        .replace("(assert (or ", "(assert (or (>= x 0) ");
    let response = post(
        create_router(),
        "/optimize",
        serde_json::json!({
            "script": script, "objective": "x", "timeout_ms": 500,
        }),
    )
    .await;
    let result: serde_json::Value = body_json(response).await;
    assert_eq!(result["status"], "sat", "{result}");
    assert_eq!(result["optimal_value"], "0");
    assert_eq!(result["model"]["x"], "0");
}

#[tokio::test]
async fn optimize_projects_nullary_definitions_and_respects_scope() {
    let response = post(create_router(), "/optimize", serde_json::json!({
        "script": "(declare-const x Int)(define-fun y () Int (+ x 1))(assert (> x 5))(push)(assert false)(pop)(check-sat)",
        "objective": "y"
    })).await;
    let result: serde_json::Value = body_json(response).await;
    assert_eq!(result["status"], "optimal", "{result}");
    assert_eq!(result["optimal_value"], "7");
    assert_eq!(result["model"]["x"], "6");
    assert_eq!(result["model"]["y"], "7");
}
