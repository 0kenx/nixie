//! REST API Server for Nixie SMT Solver
//!
//! Provides HTTP REST API endpoints for the SMT solver:
//! - POST /solve - Submit SMT-LIB2 script and get result
//! - POST /check-sat - Quick check-sat endpoint
//! - GET /health - Health check endpoint
//! - GET /version - Get solver version
//! - POST /model - Get model after SAT result
//! - POST /optimize - Minimize or maximize an arithmetic objective
//!
//! # Session isolation
//!
//! All state-bearing requests (`/solve`, `/check-sat`, `/model`,
//! `/optimize`) accept an optional `session_id` string. Each distinct
//! `session_id` gets its own last-result slot, so
//! concurrent clients using different session ids cannot observe or clobber
//! each other's solver state. Clients that omit `session_id` all share a
//! single `"default"` session -- this reproduces the older, unisolated
//! behavior for backward compatibility, so it still has the pre-existing
//! cross-client race if multiple unlabeled clients hit the server
//! concurrently. Clients that need isolation must supply a stable, unique
//! `session_id` themselves.

use std::collections::HashMap;
use std::panic::AssertUnwindSafe;
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};
use std::time::Instant;

use axum::{
    Json, Router,
    extract::Request,
    extract::State,
    http::StatusCode,
    middleware::{Next, from_fn},
    response::IntoResponse,
    response::Response,
    routing::{get, post},
};
use futures_util::FutureExt;
use nixie_core::smtlib::Printer;
use nixie_solver::{Context, OptimizationResult, Optimizer};
use serde::{Deserialize, Serialize};
use tokio::sync::Mutex;
use tower_http::cors::{Any, CorsLayer};

fn default_session_id() -> String {
    "default".to_string()
}

type Bindings = HashMap<String, String>;
type Session = Mutex<Option<LastResult>>;

/// Server state shared across all requests
pub struct ServerState {
    /// Sessions, keyed by client-supplied `session_id` (see module docs).
    sessions: Mutex<HashMap<String, Arc<Session>>>,
}

/// Look up (creating if necessary) the session for `session_id`.
async fn session_for(state: &ServerState, session_id: &str) -> Arc<Session> {
    let mut sessions = state.sessions.lock().await;
    Arc::clone(sessions.entry(session_id.to_string()).or_default())
}

/// Stores the last solving result for model retrieval
struct LastResult {
    status: String,
    model: Option<Bindings>,
}

/// Request body for /solve endpoint
#[derive(Debug, Deserialize)]
pub struct SolveRequest {
    /// SMT-LIB2 script to solve
    pub script: String,
    /// Optional logic to use (e.g., "QF_LIA", "QF_BV")
    #[serde(default)]
    pub logic: Option<String>,
    /// Optional wall-clock budget in milliseconds for each `check-sat` of
    /// the script. It is handed to the solver as a leading
    /// `(set-option :timeout N)` would be: read inside the search and in the
    /// theory callbacks, and a check that runs out of it answers `unknown`.
    /// `None` and `0` leave the solver unbounded, and a `(set-option
    /// :timeout …)` of the script's own takes over from where it appears.
    #[serde(default)]
    pub timeout_ms: Option<u64>,
    /// See module docs on session isolation.
    #[serde(default = "default_session_id")]
    pub session_id: String,
}

/// Response body for /solve endpoint
#[derive(Debug, Serialize)]
pub struct SolveResponse {
    /// Result status: "sat", "unsat", "unknown", or "error"
    pub status: String,
    /// Time taken in milliseconds
    pub time_ms: u64,
    /// Model (if SAT and model is available)
    #[serde(skip_serializing_if = "Option::is_none")]
    pub model: Option<std::collections::HashMap<String, String>>,
    /// Error message (if status is "error")
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
    /// Full output from solver
    #[serde(skip_serializing_if = "Option::is_none")]
    pub output: Option<Vec<String>>,
}

/// Request body for /check-sat endpoint
#[derive(Debug, Deserialize)]
pub struct CheckSatRequest {
    /// List of assertions in SMT-LIB2 format (used when `script` is not
    /// given). Each is wrapped as `(assert <assertion>)`.
    #[serde(default)]
    pub assertions: Vec<String>,
    /// Declarations needed by `assertions` (e.g. `"(declare-const x Int)"`),
    /// executed before them. Without these, any assertion mentioning a
    /// variable would previously fail to parse. Ignored when `script` is
    /// given.
    #[serde(default)]
    pub declarations: Vec<String>,
    /// A full SMT-LIB2 script to execute verbatim (declarations, asserts,
    /// and optionally its own `(check-sat)`). When given, `assertions` and
    /// `declarations` are ignored.
    #[serde(default)]
    pub script: Option<String>,
    /// Optional logic to use
    #[serde(default)]
    pub logic: Option<String>,
    /// Optional wall-clock budget in milliseconds for each `check-sat` of
    /// the script. It is handed to the solver as a leading
    /// `(set-option :timeout N)` would be: read inside the search and in the
    /// theory callbacks, and a check that runs out of it answers `unknown`.
    /// `None` and `0` leave the solver unbounded, and a `(set-option
    /// :timeout …)` of the script's own takes over from where it appears.
    #[serde(default)]
    pub timeout_ms: Option<u64>,
    /// See module docs on session isolation.
    #[serde(default = "default_session_id")]
    pub session_id: String,
}

/// Response body for /check-sat endpoint
#[derive(Debug, Serialize, Deserialize)]
pub struct CheckSatResponse {
    /// Result: "sat", "unsat", "unknown", or "error"
    pub result: String,
    /// Time taken in milliseconds
    pub time_ms: u64,
    /// Error message when `result` is "error" -- a parse or execution
    /// failure is never masked as "unknown".
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

/// Request body for /model endpoint
#[derive(Debug, Deserialize)]
pub struct ModelRequest {
    /// Optional: re-solve with this script before getting model
    #[serde(default)]
    pub script: Option<String>,
    /// See module docs on session isolation.
    #[serde(default = "default_session_id")]
    pub session_id: String,
}

/// Response body for /model endpoint
#[derive(Debug, Serialize, Deserialize)]
pub struct ModelResponse {
    /// Whether model is available
    pub available: bool,
    /// The model as variable -> value mapping
    #[serde(skip_serializing_if = "Option::is_none")]
    pub model: Option<std::collections::HashMap<String, String>>,
    /// Error message if model is not available
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

/// Request body for /optimize endpoint
#[derive(Debug, Deserialize)]
pub struct OptimizeRequest {
    /// SMT-LIB2 script with optimization objectives
    pub script: String,
    /// Optimization direction: "minimize" or "maximize"
    #[serde(default = "default_direction")]
    pub direction: String,
    /// One SMT-LIB Int or Real term in the script's final scope.
    pub objective: String,
    /// Cooperative budget shared by all probes. A script's :timeout overrides it.
    #[serde(default)]
    pub timeout_ms: Option<u64>,
    /// See module docs on session isolation.
    #[serde(default = "default_session_id")]
    pub session_id: String,
}

fn default_direction() -> String {
    "minimize".to_string()
}

/// Response body for /optimize endpoint
#[derive(Debug, Serialize)]
pub struct OptimizeResponse {
    /// Result status: "optimal", "sat", "unsat", "unbounded", "unknown", or "error"
    pub status: String,
    /// Attained value (proven best only for "optimal")
    #[serde(skip_serializing_if = "Option::is_none")]
    pub optimal_value: Option<String>,
    /// Time taken in milliseconds
    pub time_ms: u64,
    /// Model attaining the returned value
    #[serde(skip_serializing_if = "Option::is_none")]
    pub model: Option<std::collections::HashMap<String, String>>,
    /// Error message (if status is "error")
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

/// Response body for /health endpoint
#[derive(Debug, Serialize)]
pub struct HealthResponse {
    pub status: String,
    pub uptime_seconds: u64,
}

/// Response body for /version endpoint
#[derive(Debug, Serialize)]
pub struct VersionResponse {
    pub name: String,
    pub version: String,
    pub features: Vec<String>,
}

/// Server startup time for health check
static START_TIME: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();

/// Create the REST API router
pub fn create_router() -> Router {
    // Initialize start time
    START_TIME.get_or_init(Instant::now);

    let state = Arc::new(ServerState {
        sessions: Mutex::new(HashMap::new()),
    });

    // Configure CORS
    let cors = CorsLayer::new()
        .allow_origin(Any)
        .allow_methods(Any)
        .allow_headers(Any);

    let router = Router::new()
        .route("/solve", post(handle_solve))
        .route("/check-sat", post(handle_check_sat))
        .route("/health", get(handle_health))
        .route("/version", get(handle_version))
        .route("/model", post(handle_model))
        .route("/optimize", post(handle_optimize));
    // The boundary is the innermost layer: every route is served through
    // it, CORS included.
    #[cfg(test)]
    let router = router.route("/test-panic", post(handle_test_panic));
    router
        .layer(from_fn(panic_boundary))
        .layer(cors)
        .with_state(state)
}

/// The request boundary (ADR 0024): a panic inside one request's handling
/// is answered as an error for that request and logged, and the server
/// serves the next one. It runs in a build that unwinds (`--profile
/// server`); under `release`'s `panic = "abort"` a panic ends the process
/// before this runs, which is the shipped solver's policy.
async fn panic_boundary(request: Request, next: Next) -> Response {
    match AssertUnwindSafe(next.run(request)).catch_unwind().await {
        Ok(response) => response,
        Err(payload) => {
            let message = panic_message(payload.as_ref());
            tracing::error!(target: "nixie::server", "a request panicked: {message}");
            (
                StatusCode::INTERNAL_SERVER_ERROR,
                Json(serde_json::json!({ "error": format!("internal: {message}") })),
            )
                .into_response()
        }
    }
}

/// The text of a panic payload, for the error response and the log line.
fn panic_message(payload: &(dyn std::any::Any + Send)) -> String {
    if let Some(message) = payload.downcast_ref::<&str>() {
        (*message).to_string()
    } else if let Some(message) = payload.downcast_ref::<String>() {
        message.clone()
    } else {
        "a panic without a message".to_string()
    }
}

/// The boundary's test request: it panics on purpose.
#[cfg(test)]
#[expect(
    clippy::panic,
    reason = "the panic boundary's test request panics on purpose"
)]
async fn handle_test_panic() -> Response {
    run_search(Arc::default(), |_| {
        panic!("the test request's deliberate panic")
    })
    .await
}

/// Run the REST API server
pub async fn run_server(port: u16) -> anyhow::Result<()> {
    let router = create_router();

    let listener = tokio::net::TcpListener::bind(format!("0.0.0.0:{}", port)).await?;

    tracing::info!("Nixie REST API server listening on http://0.0.0.0:{}", port);
    println!("Nixie REST API server listening on http://0.0.0.0:{}", port);
    println!("Available endpoints:");
    println!("  POST /solve     - Submit SMT-LIB2 script and get result");
    println!("  POST /check-sat - Quick check-sat endpoint");
    println!("  GET  /health    - Health check endpoint");
    println!("  GET  /version   - Get solver version");
    println!("  POST /model     - Get model after SAT result");
    println!("  POST /optimize  - Minimize or maximize an arithmetic objective");

    axum::serve(listener, router).await?;

    Ok(())
}

/// Hand a request's `timeout_ms` to the solver, as a leading
/// `(set-option :timeout N)` would be (see the request fields): `None` and
/// `0` leave it unbounded.
///
/// The limit is the solver's cooperative one. It is read where the search
/// polls – the CDCL loop, the theory callbacks between their steps – so it
/// bounds the search, not the request: a step the solver cannot interrupt
/// runs to its end first, and a client that needs a hard bound still needs
/// one of its own.
fn apply_timeout(ctx: &mut Context, timeout_ms: Option<u64>) {
    if let Some(ms) = timeout_ms.filter(|&ms| ms > 0) {
        ctx.set_option("timeout", &ms.to_string());
    }
}

/// Hyper drops the handler future on disconnect. Dropping a blocking task's
/// JoinHandle alone would leave the task running, so signal the solver too.
struct CancelOnDrop(Arc<AtomicBool>);

impl Drop for CancelOnDrop {
    fn drop(&mut self) {
        self.0.store(true, Ordering::Relaxed);
    }
}

/// Only the handler owns the session lock. An abandoned worker can neither
/// hold up a retry nor publish its stale model over the retry's answer.
async fn run_search(
    session: Arc<Session>,
    search: impl FnOnce(Arc<AtomicBool>) -> (Response, Option<LastResult>) + Send + 'static,
) -> Response {
    let mut last = session.lock().await;
    let cancel = CancelOnDrop(Arc::new(AtomicBool::new(false)));
    let flag = Arc::clone(&cancel.0);
    let job = tokio::task::spawn_blocking(move || search(flag));
    match job.await {
        Ok((response, result)) => {
            *last = result;
            response
        }
        // Preserve the panic payload for the request boundary.
        Err(e) if e.is_panic() => std::panic::resume_unwind(e.into_panic()),
        Err(_) => StatusCode::SERVICE_UNAVAILABLE.into_response(),
    }
}

fn solve(
    script: &str,
    logic: Option<&str>,
    timeout_ms: Option<u64>,
    flag: Arc<AtomicBool>,
) -> (SolveResponse, Option<LastResult>) {
    let start = Instant::now();
    let mut ctx = Context::new();
    let result = if crate::horn::is_horn_with_logic(script, logic) {
        Ok(vec![crate::horn::solve_horn_with_limits(
            script,
            timeout_ms,
            Some(flag),
        )])
    } else {
        ctx.set_interrupt(flag);
        apply_timeout(&mut ctx, timeout_ms);
        logic
            .map_or(Ok(()), |logic| ctx.set_logic(logic))
            .and_then(|()| ctx.execute_script(script))
    };
    let (output, error) = match result {
        Ok(lines) => {
            let error = find_error_line(&lines);
            (Some(lines), error)
        }
        Err(e) => (None, Some(e.to_string())),
    };
    let lines = output.as_deref().unwrap_or_default();
    let status = if error.is_some() {
        "error".to_string()
    } else {
        determine_status(lines)
    };
    let model = if status == "sat" {
        extract_model(lines)
    } else {
        None
    };
    let last = error.is_none().then(|| LastResult {
        status: status.clone(),
        model: ctx.get_model().map(|rows| {
            rows.into_iter()
                .map(|(name, _, value)| (name, value))
                .collect()
        }),
    });
    (
        SolveResponse {
            status,
            time_ms: start.elapsed().as_millis() as u64,
            model,
            error,
            output,
        },
        last,
    )
}

fn response_code(error: &Option<String>) -> StatusCode {
    if error.is_some() {
        StatusCode::BAD_REQUEST
    } else {
        StatusCode::OK
    }
}

/// Handle POST /solve requests
async fn handle_solve(
    State(state): State<Arc<ServerState>>,
    Json(request): Json<SolveRequest>,
) -> Response {
    let session = session_for(&state, &request.session_id).await;
    run_search(session, move |flag| {
        let (response, last) = solve(
            &request.script,
            request.logic.as_deref(),
            request.timeout_ms,
            flag,
        );
        (
            (response_code(&response.error), Json(response)).into_response(),
            last,
        )
    })
    .await
}

/// Build the SMT-LIB2 script for a `/check-sat` request: either the raw
/// `script` field verbatim (appending `(check-sat)` if the caller forgot
/// it), or `declarations` + `assertions` + `(check-sat)`.
fn build_check_sat_script(request: &CheckSatRequest) -> String {
    if let Some(ref script) = request.script {
        if script.contains("check-sat") {
            script.clone()
        } else {
            format!("{}\n(check-sat)\n", script)
        }
    } else {
        let mut script = String::new();
        for decl in &request.declarations {
            script.push_str(decl);
            script.push('\n');
        }
        for assertion in &request.assertions {
            script.push_str(&format!("(assert {})\n", assertion));
        }
        script.push_str("(check-sat)\n");
        script
    }
}

/// Handle POST /check-sat requests
async fn handle_check_sat(
    State(state): State<Arc<ServerState>>,
    Json(request): Json<CheckSatRequest>,
) -> Response {
    let session = session_for(&state, &request.session_id).await;
    run_search(session, move |flag| {
        let script = build_check_sat_script(&request);
        let (response, last) = solve(&script, request.logic.as_deref(), request.timeout_ms, flag);
        let body = CheckSatResponse {
            result: response.status,
            time_ms: response.time_ms,
            error: response.error,
        };
        (
            (response_code(&body.error), Json(body)).into_response(),
            last,
        )
    })
    .await
}

/// Handle GET /health requests
async fn handle_health() -> impl IntoResponse {
    let uptime = START_TIME.get().map(|t| t.elapsed().as_secs()).unwrap_or(0);

    Json(HealthResponse {
        status: "healthy".to_string(),
        uptime_seconds: uptime,
    })
}

/// Handle GET /version requests
async fn handle_version() -> impl IntoResponse {
    Json(VersionResponse {
        name: "Nixie SMT Solver".to_string(),
        version: env!("CARGO_PKG_VERSION").to_string(),
        features: vec![
            "QF_LIA".to_string(),
            "QF_LRA".to_string(),
            "QF_BV".to_string(),
            "QF_AUFLIA".to_string(),
            "QF_UF".to_string(),
            "Optimization".to_string(),
            "Incremental".to_string(),
            "Proofs".to_string(),
        ],
    })
}

fn model_response(last: Option<&LastResult>) -> Response {
    let model = last.and_then(|result| result.model.clone());
    let error = model.is_none().then(|| match last {
        Some(result) => format!("Last result was {}, no model available", result.status),
        None => "No previous solve result available".to_string(),
    });
    Json(ModelResponse {
        available: model.is_some(),
        model,
        error,
    })
    .into_response()
}

/// Handle POST /model requests
async fn handle_model(
    State(state): State<Arc<ServerState>>,
    Json(request): Json<ModelRequest>,
) -> Response {
    let session = session_for(&state, &request.session_id).await;
    let Some(script) = request.script else {
        return model_response(session.lock().await.as_ref());
    };
    run_search(session, move |flag| {
        let (response, last) = solve(&script, None, None, flag);
        let response = if let Some(error) = response.error {
            Json(ModelResponse {
                available: false,
                model: None,
                error: Some(error),
            })
            .into_response()
        } else {
            model_response(last.as_ref())
        };
        (response, last)
    })
    .await
}

fn optimize(request: OptimizeRequest, flag: Arc<AtomicBool>) -> Result<OptimizeResponse, String> {
    let mut ctx = Context::new();
    apply_timeout(&mut ctx, request.timeout_ms);
    let objective = ctx
        .prepare_optimization(&request.script, &request.objective)
        .map_err(|e| e.to_string())?;
    let mut optimizer = Optimizer::new();
    if let Some(logic) = ctx.logic() {
        optimizer.set_logic(logic);
    }
    for &term in ctx.get_assertions() {
        optimizer.assert(term);
    }
    match request.direction.as_str() {
        "minimize" => optimizer.minimize(objective),
        "maximize" => optimizer.maximize(objective),
        _ => return Err("direction must be minimize or maximize".to_string()),
    }
    let timeout = ctx.solver_config().timeout_ms;
    let deadline = if timeout > 0 {
        Instant::now().checked_add(std::time::Duration::from_millis(timeout))
    } else {
        None
    };
    optimizer.set_limits(deadline, Some(flag));
    let (status, point) = match optimizer.optimize(&mut ctx.terms) {
        OptimizationResult::Optimal { value, model } => ("optimal", Some((value, model))),
        OptimizationResult::Unsat => ("unsat", None),
        OptimizationResult::Unbounded => ("unbounded", None),
        OptimizationResult::Unknown => match optimizer.take_incumbent() {
            Some(best) => ("sat", Some(best)),
            None => ("unknown", None),
        },
    };
    let (optimal_value, model) = if let Some((value, model)) = point {
        let values = ctx.optimizer_bindings(&model);
        let printer = Printer::new(&ctx.terms);
        let bindings = values
            .into_iter()
            .map(|(name, v)| (name, printer.print_term(v)))
            .collect();
        (Some(printer.print_term(value)), Some(bindings))
    } else {
        (None, None)
    };
    Ok(OptimizeResponse {
        status: status.to_string(),
        optimal_value,
        time_ms: 0,
        model,
        error: None,
    })
}

/// Handle POST /optimize requests
async fn handle_optimize(
    State(state): State<Arc<ServerState>>,
    Json(request): Json<OptimizeRequest>,
) -> Response {
    let session = session_for(&state, &request.session_id).await;
    run_search(session, move |flag| {
        let start = Instant::now();
        let mut response = optimize(request, flag).unwrap_or_else(|e| OptimizeResponse {
            status: "error".to_string(),
            optimal_value: None,
            time_ms: 0,
            model: None,
            error: Some(e),
        });
        response.time_ms = start.elapsed().as_millis() as u64;
        let last = response.error.is_none().then(|| LastResult {
            status: response.status.clone(),
            model: response.model.clone(),
        });
        (
            (response_code(&response.error), Json(response)).into_response(),
            last,
        )
    })
    .await
}

/// Find the first `(error ...)` line in solver output, if any. `execute_script`
/// generally returns `Err` for parse failures, but some command-level
/// failures are instead reported as an `(error ...)` string inside an
/// otherwise-`Ok` output; both must surface as a real error, never as a
/// silently-downgraded "unknown".
fn find_error_line(output: &[String]) -> Option<String> {
    output
        .iter()
        .find(|line| line.trim_start().starts_with("(error"))
        .cloned()
}

/// Determine the status from solver output
fn determine_status(output: &[String]) -> String {
    for line in output {
        let trimmed = line.trim().to_lowercase();
        if trimmed == "sat" || trimmed.starts_with("sat") {
            return "sat".to_string();
        }
        if trimmed == "unsat" || trimmed.starts_with("unsat") {
            return "unsat".to_string();
        }
        if trimmed == "unknown" || trimmed.starts_with("unknown") {
            return "unknown".to_string();
        }
    }
    "unknown".to_string()
}

/// Extract model from solver output
///
/// `Context::format_model` (invoked by the `(get-model)` command) returns
/// its whole `(model ...)` block as a *single* string with embedded
/// newlines, not one output entry per line -- so each entry must itself be
/// split on `\n` before scanning for `define-fun` lines, or every
/// `(get-model)` response fails to yield any bindings.
fn extract_model(output: &[String]) -> Option<std::collections::HashMap<String, String>> {
    let mut model = std::collections::HashMap::new();

    for entry in output {
        for line in entry.lines() {
            // Look for define-fun lines like: (define-fun x () Int 42)
            if line.contains("define-fun")
                && let Some(parsed) = parse_define_fun(line)
            {
                model.insert(parsed.0, parsed.1);
            }
        }
    }

    if model.is_empty() { None } else { Some(model) }
}

/// Parse a define-fun line and extract variable name and value
///
/// Only the *constant* form `(define-fun name () Sort value)` yields a
/// binding.  Since `#P2b-34` a model also prints an interpretation for every
/// declared function, `(define-fun f ((x!0 S)) T (ite ...))`, and that line
/// names no variable: taking its last whitespace-separated token would report
/// the innermost `ite` branch as if it were `f`'s value.
fn parse_define_fun(line: &str) -> Option<(String, String)> {
    // Simple parsing for: (define-fun name () type value)
    let trimmed = line.trim();
    if !trimmed.starts_with("(define-fun") {
        return None;
    }

    let parts: Vec<&str> = trimmed.split_whitespace().collect();
    if parts.get(2).is_some_and(|params| *params != "()") {
        return None;
    }
    if parts.len() >= 5 {
        let name = parts[1].to_string();
        // Value is the last part before the closing paren
        let value_part = parts.last()?;
        let value = value_part.trim_end_matches(')').to_string();
        return Some((name, value));
    }

    None
}

#[cfg(test)]
mod tests;
