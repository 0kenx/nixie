//! The `server` mode against a gRPC client of its own (issue #30): the
//! `CmdExecutor` service as Quint drives it – reflection, `run`, `ping` –
//! over TLA+ text in memory.
#![cfg(feature = "server")]

use nixie_tla_check::server::cmd_executor::cmd_executor_client::CmdExecutorClient;
use nixie_tla_check::server::cmd_executor::{
    Cmd, CmdErrorType, CmdRequest, PingRequest, cmd_response,
};

/// The source of a counter with a bound it can escape.
const COUNTER: &str = "---- MODULE Counter ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 3\n====\n";

/// A source that does not parse.
const BROKEN: &str = "---- MODULE Broken ----\nInit == \n====\n";

/// Start the server on a free port of the loopback and return its endpoint.
async fn start() -> String {
    let free = tokio::net::TcpListener::bind("127.0.0.1:0")
        .await
        .expect("a free port");
    let addr = free.local_addr().expect("bound");
    drop(free);
    let config = nixie_tla_check::server::ServerConfig {
        address: addr.ip().to_string(),
        port: addr.port(),
    };
    tokio::spawn(async move {
        nixie_tla_check::server::serve_async(config)
            .await
            .expect("serves");
    });
    let endpoint = format!("http://{addr}");
    for _ in 0..50 {
        if CmdExecutorClient::connect(endpoint.clone()).await.is_ok() {
            return endpoint;
        }
        tokio::time::sleep(std::time::Duration::from_millis(20)).await;
    }
    panic!("the server did not come up");
}

/// One `run` against a fresh client.
async fn run(
    endpoint: &str,
    cmd: Cmd,
    config: serde_json::Value,
) -> Result<cmd_response::Result, tonic::Status> {
    let mut client = CmdExecutorClient::connect(endpoint.to_string())
        .await
        .expect("connect");
    client
        .run(CmdRequest {
            cmd: cmd as i32,
            config: config.to_string(),
        })
        .await
        .map(|r| r.into_inner().result.expect("a result"))
}

/// The configuration Quint sends, for TLA+ text.
fn config(source: &str, extra: serde_json::Value) -> serde_json::Value {
    let mut cfg = serde_json::json!({
        "input": { "source": { "type": "string", "format": "tla", "content": source } },
        "checker": { "init": "Init", "next": "Next", "inv": ["Inv"], "length": 5 }
    });
    if let (Some(base), Some(more)) = (cfg.as_object_mut(), extra.as_object()) {
        for (k, v) in more {
            base.insert(k.clone(), v.clone());
        }
    }
    cfg
}

#[tokio::test]
async fn ping_answers() {
    let endpoint = start().await;
    let mut client = CmdExecutorClient::connect(endpoint.clone())
        .await
        .expect("connect");
    client.ping(PingRequest {}).await.expect("a pong");
}

#[tokio::test]
async fn parse_and_typecheck_read_the_module_in_memory() {
    let endpoint = start().await;
    let ok = run(
        &endpoint,
        Cmd::Parse,
        config(COUNTER, serde_json::json!({})),
    )
    .await
    .expect("parsed");
    assert!(matches!(ok, cmd_response::Result::Success(_)));
    let broken = run(&endpoint, Cmd::Parse, config(BROKEN, serde_json::json!({}))).await;
    assert_eq!(
        broken.expect_err("refused").code(),
        tonic::Code::InvalidArgument
    );
    let typed = run(
        &endpoint,
        Cmd::Typecheck,
        config(COUNTER, serde_json::json!({})),
    )
    .await
    .expect("typed");
    assert!(matches!(typed, cmd_response::Result::Success(_)));
}

#[tokio::test]
async fn check_reports_a_violation_in_apalaches_pass_failure_shape() {
    let endpoint = start().await;
    let outcome = run(
        &endpoint,
        Cmd::Check,
        config(COUNTER, serde_json::json!({})),
    )
    .await
    .expect("ran");
    let cmd_response::Result::Failure(err) = outcome else {
        panic!("the invariant is violated within 5 steps: {outcome:?}");
    };
    assert_eq!(err.error_type, CmdErrorType::PassFailure as i32);
    let data: serde_json::Value = serde_json::from_str(&err.data).expect("JSON");
    assert_eq!(data["pass_name"], "BoundedChecker");
    assert_eq!(data["error_data"]["checking_result"], "Error");
    let traces = data["error_data"]["counterexamples"]
        .as_array()
        .expect("counterexamples");
    assert_eq!(traces.len(), 1, "one counterexample");
    assert!(traces[0]["states"].is_array(), "an ITF trace");
    // The same module within the bound: no violation, and the success
    // payload says what was checked.
    let clean = run(
        &endpoint,
        Cmd::Check,
        config(COUNTER, serde_json::json!({ "checker": { "length": 2 } })),
    )
    .await
    .expect("ran");
    let cmd_response::Result::Success(text) = clean else {
        panic!("no counterexample within 2 steps: {clean:?}");
    };
    let payload: serde_json::Value = serde_json::from_str(&text).expect("JSON");
    assert_eq!(payload["checking_result"], "NoError");
}

#[tokio::test]
async fn a_filesystem_source_and_quint_source_are_refused_by_name() {
    let endpoint = start().await;
    let file = serde_json::json!({
        "input": { "source": { "type": "file", "path": "/etc/passwd" } },
        "checker": { "length": 0 }
    });
    let refused = run(&endpoint, Cmd::Check, file).await;
    assert_eq!(
        refused.expect_err("refused").code(),
        tonic::Code::InvalidArgument
    );
    let mut quint = config(COUNTER, serde_json::json!({}));
    quint["input"]["source"]["format"] = serde_json::json!("qnt");
    let outcome = run(&endpoint, Cmd::Check, quint).await.expect("ran");
    let cmd_response::Result::Failure(err) = outcome else {
        panic!("Quint source is refused: {outcome:?}");
    };
    assert_eq!(err.error_type, CmdErrorType::Unexpected as i32);
    assert!(err.data.contains("Quint source is not supported"));
}
