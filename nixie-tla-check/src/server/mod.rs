//! `nixie-tla server`: Apalache's command executor over gRPC (issue #30).
//!
//! The interface is Apalache's own – `shai.cmdExecutor.CmdExecutor`, `run`
//! and `ping`, `CmdRequest { cmd, config }` with a JSON configuration whose
//! source is **in memory** – so a client written against `apalache-mc server`
//! needs no change: Quint discovers the service through gRPC reflection,
//! sends a `CHECK` with `input.source = { type: "string", …, content }` and
//! reads a failure's `PASS_FAILURE` data (`pass_name`, `error_data:
//! { checking_result, counterexamples, nerrors }`) to print a trace.
//!
//! What is answered, and from what:
//!
//! * `PARSE`, `TYPECHECK`, `TLA`, `CHECK` over **TLA+ text** (`format:
//!   "tla"`, or no format). The module is loaded from the string, with the
//!   standard modules; nothing touches the filesystem, and a configuration
//!   that names a file (`input.source.type` other than `string`, an output
//!   path) is refused with `INVALID_ARGUMENT`, as Apalache's
//!   `RemoteConfigValidator` refuses it.
//! * `CHECK` is a bounded check of the configuration's `checker` roles –
//!   `init`, `next`, `inv` (a list), `length`, `max_error`, `temporal_props`
//!   – with the same outcomes, exit-code classes and ITF traces the CLI
//!   produces; a counterexample is replayed before it is returned, as
//!   everywhere. `Unknown` is a failure whose data says so, never a verdict.
//! * Quint source (`format: "qnt"`) is refused by name: the Quint → TLA+
//!   translation is a second front end (the issue defers it), and a
//!   translation this checker does not have must not be guessed at.
//!
//! The service is built on `tonic` (pure Rust, no TLS) and the reflection
//! service of `tonic-reflection`; the generated protocol code is committed
//! under [`cmd_executor`] so no `protoc` runs at build time.

//! The protocol messages and the service, generated from Apalache's proto.
pub mod cmd_executor;

use cmd_executor::cmd_executor_server::CmdExecutor;
use cmd_executor::cmd_response;
use cmd_executor::{
    Cmd, CmdError, CmdErrorType, CmdRequest, CmdResponse, PingRequest, PongResponse,
};
use nixie_core::TermManager;
use nixie_tla::types::Inference;
use nixie_tla_syntax::LoadedSpec;
use tonic::{Request, Response, Status};

/// The compiled `FileDescriptorSet` of `cmdExecutor.proto`, for reflection.
pub const FILE_DESCRIPTOR_SET: &[u8] = include_bytes!("cmdExecutor.bin");

/// Where the server listens.
#[derive(Debug, Clone)]
pub struct ServerConfig {
    /// The bind address; `0.0.0.0` by default, as Apalache's.
    pub address: String,
    /// The port; Apalache's default is 8822.
    pub port: u16,
}

impl Default for ServerConfig {
    fn default() -> Self {
        Self {
            address: "0.0.0.0".to_string(),
            port: 8822,
        }
    }
}

/// Why the server could not start or had to stop.
#[derive(Debug, thiserror::Error)]
pub enum ServerError {
    /// The address did not parse, or the port could not be bound.
    #[error("{0}")]
    Bind(String),
    /// The runtime failed.
    #[error("{0}")]
    Runtime(String),
}

/// Serve until the process is stopped, on a runtime of its own: the binary's
/// entry point.
///
/// # Errors
///
/// The address does not parse or the port is taken ([`ServerError::Bind`]).
pub fn serve(config: ServerConfig) -> Result<(), ServerError> {
    let runtime = tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .build()
        .map_err(|e| ServerError::Runtime(e.to_string()))?;
    runtime.block_on(serve_async(config))
}

/// [`serve`] on the caller's runtime: the welcome line, then the services
/// on `config`'s address, until the process is stopped.
///
/// # Errors
///
/// The address does not parse or the port is taken ([`ServerError::Bind`]).
pub async fn serve_async(config: ServerConfig) -> Result<(), ServerError> {
    let text = format!("{}:{}", config.address, config.port);
    let addr: std::net::SocketAddr = text
        .parse()
        .map_err(|_| ServerError::Bind(format!("`{text}` is not an address")))?;
    // Reflection in both versions: v1alpha is what Quint's client asks,
    // v1 what `grpcurl` and most tools do; each registers its own
    // descriptor beside ours.
    let v1 = tonic_reflection::server::Builder::configure()
        .register_encoded_file_descriptor_set(FILE_DESCRIPTOR_SET)
        .build_v1()
        .map_err(|e| ServerError::Runtime(e.to_string()))?;
    let v1alpha = tonic_reflection::server::Builder::configure()
        .register_encoded_file_descriptor_set(FILE_DESCRIPTOR_SET)
        .build_v1alpha()
        .map_err(|e| ServerError::Runtime(e.to_string()))?;
    let checker = CmdExecutorService;
    let routes = tonic::service::Routes::new(
        cmd_executor::cmd_executor_server::CmdExecutorServer::new(checker),
    )
    .add_service(v1)
    .add_service(v1alpha);
    let listener = tokio::net::TcpListener::bind(addr)
        .await
        .map_err(|e| ServerError::Bind(format!("{}: {e}", addr)))?;
    println!(
        "The nixie-tla server is running on port {}. Press Ctrl-C to stop.",
        config.port
    );
    axum::serve(listener, routes.prepare().into_axum_router())
        .await
        .map_err(|e| ServerError::Runtime(e.to_string()))
}

/// One command, as the service reports it: the JSON `success` payload, or a
/// failure with Apalache's two error kinds.
enum CommandResult {
    /// The command ran; the JSON payload is what Apalache's `success` carries.
    Ok(serde_json::Value),
    /// A pass failed: Quint prints `pass_name` and `error_data`.
    PassFailure(serde_json::Value),
    /// Anything else: `data` is `{ msg, stack_trace }` in Apalache; the
    /// message is what this server has.
    Unexpected(String),
}

/// The `CmdExecutor` service: every command runs on one in-memory module.
#[derive(Default)]
struct CmdExecutorService;

#[tonic::async_trait]
impl CmdExecutor for CmdExecutorService {
    async fn run(&self, request: Request<CmdRequest>) -> Result<Response<CmdResponse>, Status> {
        let req = request.into_inner();
        let cmd = Cmd::try_from(req.cmd).map_err(|_| {
            Status::invalid_argument(format!("Invalid protobuf value for Cmd enum: {}", req.cmd))
        })?;
        let config: serde_json::Value = serde_json::from_str(&req.config)
            .map_err(|e| Status::invalid_argument(format!("config is not JSON: {e}")))?;
        let outcome = tokio::task::spawn_blocking(move || execute(cmd, &config));
        let outcome = outcome
            .await
            .map_err(|e| Status::internal(format!("the command panicked: {e}")))?;
        Ok(Response::new(match outcome? {
            CommandResult::Ok(success) => CmdResponse {
                result: Some(cmd_response::Result::Success(success.to_string())),
            },
            CommandResult::PassFailure(data) => failure(CmdErrorType::PassFailure, &data),
            CommandResult::Unexpected(msg) => failure(
                CmdErrorType::Unexpected,
                &serde_json::json!({ "msg": msg, "stack_trace": [] }),
            ),
        }))
    }

    async fn ping(&self, _request: Request<PingRequest>) -> Result<Response<PongResponse>, Status> {
        Ok(Response::new(PongResponse {}))
    }
}

/// `CmdResponse { failure: CmdError { error_type, data } }`.
fn failure(kind: CmdErrorType, data: &serde_json::Value) -> CmdResponse {
    CmdResponse {
        result: Some(cmd_response::Result::Failure(CmdError {
            error_type: kind as i32,
            data: data.to_string(),
        })),
    }
}

/// The configuration of one command, as far as this server reads it: the
/// in-memory source and the checker's roles. Everything else in Apalache's
/// `ApalacheConfig` is accepted and ignored, except what it refuses.
struct CommandConfig {
    /// The module text.
    source: String,
    /// The format the source is written in: `tla` (also the default) or
    /// `qnt`, which is refused by name.
    format: String,
    /// `checker.init`, `checker.next`: `Init` and `Next` when absent.
    init: String,
    next: String,
    /// `checker.inv`: a name or a list of names.
    inv: Vec<String>,
    /// `checker.temporal_props`: a name or a list of names.
    temporal: Vec<String>,
    /// `checker.length`: 10 when absent, as the CLI's.
    length: u32,
    /// `checker.max_error`: 1 when absent.
    max_error: usize,
}

/// Read the configuration, refusing what names the filesystem.
fn read_config(config: &serde_json::Value) -> Result<CommandConfig, Status> {
    let at = |path: &[&str]| -> Option<&serde_json::Value> {
        let mut cur = config;
        for key in path {
            cur = cur.get(key)?;
        }
        Some(cur)
    };
    let names = |v: Option<&serde_json::Value>, what: &str| -> Result<Vec<String>, Status> {
        match v {
            None => Ok(Vec::new()),
            Some(serde_json::Value::String(s)) => Ok(vec![s.clone()]),
            Some(serde_json::Value::Array(xs)) => xs
                .iter()
                .map(|x| {
                    x.as_str()
                        .map(std::string::ToString::to_string)
                        .ok_or_else(|| {
                            Status::invalid_argument(format!("`{what}` names a non-string"))
                        })
                })
                .collect(),
            Some(_) => Err(Status::invalid_argument(format!(
                "`{what}` is neither a name nor a list of names"
            ))),
        }
    };
    let string_or = |v: Option<&serde_json::Value>, default: &str| -> Result<String, Status> {
        match v {
            None => Ok(default.to_string()),
            Some(serde_json::Value::String(s)) => Ok(s.clone()),
            Some(_) => Err(Status::invalid_argument("a role is not a string")),
        }
    };
    // Sources must be in memory: a file path in the configuration is
    // refused before anything is read (`RemoteConfigValidator`'s rule).
    let input = at(&["input"]);
    if let Some(input) = input
        && let Some(obj) = input.as_object()
        && obj.keys().any(|k| k != "source")
    {
        return Err(Status::invalid_argument(format!(
            "configuration and input filesystem paths are rejected: `input.{}`",
            obj.keys()
                .find(|k| *k != "source")
                .map_or("", String::as_str)
        )));
    }
    let source = at(&["input", "source"]);
    let (source, format) = match source {
        None => (String::new(), "tla".to_string()),
        Some(src) => {
            let ty = src
                .get("type")
                .and_then(serde_json::Value::as_str)
                .unwrap_or("string");
            if ty != "string" {
                return Err(Status::invalid_argument(format!(
                    "input.source.type must be `string` (sources must be in memory), not `{ty}`"
                )));
            }
            let content = src
                .get("content")
                .and_then(serde_json::Value::as_str)
                .ok_or_else(|| Status::invalid_argument("input.source.content is missing"))?;
            let format = src
                .get("format")
                .and_then(serde_json::Value::as_str)
                .unwrap_or("tla")
                .to_string();
            (content.to_string(), format)
        }
    };
    if at(&["output"]).is_some() {
        return Err(Status::invalid_argument(
            "output filesystem paths are rejected: `output`",
        ));
    }
    let checker = at(&["checker"]);
    let length = match checker.and_then(|c| c.get("length")) {
        None => 10,
        Some(v) => v
            .as_u64()
            .ok_or_else(|| Status::invalid_argument("`checker.length` is not a whole number"))?
            .try_into()
            .map_err(|_| Status::invalid_argument("`checker.length` is too large"))?,
    };
    let max_error = match checker.and_then(|c| c.get("max_error")) {
        None => 1,
        Some(v) => v
            .as_u64()
            .ok_or_else(|| Status::invalid_argument("`checker.max_error` is not a whole number"))?
            .try_into()
            .map_err(|_| Status::invalid_argument("`checker.max_error` is too large"))?,
    };
    Ok(CommandConfig {
        source,
        format,
        init: string_or(checker.and_then(|c| c.get("init")), "Init")?,
        next: string_or(checker.and_then(|c| c.get("next")), "Next")?,
        inv: names(checker.and_then(|c| c.get("inv")), "checker.inv")?,
        temporal: names(
            checker.and_then(|c| c.get("temporal_props")),
            "checker.temporal_props",
        )?,
        length,
        max_error,
    })
}

/// Run one command. A refused configuration is `INVALID_ARGUMENT`, as in
/// Apalache; a command that fails reports through `CmdResponse`.
fn execute(cmd: Cmd, config: &serde_json::Value) -> Result<CommandResult, Status> {
    let cfg = read_config(config)?;
    if cfg.format == "qnt" {
        return Ok(CommandResult::Unexpected(
            "Quint source is not supported by this server: it checks TLA+ text (`format: \
             \"tla\"`); the Quint front end is a separate piece of work"
                .to_string(),
        ));
    }
    if !cfg.format.is_empty() && cfg.format != "tla" {
        return Err(Status::invalid_argument(format!(
            "input.source.format `{}` is neither `tla` nor `qnt`",
            cfg.format
        )));
    }
    let parsed = nixie_tla_syntax::parse_file(&cfg.source)
        .map_err(|e| Status::invalid_argument(format!("the source does not parse: {e}")))?;
    let spec = LoadedSpec::single(parsed);
    match cmd {
        Cmd::Parse => Ok(CommandResult::Ok(serde_json::json!({
            "name": module_name(&spec),
            "declarations": declaration_count(&spec),
        }))),
        Cmd::Typecheck => {
            let Some(module) = spec.root_module() else {
                return Ok(CommandResult::Unexpected(
                    "the module has no root".to_string(),
                ));
            };
            let mut low = nixie_tla::Lowerer::new();
            low.add_spec(&spec);
            let mut inf = Inference::new();
            let mut failures = Vec::new();
            for unit in &module.units {
                if let nixie_tla_syntax::UnitKind::OpDef {
                    name, params, body, ..
                } = &unit.kind
                    && params.is_empty()
                    && let Ok(k) = low.lower(body)
                    && let Err(e) = inf.infer(&k)
                {
                    failures.push(format!("`{}`: {e}", name.name));
                }
            }
            if failures.is_empty() {
                Ok(CommandResult::Ok(
                    serde_json::json!({ "name": module_name(&spec) }),
                ))
            } else {
                Ok(CommandResult::PassFailure(serde_json::json!({
                    "pass_name": "TypeCheckerSnowcat",
                    "error_data": failures,
                })))
            }
        }
        // "Parse input and reply with a TLA+ string": for TLA+ input the
        // string is the text that parsed; Apalache pretty-prints its
        // processed module here, and a Quint translation is the part this
        // server does not have.
        Cmd::Tla => Ok(CommandResult::Ok(serde_json::Value::String(cfg.source))),
        Cmd::Check => check_in_memory(&spec, &cfg),
    }
}

/// The root module's name.
fn module_name(spec: &LoadedSpec) -> String {
    spec.root_module()
        .map(|m| m.name.name.clone())
        .unwrap_or_default()
}

/// How many units the root module declares.
fn declaration_count(spec: &LoadedSpec) -> usize {
    spec.root_module().map(|m| m.units.len()).unwrap_or(0)
}

/// The bounded check, and its report in Apalache's `PASS_FAILURE` shape.
fn check_in_memory(spec: &LoadedSpec, cfg: &CommandConfig) -> Result<CommandResult, Status> {
    let Some(module) = spec.root_module() else {
        return Ok(CommandResult::Unexpected(
            "the module has no root".to_string(),
        ));
    };
    let mut tm = TermManager::new();
    let name = module.name.name.clone();
    let inv: Vec<&str> = cfg.inv.iter().map(String::as_str).collect();
    let roles = crate::bmc::SpecRoles::named(
        &cfg.init,
        &cfg.next,
        module,
        crate::bmc::Roles {
            init: &cfg.init,
            next: &cfg.next,
            inv: &inv,
            constraints: &[],
        },
    );
    let config = nixie_tla_syntax::TlcConfig::default();
    // Invariants and deadlocks in one pass, then one per temporal property,
    // as the CLI's `check`.
    let mut passes: Vec<Option<&str>> = Vec::new();
    if !cfg.inv.is_empty() {
        passes.push(None);
    }
    passes.extend(cfg.temporal.iter().map(|t| Some(t.as_str())));
    let mut traces: Vec<serde_json::Value> = Vec::new();
    let mut checking_result: Option<&'static str> = None;
    let mut unknown: Option<String> = None;
    for pass in &passes {
        let prepared = match pass {
            Some(t) => crate::Bmc::prepare_temporal_spec(
                spec,
                module,
                crate::bmc::SpecRoles {
                    init: roles.init.clone(),
                    next: roles.next.clone(),
                    inv: &[t],
                    constraints: &[],
                    subscript: None,
                },
                t,
                &[],
                &config,
                crate::temporal::Stuttering::Allowed,
                &mut tm,
            ),
            None => crate::Bmc::prepare_spec(spec, module, roles.clone(), &config, &mut tm),
        };
        let mut bmc = match prepared {
            Ok(b) => b,
            Err(e) => {
                return Ok(CommandResult::PassFailure(serde_json::json!({
                    "pass_name": "SanyParser",
                    "error_data": e.to_string(),
                })));
            }
        };
        bmc.set_check_deadlocks(pass.is_none());
        match bmc.check(cfg.length, &mut tm) {
            Ok(crate::bmc::Outcome::Violation { .. }) => {
                if checking_result.is_none() {
                    checking_result = Some("Error");
                }
            }
            Ok(crate::bmc::Outcome::Deadlock { .. }) => {
                if checking_result.is_none() {
                    checking_result = Some("Deadlock");
                }
            }
            Ok(crate::bmc::Outcome::Unknown(why)) => {
                unknown = Some(why);
                break;
            }
            Ok(_) => continue,
            Err(e) => {
                return Ok(CommandResult::PassFailure(serde_json::json!({
                    "pass_name": "BoundedChecker",
                    "error_data": { "checking_result": "Unknown", "msg": e.to_string() },
                })));
            }
        }
        if checking_result.is_some()
            && let Some(itf) = bmc.counterexample_itf(&name)
        {
            traces.push(itf);
            if traces.len() >= cfg.max_error {
                break;
            }
        }
    }
    if let Some(result) = checking_result {
        return Ok(CommandResult::PassFailure(serde_json::json!({
            "pass_name": "BoundedChecker",
            "error_data": {
                "checking_result": result,
                "counterexamples": traces,
                "nerrors": traces.len(),
            },
        })));
    }
    if let Some(why) = unknown {
        return Ok(CommandResult::PassFailure(serde_json::json!({
            "pass_name": "BoundedChecker",
            "error_data": { "checking_result": "Unknown", "msg": why },
        })));
    }
    Ok(CommandResult::Ok(serde_json::json!({
        "name": name,
        "checking_result": "NoError",
        "length": cfg.length,
    })))
}
