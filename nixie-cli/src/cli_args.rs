//! Grouped `clap` option sub-structs flattened into [`crate::Args`].
//!
//! Keeps `Args` and every option group well below ADR 0029's 40-field
//! ceiling while preserving every CLI flag name, short option, default, and
//! help text unchanged.

use crate::{InputFormat, OutputFormat, Verbosity};
use std::path::PathBuf;

#[derive(clap::Args, Debug, Clone)]
pub(crate) struct OutputArgs {
    /// Output file. If not provided, writes to stdout.
    #[arg(short, long, value_name = "FILE")]
    pub(crate) output: Option<PathBuf>,

    /// Verbosity level
    #[arg(short, long, value_enum, default_value = "normal")]
    pub(crate) verbosity: Verbosity,

    /// Enable quiet mode (equivalent to --verbosity quiet)
    #[arg(short, long)]
    pub(crate) quiet: bool,

    /// Output format
    #[arg(short = 'f', long, value_enum, default_value = "smtlib")]
    pub(crate) format: OutputFormat,

    /// Disable colored output
    #[arg(long)]
    pub(crate) no_color: bool,

    /// Show timing information
    #[arg(long)]
    pub(crate) time: bool,

    /// Show statistics
    #[arg(long)]
    pub(crate) stats: bool,

    /// Show memory usage
    #[arg(long)]
    pub(crate) memory: bool,

    /// Show progress bar for long operations
    #[arg(long)]
    pub(crate) progress: bool,

    /// SMT-COMP compatible output mode
    #[arg(long)]
    pub(crate) smtcomp: bool,

    /// Enable profiling mode with detailed performance metrics
    #[arg(long)]
    pub(crate) profile: bool,

    /// Write output in DIMACS format
    #[arg(long)]
    pub(crate) dimacs_output: bool,

    /// Write output in TPTP SZS status format (Theorem/CounterSatisfiable)
    #[arg(long)]
    pub(crate) tptp_output: bool,

    /// Enhanced error reporting with suggestions and hints
    #[arg(long)]
    pub(crate) enhanced_errors: bool,

    /// Export statistics to file (CSV or JSON based on extension)
    #[arg(long, value_name = "FILE")]
    pub(crate) export_stats: Option<PathBuf>,

    /// Format and pretty-print SMT-LIB2 files without solving
    #[arg(long)]
    pub(crate) format_smtlib: bool,

    /// Indentation width for formatted output (default: 2)
    #[arg(long, default_value = "2")]
    pub(crate) indent_width: usize,
}

#[derive(clap::Args, Debug, Clone)]
pub(crate) struct SolveArgs {
    /// Set the logic (e.g., QF_LIA, QF_BV, ALL)
    #[arg(short, long)]
    pub(crate) logic: Option<String>,

    /// Input format (auto-detect by default)
    #[arg(long, value_enum)]
    pub(crate) input_format: Option<InputFormat>,

    /// Read DIMACS format input (CNF SAT problems)
    #[arg(long)]
    pub(crate) dimacs: bool,

    /// Read WCNF (weighted CNF) input and solve it as MaxSAT through nixie-opt:
    /// prints `unsat` (hard clauses unsatisfiable), `optimal <cost>`, `sat
    /// <cost>` when a model of that cost was found without the proof, or
    /// `unknown`. A `.wcnf` file selects this path on its own.
    #[arg(long)]
    pub(crate) maxsat: bool,

    /// Timeout in seconds (0 = no timeout)
    #[arg(short, long, default_value = "0")]
    pub(crate) timeout: u64,

    /// Resource limit: maximum memory in MB (0 = no limit)
    #[arg(long, default_value = "0")]
    pub(crate) memory_limit: u64,

    /// Resource limit: maximum number of conflicts (0 = no limit)
    #[arg(long, default_value = "0")]
    pub(crate) conflict_limit: u64,

    /// Resource limit: maximum number of decisions (0 = no limit)
    #[arg(long, default_value = "0")]
    pub(crate) decision_limit: u64,

    /// Resource limit: total MBQI rounds for a solve (0 = solver default)
    #[arg(long, default_value = "0")]
    pub(crate) mbqi_max_rounds: u64,

    /// Minimize the satisfying model (find minimal solution)
    #[arg(long)]
    pub(crate) minimize_model: bool,

    /// Enable preprocessing and simplification
    #[arg(long)]
    pub(crate) simplify: bool,

    /// Solver strategy: cdcl, dpll, portfolio, or local-search
    #[arg(long)]
    pub(crate) strategy: Option<String>,

    /// Optimization mode. With DIMACS or WCNF input it selects the MaxSAT
    /// path, as `--maxsat` does. It has no effect on SMT-LIB2 input:
    /// optimization over SMT formulas is the library's `Optimizer`, the
    /// REST server's `/optimize` and the wasm `optimize` API, not an
    /// SMT-LIB command.
    #[arg(long)]
    pub(crate) optimize: bool,

    /// Enable result caching (cache solutions for repeated problems)
    #[arg(long)]
    pub(crate) cache: bool,

    /// Cache directory path (default: ~/.nixie/cache)
    #[arg(long)]
    pub(crate) cache_dir: Option<PathBuf>,

    /// Benchmark tracking file (track and compare performance over time)
    #[arg(long)]
    pub(crate) benchmark_file: Option<PathBuf>,

    /// Theory-specific optimizations (e.g., "lia:fastpath", "bv:bitblast")
    #[arg(long)]
    pub(crate) theory_opt: Vec<String>,

    /// Validate syntax only without solving
    #[arg(long)]
    pub(crate) validate_only: bool,

    /// Use a solver configuration preset.  Two domains: SMT-layer presets
    /// for SMT-LIB2 input (fast, balanced, thorough, minimal) and SAT-core
    /// presets for DIMACS/CNF input (default, industrial, random,
    /// cryptographic, hardware, aggressive, conservative, glucose, minisat,
    /// cadical).  Unknown names are rejected.
    #[arg(long)]
    pub(crate) preset: Option<String>,

    /// Automatically tune solver based on problem characteristics
    #[arg(long)]
    pub(crate) auto_tune: bool,

    /// Extract UNSAT core (minimal unsatisfiable subset of assertions)
    #[arg(long)]
    pub(crate) unsat_core: bool,

    /// Minimize UNSAT core (find smallest unsatisfiable subset)
    #[arg(long)]
    pub(crate) minimize_core: bool,

    /// Validate model against original assertions
    #[arg(long)]
    pub(crate) validate_model: bool,

    /// Return sat/unsat only after independent model/LRAT certification
    #[arg(long, default_value_t = false)]
    pub(crate) certified_mode: bool,

    /// Enable incremental solving mode (supports push/pop)
    #[arg(long)]
    pub(crate) incremental: bool,

    /// Use the ML-guided tactic selector (nixie-ml) to pick a solver posture
    /// per formula and learn from outcomes (off by default)
    #[arg(long)]
    pub(crate) ml_tactic_selection: bool,
}

#[derive(clap::Args, Debug, Clone)]
pub(crate) struct ModelEnumArgs {
    /// Enumerate all models (find all satisfying assignments)
    #[arg(long)]
    pub(crate) enumerate_models: bool,

    /// Maximum number of models to find (0 = unlimited, only with --enumerate-models)
    #[arg(long, default_value = "0")]
    pub(crate) max_models: usize,

    /// Count satisfying models (use --count-method to choose exact or approximate)
    #[arg(long)]
    pub(crate) count_models: bool,

    /// Model counting method: exact or approximate (default: approximate)
    #[arg(long, default_value = "approximate")]
    pub(crate) count_method: String,

    /// Number of samples for approximate counting (default: 1000)
    #[arg(long, default_value = "1000")]
    pub(crate) count_samples: usize,

    /// Export model count to JSON file
    #[arg(long, value_name = "FILE")]
    pub(crate) count_export: Option<PathBuf>,
}

#[derive(clap::Args, Debug, Clone)]
pub(crate) struct ServerArgs {
    /// Run as LSP (Language Server Protocol) server for IDE integration
    #[arg(long)]
    pub(crate) lsp: bool,

    /// Run as REST API HTTP server
    #[arg(long)]
    pub(crate) server: bool,

    /// Port for the REST API server (default: 8080)
    #[arg(long, default_value = "8080")]
    pub(crate) port: u16,

    /// Serve a live dashboard of the solve: the search's own counters, and
    /// pause and cancel buttons that reach the solver
    #[arg(long)]
    pub(crate) dashboard: bool,

    /// Port for the web dashboard (default: 8080)
    #[arg(long, default_value = "8080")]
    pub(crate) dashboard_port: u16,
}

#[derive(clap::Args, Debug, Clone)]
pub(crate) struct PortfolioArgs {
    /// Enable parallel solving
    #[arg(long)]
    pub(crate) parallel: bool,

    /// Number of threads for parallel solving
    #[arg(long, default_value = "4")]
    pub(crate) threads: usize,

    /// Enable parallel portfolio solving (run multiple strategies concurrently)
    #[arg(long)]
    pub(crate) portfolio_mode: bool,

    /// Portfolio timeout in seconds (0 = use default timeout)
    #[arg(long, default_value = "0")]
    pub(crate) portfolio_timeout: u64,
}

#[derive(clap::Args, Debug, Clone)]
pub(crate) struct ProofArgs {
    /// Validate proof after solving (for UNSAT results)
    #[arg(long)]
    pub(crate) validate_proof: bool,

    /// Generate proof tree in DOT format for visualization
    #[arg(long, value_name = "FILE")]
    pub(crate) proof_dot: Option<PathBuf>,

    /// Verify proof correctness (for UNSAT results with proofs)
    #[arg(long)]
    pub(crate) verify_proof: bool,

    /// Proof file to verify (optional, reads from solver output if not specified)
    #[arg(long, value_name = "FILE")]
    pub(crate) proof_file: Option<PathBuf>,

    /// Enable binary proof logging; writes a proof log to FILE after each solve
    #[arg(long, value_name = "FILE")]
    pub(crate) proof_log: Option<PathBuf>,

    /// Load a binary proof log and verify it offline.
    /// Exits printing "PROOF VALID" or "PROOF INVALID: `<reason>`"
    #[arg(long, value_name = "FILE")]
    pub(crate) verify_proof_log: Option<PathBuf>,
}

#[derive(clap::Args, Debug, Clone)]
pub(crate) struct CheckpointArgs {
    /// Enable checkpointing for long-running tasks
    #[arg(long)]
    pub(crate) checkpoint: bool,

    /// Checkpoint directory (default: ~/.nixie/checkpoints)
    #[arg(long)]
    pub(crate) checkpoint_dir: Option<PathBuf>,

    /// Checkpoint interval in seconds (default: 300 = 5 minutes)
    #[arg(long, default_value = "300")]
    pub(crate) checkpoint_interval: u64,

    /// Resume from the latest checkpoint
    #[arg(long)]
    pub(crate) resume: bool,

    /// Resume from a specific checkpoint file
    #[arg(long, value_name = "FILE")]
    pub(crate) resume_from: Option<PathBuf>,
}

#[derive(clap::Args, Debug, Clone)]
pub(crate) struct AnalysisArgs {
    /// Analyze query complexity without solving (shows problem statistics and characteristics)
    #[arg(long)]
    pub(crate) analyze: bool,

    /// Show problem classification and recommended solver settings
    #[arg(long)]
    pub(crate) classify: bool,

    /// Analyze dependencies between assertions (shows symbol usage and relationships)
    #[arg(long)]
    pub(crate) dependencies: bool,

    /// Show detailed dependency information (per-assertion breakdown)
    #[arg(long)]
    pub(crate) dependencies_detailed: bool,

    /// Export dependency graph to JSON file
    #[arg(long, value_name = "FILE")]
    pub(crate) dependencies_export: Option<PathBuf>,

    /// Run diagnostic checks to identify potential issues in the problem
    #[arg(long)]
    pub(crate) diagnostic: bool,

    /// Export diagnostic report to JSON file
    #[arg(long, value_name = "FILE")]
    pub(crate) diagnostic_export: Option<PathBuf>,

    /// Enable CI/CD mode with machine-readable output
    #[arg(long)]
    pub(crate) cicd: bool,

    /// Export CI/CD report to JSON file
    #[arg(long, value_name = "FILE")]
    pub(crate) cicd_report: Option<PathBuf>,

    /// Exit with non-zero code on any errors
    #[arg(long)]
    pub(crate) cicd_strict: bool,
}

#[derive(clap::Args, Debug, Clone)]
pub(crate) struct DistributedArgs {
    /// Enable interpolation mode for Craig interpolant generation
    #[arg(long)]
    pub(crate) interpolate: bool,

    /// Output format for interpolation (smtlib, text, json)
    #[arg(long, value_name = "FORMAT", default_value = "smtlib")]
    pub(crate) interpolate_format: String,

    /// Interpolation algorithm (mcmillan, pudlak, huang)
    #[arg(long, value_name = "ALGORITHM")]
    pub(crate) interpolate_algorithm: Option<String>,

    /// Run as distributed coordinator at HOST:PORT
    #[arg(long, value_name = "HOST:PORT")]
    pub(crate) coordinator: Option<String>,

    /// Run as distributed worker connecting to coordinator at HOST:PORT
    #[arg(long, value_name = "HOST:PORT")]
    pub(crate) worker: Option<String>,

    /// Number of cubes to generate for distributed solving (default: 64)
    #[arg(long, default_value = "64")]
    pub(crate) num_cubes: usize,
}
