//! `nixie-tla` – bounded model checking of a TLA+ specification, from the
//! command line, emitting counterexamples in the Informal Trace Format.
//!
//! # Why this looks like `apalache-mc`
//!
//! Because it has to. The tools that consume TLA+ counterexamples already
//! exist and already call Apalache: `tla-connect`, the model-based testing
//! harness for Rust, builds
//!
//! ```text
//! apalache-mc check --inv=Inv --max-error=N --length=K [--cinit=C] [--view=V] \
//!                   --out-dir=DIR Spec.tla
//! ```
//!
//! collects `*.itf.json` from `DIR`, and replays each trace against a driver.
//! Matching that command line – and the exit codes, which Apalache documents
//! and callers branch on – makes this binary a drop-in: point the tool at it
//! instead and nothing else changes.
//!
//! Where it *cannot* be a drop-in it says so out loud rather than pretending.
//! Those places are listed under `simulate` and `--view` below.
//!
//! # Exit codes
//!
//! Apalache's, which are in turn a subset of TLC's:
//!
//! | code | meaning |
//! |------|---------|
//! | 0    | no counterexample within the bound |
//! | 12   | a counterexample was found |
//! | 75   | the specification could not be evaluated (not lowered, not encoded) |
//! | 120  | the specification does not type check |
//! | 150  | the specification does not parse |
//! | 255  | anything else |
//!
//! Note what 0 does **not** mean. A bounded search that finds nothing is
//! silent about longer behaviours; it is not a proof, and `--length` is part
//! of the answer.

use std::path::{Path, PathBuf};
use std::process::ExitCode;

use nixie_core::TermManager;
use nixie_tla_check::bmc::{Bmc, Outcome, Roles, SetupError, SpecRoles};

/// No counterexample within the bound.
const EXIT_OK: u8 = 0;
/// A counterexample was found.
const EXIT_COUNTEREXAMPLE: u8 = 12;
/// The specification could not be evaluated.
const EXIT_EVAL: u8 = 75;
/// The specification does not type check.
const EXIT_TYPES: u8 = 120;
/// The specification does not parse.
const EXIT_SYNTAX: u8 = 150;
/// Anything else.
const EXIT_SYSTEM: u8 = 255;

/// What the command line asked for.
///
/// `init`, `next` and `inv` are [`Option`]/`Vec` because a `--config=` file
/// can supply them – that is Apalache's precedence: the command line wins,
/// with a warning, and what it does not say comes from the file.
struct Args {
    /// `check` or `simulate`; see `main`'s note on the difference.
    simulate: bool,
    spec: PathBuf,
    /// `--init=`; the `.cfg`'s `INIT` when absent; `Init` when neither says.
    init: Option<String>,
    /// `--next=`; the `.cfg`'s `NEXT` when absent; `Next` when neither says.
    next: Option<String>,
    /// `--inv=NAME` or `--inv=A,B` – a comma-separated list, as in Apalache.
    inv: Option<Vec<String>>,
    /// Extra definitions to assume, from `--cinit`.
    cinit: Option<String>,
    /// Accepted and not used; reported.
    view: Option<String>,
    length: u32,
    max_errors: usize,
    /// `--max-run=`: the number of **simulation** runs. Apalache's meaning,
    /// which is *not* `--max-error`; accepted under `simulate` only.
    max_runs: Option<usize>,
    out_dir: Option<PathBuf>,
    /// `--config=FILE`: a TLC configuration to read roles and constants from.
    config: Option<PathBuf>,
    /// `--no-deadlock`: do not look for deadlocks. Apalache's default is to
    /// look; a `.cfg`'s `CHECK_DEADLOCK FALSE` says the same thing.
    no_deadlock: bool,
    /// `--deadlock`: look for deadlocks under `--temporal` too (off by
    /// default there – see `run`).
    deadlock: bool,
    /// `--seed=N`: the simulation PRNG's seed. Deterministic by design –
    /// the same seed gives byte-identical sampled behaviour, where
    /// Apalache's is not reproducible.
    seed: u64,
    /// `--output-traces`: write `example<k>.itf.json` for each sampled run
    /// (simulate), as Apalache does.
    output_traces: bool,
    /// `--run-dir=DIR`: Apalache's flat mirror of the run output. Nixie has
    /// no timestamped run directories, so this is simply where the files go
    /// when `--out-dir` does not say otherwise.
    run_dir: Option<PathBuf>,
    /// `--max-conflicts=N`: a deterministic per-query budget, in conflicts.
    /// A query that exhausts it reports `Unknown` – the same honest answer
    /// the corpus harness gets from `NIXIE_BMC_CONFLICTS`. Unset: no budget.
    max_conflicts: Option<u64>,
    /// `--sat-relevancy=N`: build the check's solvers with the SAT core's
    /// relevancy search (`nixie_solver`'s `NIXIE_SAT_RELEVANCY`).  `0`, the
    /// default, is the plain search; `2` leaves a variable every clause of
    /// which is satisfied undecided and reads the partial assignment – a
    /// study arm (issue #157): 15–130× on the array-update queries, `unknown`
    /// where a reader of a total assignment refuses the model.
    sat_relevancy: u8,
    /// `--temporal=NAME`: check the temporal property `NAME` with the lasso
    /// encoding (issue #29), in a pass of its own beside the invariants.
    /// Overrides `PROPERTY` in the configuration, with a warning. Apalache's
    /// `check --temporal=P`.
    temporal: Option<String>,
    /// `--paranoid` (issue #20, step 6): probe every frame's containment
    /// obligation at every step – `Init /\ Trans_{<k} /\ ~(v@k \subseteq
    /// U_k)` must be `Unsat` – and refuse the check (exit 255, cause named)
    /// when it is not. Off by default: the frame derivation's fixpoint
    /// argument already guarantees containment, and the probes roughly
    /// double the query count.
    paranoid: bool,
    /// `--no-stutter` (issue #51): build a temporal property's lasso over
    /// `Next` alone, as Apalache's `LoopEncoder` does, instead of over
    /// `[Next]_v = Next \/ UNCHANGED v`. TLA+'s behaviours may stutter
    /// forever in any state, and the default lasso finds the loops that do
    /// – the counterexamples TLC reports, which a fairness assumption rules
    /// out where its action is enabled. Without the stuttering step a
    /// property that only stuttering violates is reported as not violated
    /// within the bound; the answer says which of the two was checked.
    no_stutter: bool,
    /// `--prove` (issue #48): with a temporal property, answer the
    /// **unbounded** question instead of the bounded one – exhaust the
    /// reachable states of the (finite-state) model and either exhibit a
    /// fair violating lasso or prove that none exists. `--length` is not
    /// used; a state space past `--max-states`, an undecided query or a
    /// value that cannot be pinned is `Unknown`, never a proof.
    /// `--prove=ranking` (issue #29, step 6) proves by a ranking function
    /// instead, for a model whose state space need not be finite: a
    /// `p ~> q` property under a WF/SF clause, each condition of the
    /// progress rule proved by `nixie-spacer`; no counterexample is
    /// searched for.
    prove: Option<Prove>,
    /// `--max-states=N`: the proof's budget, in reachable states. `None`
    /// where it was not given: the default is the engine's own.
    max_states: Option<usize>,
    /// `--workers=N` with `--engine=explicit`: the threads a layer of the
    /// search is expanded on.
    workers: usize,
    /// `--engine=explicit`: check by explicit-state search – every
    /// reachable state enumerated, as TLC does – instead of by bounded
    /// unrolling. A complete answer for a finite configuration; `--length`
    /// is not used.
    explicit: bool,
    /// `--reduce[=audit]` with `--engine=explicit`: ample-set partial order
    /// reduction for the invariants and the deadlocks – a state is expanded
    /// through the enabled actions of one process, independent of the rest,
    /// when their successors are all new. `audit` checks what each
    /// reduction rests on, on every state it reduces.
    reduce: Reduce,
    /// `--induct` with `--engine=explicit`: once the search has shown
    /// itself long – 50,000 states and still going – ask the solver the
    /// 1-induction of the state invariants. One it proves holds of every
    /// reachable state and leaves the search; one it does not prove stays,
    /// and the verdict is the search's own. A search that ends before the
    /// gate pays nothing. Not implied by `--reduce`: after the fast branch
    /// an invariant's evaluations cost less than its proof.
    induct: bool,
    /// With `--engine=explicit`, unless `--no-values`: before the first
    /// state, prove the state invariants that hold whatever values the
    /// variables take together. One proved leaves the search, and a run left
    /// with nothing to check searches nothing.
    values: bool,
    /// `--dump=FILE` with `--engine=explicit`: write the state graph to
    /// `FILE` as TLC's `-dump dot,actionlabels` does, every step under the
    /// name of the action that took it.
    dump: Option<PathBuf>,
    /// `--max-memory=SIZE` with `--engine=explicit`: the most the process
    /// may hold for the search, in bytes.
    max_memory: Option<u64>,
    /// `--disk=DIR` with `--engine=explicit`: move the states found earliest
    /// to `DIR` when the memory limit is reached, instead of stopping.
    disk: Option<PathBuf>,
    /// `--disk-after-states=N` with `--disk`: move states to the disk once
    /// more than `N` are held in memory besides the frontier, whatever the
    /// memory.
    disk_after_states: Option<usize>,
    /// `--progress=SECONDS` with `--engine=explicit`: how often a search that
    /// goes on says on stderr how far it is; 0, never.
    progress: u64,
    /// `--coverage` with `--engine=explicit`: report what each action of
    /// `Next` gave the search, those that took no step included.
    coverage: bool,
    /// `--compat=tlc`: read the configuration and report the run as TLC does
    /// (`nixie_tla_check::tlc`); `--compat=apalache`, the default, as
    /// Apalache does.
    tlc: bool,
    /// The options given that a run read as TLC's has no place for.
    not_tlc: Vec<String>,
}

/// How far an explicit search is, on stderr: stdout is the report's.
fn say_progress(p: &nixie_tla_check::explicit::Progress) {
    eprintln!(
        "progress: {} distinct state(s) found, {} of {} expanded at depth {}",
        p.states, p.expanded, p.layer, p.depth
    );
}

/// `--max-memory=SIZE`: a whole number of bytes, or one with a unit – `K`,
/// `M`, `G`, `T`, a `B` after it allowed – each a power of 1024, as TLC's
/// `-Xmx` and the JVM's read them.
fn parse_size(s: &str) -> Result<u64, String> {
    let bad = || {
        format!(
            "`--max-memory` needs a size: a whole number of bytes, or one with K, M, G or T, not `{s}`"
        )
    };
    let digits = s.find(|c: char| !c.is_ascii_digit()).unwrap_or(s.len());
    let (number, unit) = s.split_at(digits);
    let number: u64 = number.parse().map_err(|_| bad())?;
    let power = match unit.trim().to_ascii_uppercase().as_str() {
        "" | "B" => 0,
        "K" | "KB" | "KIB" => 10,
        "M" | "MB" | "MIB" => 20,
        "G" | "GB" | "GIB" => 30,
        "T" | "TB" | "TIB" => 40,
        _ => return Err(bad()),
    };
    number
        .checked_shl(power)
        .ok_or_else(|| format!("`--max-memory={s}` is more than a size can be"))
}

/// How `--reduce` expands a state.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
enum Reduce {
    /// Whole, as always.
    #[default]
    None,
    /// Through an ample set when one qualifies.
    Ample,
    /// The same, with every independence the reduction used checked on the
    /// concrete successors.
    Audit,
}

/// How `--prove` answers the unbounded question.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Prove {
    /// Exhaust the reachable states (issue #48).
    States,
    /// A ranking function and the progress rule (issue #29, step 6).
    Ranking,
}

const USAGE: &str = "\
nixie-tla – bounded model checking of a TLA+ specification

USAGE:
    nixie-tla <check|simulate> [OPTIONS] --out-dir=DIR SPEC.tla

OPTIONS:
    --temporal=NAME     check the temporal property NAME (lasso encoding;
                        a counterexample is a lasso; no lasso within the
                        bound is NOT a proof); overrides PROPERTY in a --config
    --inv=NAMES         the invariant(s) to check, comma-separated
    --init=NAME         the initial-state predicate        [default: Init]
    --next=NAME         the next-state action              [default: Next]
    --length=K          how many steps to unroll           [default: 10]
    --max-error=N       stop after N counterexamples       [default: 1]
    --max-run=N         number of simulation runs (simulate only)
    --cinit=NAME        a definition constraining the CONSTANTs
    --config=FILE       a TLC .cfg supplying roles and constants
    --view=NAME         what makes two counterexamples `the same` one
    --out-dir=DIR       where to write violation<N>.itf.json
    --seed=N            the simulation PRNG seed         [default: 0]
    --max-conflicts=N   per-query solver budget; exhausted = Unknown (deterministic)
    --sat-relevancy=N   SAT relevancy search (0 plain, 2 partial assignment; a study arm)
    --no-deadlock       do not look for deadlocks (default: look)
    --deadlock          look for deadlocks under --temporal too (off there by
                        default: a lasso has none by construction, and the
                        search for one is the hardest query of the run)
    --no-stutter        a temporal property's lasso may not stutter (Apalache's
                        semantics; by default it may, as TLA+'s [Next]_v does)
    --prove             with a temporal property: the unbounded question – exhaust the
                        reachable states and prove no fair lasso violates it, or
                        exhibit one (a finite-state model; --length is not used)
    --prove=ranking     ... or prove it by a ranking function instead: `p ~> q` under a
                        WF/SF clause, each condition of the progress rule proved by
                        nixie-spacer (the state space need not be finite; no
                        counterexample is searched for)
    --engine=explicit   check by explicit-state search, as TLC does: every reachable
                        state enumerated, invariants and deadlocks checked in each,
                        every temporal property decided on the full graph; a complete
                        answer for a finite configuration (--length is not used)
    --reduce[=audit]    with --engine=explicit: ample-set partial order reduction for the
                        invariants and the deadlocks; a state is expanded through the enabled
                        actions of one process, independent of the rest, when their
                        successors are all new; `audit` checks each independence by brute
                        force (off: a step property or a temporal property turns it off)
    --induct            with --engine=explicit: once the search has 50,000 states and still
                        goes on, ask the solver's 1-induction of the state invariants – every
                        step out of a state that satisfies one preserves it; one it proves
                        holds of every reachable state and leaves the search, and the
                        reduction may apply to what is left (each query bounded by 4,000
                        conflicts and 5 s; a search that ends before the gate pays nothing)
    --no-values         with --engine=explicit: check every state invariant on the
                        states. Otherwise the values each variable can take are
                        read off `Init` and `Next` before the first state, and an
                        invariant true of all of them is proved and leaves the
                        search; with --no-deadlock and nothing else to check, no
                        state is searched
    --max-states=N      the proof's budget in reachable states   [default: 10000;
                        with --engine=explicit, 50000000]
                        (exceeded = Unknown, never a proof)
    --progress=SECONDS  with --engine=explicit: how often a search that goes on
                        says on stderr how far it is: the states found, and how many
                        of the current depth's were expanded; 0 = never [default: 60]
    --workers=N         with --engine=explicit: the threads a layer of the breadth-first
                        search is expanded on. The states found, the depth, the states
                        generated and the trace a violation prints are those of one
                        thread, whatever the number; --reduce runs on one thread
                        [default: 1]
    --paranoid          probe every frame's containment obligation; refuse on
                        Sat or Unknown
    --dump=FILE         with --engine=explicit: write the state graph to FILE as TLC's
                        `-dump dot,actionlabels` does, in its format: every state
                        reached with its variables, every step generated under the
                        name of the action that took it, as TLC names it. The
                        whole graph, so not with --reduce or --induct
    --max-memory=SIZE   with --engine=explicit: the most the process may hold for the
                        search; SIZE is bytes, or K, M, G, T (powers of 1024).
                        Read between layers and within one, after the preparation
                        and in the liveness search; reached = Unknown, with the
                        states found and the reason, never a verdict. Off by default
    --disk=DIR          with --engine=explicit, --max-memory or --disk-after-states:
                        when the limit is reached, move the states found earliest
                        to DIR instead of stopping – the same verdicts, counts and
                        traces as in memory, at any --workers; the files are removed
                        at exit; a full disk is an error. Invariants, action
                        invariants and properties' safety conjuncts only: not with
                        --reduce, --dump, or a property decided on the full graph
    --disk-after-states=N   with --disk: move states to the disk once more than N are
                        held in memory besides the frontier, whatever the memory
                        (a repeatable run of the disk)
    --compat=TOOL       whose command line to stand in for: `apalache` (the
                        default) or `tlc`. With `tlc` the run is TLC's: the
                        configuration is SPEC.cfg unless --config names
                        another, the search is the explicit-state one, and
                        the report on stdout and the exit code are TLC
                        2.19's. Takes --config, --workers, --coverage,
                        --dump, --no-deadlock and --max-states
    --coverage          with --engine=explicit: report, per action of `Next`, the
                        distinct states it was first to reach and the steps it
                        generated, as TLC's `-coverage` heads each action; one that
                        took no step is said to be never taken, where the search
                        was complete. Not with --reduce
    --output-traces     write example<k>.itf.json (simulate)
    --no-cfg            accepted, no effect (a .cfg is not read by default)
    -h, --help          this text
    --version, -V       the version, `nixie-tla 0.4.9`

A TLC configuration is read only when --config names it, which is Apalache's
default since 0.25.0; a SPEC.cfg next to the spec produces a hint, nothing
more. In the file, INIT/NEXT/SPECIFICATION/INVARIANT, PROPERTY, CONSTANTS,
CONSTRAINT, ACTION_CONSTRAINT and CHECK_DEADLOCK are honoured, and a
command-line option overrides the file's value with a warning. A check is
one pass for the invariants and deadlocks, then one per temporal property.
SPECIFICATION must name a formula of the form Init /\\ [][Next]_vars: the
action may be written inside the brackets and several state-level conjuncts
are conjoined, as TLC reads them. A fairness conjunct in it (WF, SF, also
per process: \\A self \\in Node : WF_vars(step(self))) is announced; for a
temporal property it is ASSUMED, so a lasso is reported only when it is a
behaviour of the full specification; invariants and deadlocks are checked on
the safety fragment, as TLC and Apalache check them. A fairness clause that
cannot be assumed faithfully is declined by name (75). Any other temporal
clause is declined by name (75), never ignored.

A temporal property's lasso is built over `[Next]_v`, stuttering step
included: every behaviour of `Init /\\ [][Next]_v` may stutter forever in
any state, so a loop that stutters is a counterexample a liveness property
without a fairness assumption is usually violated by, and a fairness
assumption rules it out where its action is enabled. `--no-stutter` builds
the lasso over `Next` alone, as Apalache does; an answer so established
says so.

A proved property is exit 0 with its own outcome line; a fair violating
lasso the proof finds is exit 12 like any counterexample, and replayed.

EXIT CODES
    0 no counterexample within the bound   12 counterexample found
   75 could not be evaluated              120 does not type check
  150 does not parse                      255 other
";

fn parse_args() -> Result<Args, String> {
    let mut it = std::env::args().skip(1);
    let Some(mode) = it.next() else {
        return Err(USAGE.to_string());
    };
    if mode == "-h" || mode == "--help" {
        return Err(USAGE.to_string());
    }
    // The subcommand surface (ApalacheCommand). `check` and `simulate` are
    // the checking modes; `parse` and `typecheck` are thin wrappers over
    // this binary's own front end and return their own exit codes (150
    // syntax, 120 types); everything else Apalache spells is refused with
    // the reason, which a script can read, rather than a usage dump.
    match mode.as_str() {
        "check" | "simulate" => {}
        // (parse/typecheck are intercepted in `main` before option parsing.)
        "transpile" => {
            return Err("error: `transpile` is not supported; this checker has no \\
                 intermediate-format output, only `--out-dir` traces"
                .to_string());
        }
        "server" => {
            // Intercepted in `main` before option parsing, like `parse`.
            return Err(USAGE.to_string());
        }
        "config" | "test" | "trace" => {
            return Err(format!(
                "error: `{mode}` is not supported; `check` (and `parse`/`typecheck`) \\
                 are this binary's modes"
            ));
        }
        other => return Err(format!("unknown mode `{other}`\n\n{USAGE}")),
    }
    let simulate = mode == "simulate";
    let mut a = Args {
        simulate,
        spec: PathBuf::new(),
        init: None,
        next: None,
        inv: None,
        cinit: None,
        view: None,
        length: 10,
        max_errors: 1,
        max_runs: None,
        seed: 0,
        output_traces: false,
        out_dir: None,
        config: None,
        no_deadlock: false,
        deadlock: false,
        run_dir: None,
        temporal: None,
        max_conflicts: None,
        sat_relevancy: 0,
        paranoid: false,
        no_stutter: false,
        prove: None,
        max_states: None,
        workers: 1,
        explicit: false,
        reduce: Reduce::None,
        induct: false,
        values: true,
        dump: None,
        max_memory: None,
        disk: None,
        disk_after_states: None,
        progress: 60,
        coverage: false,
        tlc: false,
        not_tlc: Vec::new(),
    };
    let mut spec: Option<PathBuf> = None;
    for arg in it {
        // Apalache spells every option `--name=value`, so that is the only
        // form accepted: a caller that writes `--inv Inv` gets told, rather
        // than silently checking a specification with no invariant.
        if let Some(rest) = arg.strip_prefix("--") {
            let (name, value) = match rest.split_once('=') {
                Some((n, v)) => (n, Some(v)),
                None => (rest, None),
            };
            let need = |v: Option<&str>| -> Result<String, String> {
                v.map(std::string::ToString::to_string)
                    .ok_or_else(|| format!("`--{name}` needs a value: `--{name}=…`"))
            };
            // What TLC takes from its command line, by this binary's names;
            // the rest of what it is asked stands in the configuration.
            if !matches!(
                name,
                "compat"
                    | "config"
                    | "workers"
                    | "coverage"
                    | "dump"
                    | "deadlock"
                    | "no-deadlock"
                    | "max-states"
                    | "engine"
            ) {
                a.not_tlc.push(format!("--{name}"));
            }
            match name {
                "help" => return Err(USAGE.to_string()),
                // A comma-separated list, as in Apalache: `--inv=A,B` checks
                // both. An empty entry is a typing slip, not "no invariant".
                "inv" => {
                    let raw = need(value)?;
                    let parts: Vec<String> = raw
                        .split(',')
                        .map(str::trim)
                        .map(std::string::ToString::to_string)
                        .filter(|p| !p.is_empty())
                        .collect();
                    if parts.is_empty() {
                        return Err("`--inv` needs at least one name".to_string());
                    }
                    a.inv = Some(parts);
                }
                "temporal" => a.temporal = Some(need(value)?),
                "max-conflicts" | "max-conflict" => {
                    a.max_conflicts = Some(
                        need(value)?
                            .parse()
                            .map_err(|_| "`--max-conflicts` needs a whole number".to_string())?,
                    )
                }
                "sat-relevancy" | "sat_relevancy" => {
                    a.sat_relevancy = need(value)?
                        .parse()
                        .map_err(|_| "`--sat-relevancy` needs 0, 1 or 2".to_string())?;
                }
                "init" => a.init = Some(need(value)?),
                "next" => a.next = Some(need(value)?),
                "cinit" => a.cinit = Some(need(value)?),
                "view" => a.view = Some(need(value)?),
                "seed" => {
                    a.seed = need(value)?
                        .parse()
                        .map_err(|_| "`--seed` needs a whole number".to_string())?;
                }
                "output-traces" => a.output_traces = true,
                "out-dir" => a.out_dir = Some(PathBuf::from(need(value)?)),
                "config" => a.config = Some(PathBuf::from(need(value)?)),
                "no-deadlock" => a.no_deadlock = true,
                "deadlock" => a.deadlock = true,
                "paranoid" => a.paranoid = true,
                "induct" => a.induct = true,
                "no-values" => a.values = false,
                "dump" => a.dump = Some(PathBuf::from(need(value)?)),
                "max-memory" => a.max_memory = Some(parse_size(&need(value)?)?),
                "disk" => a.disk = Some(PathBuf::from(need(value)?)),
                "disk-after-states" => {
                    a.disk_after_states =
                        Some(need(value)?.parse().map_err(|_| {
                            "`--disk-after-states` needs a whole number".to_string()
                        })?);
                }
                "progress" => {
                    a.progress = need(value)?
                        .parse()
                        .map_err(|_| "`--progress` needs a whole number of seconds".to_string())?;
                }
                "coverage" => a.coverage = true,
                "compat" => {
                    a.tlc = match need(value)?.as_str() {
                        "tlc" => true,
                        "apalache" => false,
                        other => {
                            return Err(format!(
                                "`--compat` takes `apalache` (the default) or `tlc`, not `{other}`"
                            ));
                        }
                    };
                }
                "no-stutter" => a.no_stutter = true,
                "prove" => {
                    a.prove = Some(match value {
                        None | Some("states") => Prove::States,
                        Some("ranking") => Prove::Ranking,
                        Some(other) => {
                            return Err(format!(
                                "`--prove` takes `states` (the default) or `ranking`, not \
                                 `{other}`"
                            ));
                        }
                    });
                }
                "engine" => {
                    a.explicit = match need(value)?.as_str() {
                        "explicit" => true,
                        "bmc" => false,
                        other => {
                            return Err(format!(
                                "`--engine` takes `bmc` (the default) or `explicit`, not `{other}`"
                            ));
                        }
                    };
                }
                "reduce" => {
                    a.reduce = match value {
                        None | Some("ample") => Reduce::Ample,
                        Some("audit") => Reduce::Audit,
                        Some(other) => {
                            return Err(format!(
                                "`--reduce` takes `ample` (the default) or `audit`, not `{other}`"
                            ));
                        }
                    };
                }
                "max-states" => {
                    a.max_states = Some(
                        need(value)?
                            .parse()
                            .map_err(|_| "`--max-states` needs a whole number".to_string())?,
                    );
                }
                "workers" => {
                    a.workers = need(value)?
                        .parse()
                        .map_err(|_| "`--workers` needs a whole number".to_string())?;
                    if a.workers == 0 {
                        return Err("`--workers` needs at least one thread".to_string());
                    }
                }
                // Accepted, no effect: a `.cfg` is not read by default any
                // more (see `run`), so there is nothing left to turn off.
                // Kept rather than rejected so a caller scripted against
                // older Nixie, or against TLC, does not break.
                "no-cfg" => {
                    eprintln!(
                        "note: `--no-cfg` has no effect: a `.cfg` is read only with --config"
                    );
                }
                "length" => {
                    a.length = need(value)?
                        .parse()
                        .map_err(|_| "`--length` needs a whole number".to_string())?;
                }
                "max-error" => {
                    a.max_errors = need(value)?
                        .parse()
                        .map_err(|_| "`--max-error` needs a whole number".to_string())?;
                }
                // Apalache's `--max-run` is the number of random simulation
                // runs – emphatically not `--max-error`. Accepting it as an
                // alias silently changed how many counterexamples a caller
                // asked for, which changes the verdict surface, not the
                // plumbing.
                "max-run" => {
                    a.max_runs = Some(
                        need(value)?
                            .parse()
                            .map_err(|_| "`--max-run` needs a whole number".to_string())?,
                    );
                }
                // ======== the option table for everything else ========
                //
                // One line per option, each in exactly one of three classes:
                // * `Implemented` – handled above;
                // * `AcceptedNoEffect` – performance-only knobs Apalache
                //   documents; accepted with a printed note so scripts do
                //   not break, and **never** an option that changes a
                //   verdict (`--view`, `--no-deadlock`, `--max-run`,
                //   `--temporal`, `--config` are all handled for real above
                //   or refused);
                // * `Refused` – semantics Nixie does not have, with the
                //   reason said out loud (exit 255, not a silent ignore).
                other => match other {
                    "debug"
                    | "profiling"
                    | "smtprof"
                    | "write-intermediate"
                    | "features"
                    | "algo"
                    | "smt-encoding"
                    | "smt-solver"
                    | "tuning-options"
                    | "tuning-options-file"
                    | "discard-disabled" => {
                        eprintln!(
                            "note: `--{other}` is accepted and has no effect here; it is a \\
                             performance knob of Apalache's, not a verdict input"
                        );
                    }
                    "run-dir" => {
                        // Accepted and honoured as the output directory's
                        // flat mirror, below.
                        let v = need(value)?;
                        a.run_dir = Some(PathBuf::from(v));
                    }
                    "timeout-smt" => {
                        return Err(
                            "error: `--timeout-smt` is refused: this checker's budget is a \\
                             deterministic conflict count (NIXIE_BMC_CONFLICTS), and a \\
                             wall-clock timeout would make verdicts machine-load-dependent"
                                .to_string(),
                        );
                    }
                    other => {
                        return Err(format!("unknown option `--{other}`\n\n{USAGE}"));
                    }
                },
            }
        } else if spec.is_none() {
            spec = Some(PathBuf::from(arg));
        } else {
            return Err(format!("more than one specification given: `{arg}`"));
        }
    }
    a.spec = spec.ok_or_else(|| format!("no specification given\n\n{USAGE}"))?;
    Ok(a)
}

/// `server [--port=N] [--address=A]`: Apalache's command executor over
/// gRPC (issue #30), on the default port 8822 as `apalache-mc server`.
/// The exit code is 255 when the port cannot be bound.
#[cfg(feature = "server")]
fn server_mode(args: Vec<String>) -> u8 {
    let mut config = nixie_tla_check::server::ServerConfig::default();
    let mut it = args.into_iter();
    while let Some(arg) = it.next() {
        match arg.as_str() {
            "--port" | "--address" => {
                let Some(value) = it.next() else {
                    eprintln!("error: `{arg}` needs a value: `{arg}=…`");
                    return EXIT_SYSTEM;
                };
                if arg == "--port" {
                    config.port = value.parse().unwrap_or(8822);
                } else {
                    config.address = value;
                }
            }
            _ if arg.starts_with("--port=") => {
                config.port = arg["--port=".len()..].parse().unwrap_or(8822);
            }
            _ if arg.starts_with("--address=") => {
                config.address = arg["--address=".len()..].to_string();
            }
            "--help" | "-h" => {
                eprintln!("usage: nixie-tla server [--port=N] [--address=A]");
                return EXIT_OK;
            }
            other => {
                eprintln!("error: unknown option `{other}` for `server`");
                return EXIT_SYSTEM;
            }
        }
    }
    if let Err(e) = nixie_tla_check::server::serve(config) {
        eprintln!("Error while starting the nixie-tla server: {e}");
        return EXIT_SYSTEM;
    }
    EXIT_OK
}

/// Without the `server` feature the mode is refused by name, with the build
/// that has it: the gRPC stack is opt-in, and the CLI's drop-in path needs
/// none of it.
#[cfg(not(feature = "server"))]
fn server_mode(_args: Vec<String>) -> u8 {
    eprintln!(
        "error: this build of nixie-tla has no `server` mode; build it with \
         `cargo build --release -p nixie-tla-check --features server`"
    );
    EXIT_SYSTEM
}

/// `parse` and `typecheck`: the loader and the inferencer, alone.
///
/// Apalache has these as their own subcommands, and a ported script uses
/// them as a cheap syntax gate. The exits are the checking codes that
/// match: 150 for a file that does not parse, 120 for one that does not
/// type check, 0 otherwise – and nothing is *checked*.
fn front_end_mode(mode: &str, it: &mut impl Iterator<Item = String>) -> u8 {
    // Only the spec path (and `--config`, for the constants a type check
    // may need) makes sense here; everything else is a checking option.
    let mut spec: Option<PathBuf> = None;
    for arg in it {
        if arg.starts_with("--config=") {
            // Accepted so a scripted pipeline does not break; the constants
            // it names matter to , not to a syntax/type gate over
            // the module as written.
        } else if arg.starts_with("--") {
            eprintln!(
                "error: `{arg}` is a checking option; `{mode}` takes only the spec path and --config="
            );
            println!("EXITCODE: ERROR ({EXIT_SYSTEM})");
            return EXIT_SYSTEM;
        } else if spec.is_none() {
            spec = Some(PathBuf::from(arg));
        } else {
            eprintln!("more than one specification given: `{arg}`");
            println!("EXITCODE: ERROR ({EXIT_SYSTEM})");
            return EXIT_SYSTEM;
        }
    }
    let Some(spec) = spec else {
        eprintln!("no specification given");
        println!("EXITCODE: ERROR ({EXIT_SYSTEM})");
        return EXIT_SYSTEM;
    };
    if !spec.exists() {
        eprintln!("error: no such file: {}", spec.display());
        println!("EXITCODE: ERROR ({EXIT_SYSTEM})");
        return EXIT_SYSTEM;
    }
    let mut loader =
        nixie_tla_syntax::Loader::new().with_library(nixie_tla_check::library::apalache());
    if let Some(dir) = spec.parent().filter(|d| !d.as_os_str().is_empty()) {
        loader = loader.with_search_path(dir);
    }
    if let Ok(lib) = std::env::var("NIXIE_TLA_LIB") {
        for d in lib.split(':').filter(|d| !d.is_empty()) {
            loader = loader.with_search_path(Path::new(d));
        }
    }
    let loaded = match loader.load(&spec) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("could not load {}: {e}", spec.display());
            println!("Parser has found an error");
            println!("EXITCODE: ERROR ({EXIT_SYNTAX})");
            return EXIT_SYNTAX;
        }
    };
    if let Some(why) = unsound_modules(&loaded, &spec) {
        eprintln!("could not load {}: {why}", spec.display());
        println!("Parser has found an error");
        println!("EXITCODE: ERROR ({EXIT_SYNTAX})");
        return EXIT_SYNTAX;
    }
    if mode == "parse" {
        println!("Parser has found no errors");
        println!("EXITCODE: OK");
        return EXIT_OK;
    }
    // typecheck: infer every zero-argument definition, and say which name
    // failed if one does.
    let Some(module) = loaded.root_module() else {
        println!("Type checker has found an error");
        println!("EXITCODE: ERROR ({EXIT_SYNTAX})");
        return EXIT_SYNTAX;
    };
    let mut low = nixie_tla::Lowerer::new();
    low.add_spec(&loaded);
    let mut inf = nixie_tla::types::Inference::new();
    let mut failures = Vec::new();
    for unit in &module.units {
        if let nixie_tla_syntax::UnitKind::OpDef {
            name, params, body, ..
        } = &unit.kind
            && params.is_empty()
            && let Ok(k) = low.lower(body)
            && inf.infer(&k).is_err()
        {
            failures.push(name.name.clone());
        }
    }
    if failures.is_empty() {
        println!("Type checker has found no errors");
        println!("EXITCODE: OK");
        EXIT_OK
    } else {
        for name in &failures {
            eprintln!("error: `{name}` does not type check");
        }
        println!("Type checker has found an error");
        println!("EXITCODE: ERROR ({EXIT_TYPES})");
        EXIT_TYPES
    }
}

/// The solver's diagnostics are `tracing` targets, and a target the
/// subscriber leaves off evaluates nothing: `RUST_LOG` names the targets
/// to read (`RUST_LOG=nixie_solver::sets=debug,nixie_solver::model=debug`
/// for a set reduction's survey and the model builder's readings), and
/// with it unset nothing is installed and nothing is evaluated.
fn install_tracing() {
    let Ok(directives) = std::env::var("RUST_LOG") else {
        return;
    };
    if directives.trim().is_empty() {
        return;
    }
    let subscriber = tracing_subscriber::FmtSubscriber::builder()
        .with_writer(std::io::stderr)
        .with_ansi(false)
        .with_env_filter(tracing_subscriber::EnvFilter::new(directives))
        .finish();
    if let Err(e) = tracing::subscriber::set_global_default(subscriber) {
        eprintln!("nixie-tla: no tracing subscriber installed: {e}");
    }
}

/// Global allocator: mimalloc, as the `nixie` CLI's. The explicit-state
/// engine's evaluator is allocation-bound – values, sets and environment
/// entries made and dropped at every step of a walk – and spent half its
/// time in the system allocator.
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

/// The solver's proof budget where `--max-states` does not give one.
const PROOF_STATES: usize = 10_000;

/// This binary's version, as a script that pins one reads it back.
const VERSION: &str = env!("CARGO_PKG_VERSION");

fn main() -> ExitCode {
    install_tracing();
    // `--version` is answered wherever it stands on the command line, with
    // the version alone and exit 0: a recipe that pins a build greps for it
    // before it runs anything (TLC's own banner is not on the command line).
    if std::env::args()
        .skip(1)
        .any(|a| a == "--version" || a == "-V")
    {
        println!("nixie-tla {VERSION}");
        return ExitCode::from(EXIT_OK);
    }
    // `parse`/`typecheck` exit with their own codes (150/120), which the
    // `Result<String, _>` plumbing of the option parser cannot carry; they
    // are intercepted here, before option parsing proper.
    let mut argv = std::env::args().skip(1);
    let Some(mode) = argv.next() else {
        eprintln!("{USAGE}");
        return ExitCode::from(EXIT_SYSTEM);
    };
    if mode == "parse" || mode == "typecheck" {
        let mut rest: Vec<String> = argv.collect();
        rest.reverse();
        let mut it = rest.into_iter();
        return ExitCode::from(front_end_mode(&mode, &mut it));
    }
    if mode == "server" {
        return ExitCode::from(server_mode(argv.collect()));
    }
    let args = match parse_args() {
        Ok(a) => a,
        Err(msg) => {
            eprintln!("{msg}");
            return ExitCode::from(EXIT_SYSTEM);
        }
    };
    ExitCode::from(run(&args))
}

#[allow(clippy::too_many_lines)]
/// The `simulate` arm: sampled behaviours (issue #28), not a search. The
/// exit codes are Apalache's, and the "no error" message says what it is
/// about – the sampled runs, never an exhaustive claim.
fn run_simulate(args: &Args, bmc: &mut Bmc, tm: &mut TermManager) -> u8 {
    let runs = args.max_runs.unwrap_or(100);
    let outcome = match bmc.simulate(runs, args.length, args.seed, args.output_traces, tm) {
        Ok(o) => o,
        Err(e) => {
            eprintln!("{e}");
            return exit_for(&e);
        }
    };
    use nixie_tla_check::bmc::SimOutcome;
    match outcome {
        SimOutcome::NoErrorInSampledRuns { runs, dead_ends } => {
            if args.output_traces
                && let Some(dir) = args.out_dir.as_ref().or(args.run_dir.as_ref())
            {
                let name = args
                    .spec
                    .file_name()
                    .and_then(|n| n.to_str())
                    .unwrap_or("spec");
                for (run, trace) in bmc.sampled_traces() {
                    if let Some(doc) = bmc.trace_itf(trace, name)
                        && let Ok(text) = serde_json::to_string_pretty(&doc)
                        && std::fs::create_dir_all(dir).is_ok()
                        && std::fs::write(dir.join(format!("example{run}.itf.json")), text).is_ok()
                    {
                        println!(
                            "  wrote {}",
                            dir.join(format!("example{run}.itf.json")).display()
                        );
                    }
                }
            }
            println!(
                "The outcome is: NoError in {runs} sampled run(s) ({dead_ends} dead-ended \
                 early); this is a sample, not an exhaustive search"
            );
            println!("EXITCODE: OK");
            EXIT_OK
        }
        SimOutcome::Violation { run, step } => {
            println!("counterexample in run {run}: {step} step(s)");
            if let Some(v) = bmc.verification() {
                println!("  independently replayed: {}", describe(v));
            }
            if args.output_traces
                && let Some(dir) = args.out_dir.as_ref().or(args.run_dir.as_ref())
            {
                let name = args
                    .spec
                    .file_name()
                    .and_then(|n| n.to_str())
                    .unwrap_or("spec");
                match write_itf_as("example", bmc, dir, name, run) {
                    Ok(path) => println!("  wrote {path}"),
                    Err(code) => return code,
                }
            }
            println!("The outcome is: Error");
            println!("EXITCODE: ERROR (12)");
            EXIT_COUNTEREXAMPLE
        }
        SimOutcome::Unknown(why) => {
            eprintln!("undecided: {why}");
            println!("The outcome is: Unknown");
            println!("EXITCODE: ERROR (255)");
            EXIT_SYSTEM
        }
    }
}

fn run(args: &Args) -> u8 {
    if args.tlc {
        return run_as_tlc(args);
    }
    // `simulate` is accepted because it is `tla-connect`'s default mode, and
    // it does **not** do what Apalache's does. Apalache simulates: it walks
    // random behaviours, cheaply, without exhausting the space. This is a
    // bounded *exhaustive* check, which finds a counterexample within
    // `--length` whenever one exists – stronger per trace and far more
    // expensive at the lengths simulation is usually run at. Said out loud
    // because a caller that asked for cheap sampling and got exhaustive
    // search deserves to know why it is slow.
    if args.simulate {
        // `--max-run` counts simulation runs. Under `check` it is refused
        // rather than reinterpreted – the old alias made `--max-run=5`
        // mean `--max-error=5`, which is a different number of *answers*,
        // not a different pace.
    } else if let Some(runs) = args.max_runs {
        eprintln!(
            "error: `--max-run={runs}` is a `simulate` option (the number of \
             random runs); `check` has no use for it. For several \
             counterexamples, that is `--max-error`."
        );
        return EXIT_SYSTEM;
    }
    // `--view=V` decides what makes two counterexamples *the same one*:
    // with it, `--max-error=N` returns N traces distinct under the view;
    // without it, more than one counterexample cannot be made distinct and
    // Apalache refuses the combination (`ApalacheConfigResolver`: "when
    // maxError > 1, a view is required").
    if args.max_errors > 1 && args.view.is_none() {
        eprintln!(
            "error: --max-error={} requires --view: without a view every further \
             counterexample is near-duplicate of the first, and Apalache refuses the \
             combination",
            args.max_errors
        );
        return EXIT_SYSTEM;
    }
    // Apalache's stdout contract: the output directory line up front, the
    // outcome line at the end, the exit code restated last. Scripts grep
    // for these; see `Tool.scala`'s EXITCODE lines.
    if let Some(dir) = args.out_dir.as_ref().or(args.run_dir.as_ref()) {
        let _ = std::fs::create_dir_all(dir);
        println!("Output directory: {}", dir.display());
    }

    // A missing file or a foreign extension is an invocation error (255), not
    // a parse error (150): Apalache's split, and the one a wrapper can act on
    // – 150 says "your specification is malformed", 255 says "you pointed me
    // at the wrong thing".
    if !args.spec.exists() {
        eprintln!("error: no such file: {}", args.spec.display());
        return EXIT_SYSTEM;
    }
    if args.spec.extension().and_then(|e| e.to_str()) != Some("tla") {
        eprintln!("error: {}: expected a .tla file", args.spec.display());
        return EXIT_SYSTEM;
    }

    let mut loader =
        nixie_tla_syntax::Loader::new().with_library(nixie_tla_check::library::apalache());
    // The specification's own directory, so `EXTENDS` of a sibling module
    // resolves the way it does for every other TLA+ tool.
    if let Some(dir) = args.spec.parent().filter(|d| !d.as_os_str().is_empty()) {
        loader = loader.with_search_path(dir);
    }
    if let Ok(lib) = std::env::var("NIXIE_TLA_LIB") {
        for d in lib.split(':').filter(|d| !d.is_empty()) {
            loader = loader.with_search_path(Path::new(d));
        }
    }
    let spec = match loader.load(&args.spec) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("could not load {}: {e}", args.spec.display());
            return EXIT_SYNTAX;
        }
    };
    if let Some(why) = unsound_modules(&spec, &args.spec) {
        eprintln!("could not load {}: {why}", args.spec.display());
        return EXIT_SYNTAX;
    }
    let Some(module) = spec.root_module() else {
        eprintln!("{} has no module", args.spec.display());
        return EXIT_SYNTAX;
    };

    // A TLC configuration is read **only** when `--config` names it. That is
    // Apalache's own default (flipped in 0.25.0), and the divergence was
    // dangerous in both directions: reading `<Spec>.cfg` unasked applied its
    // `CONSTRAINT` – pruning exactly the behaviour a violation lived in –
    // while a caller porting from TLC expected `CONSTANTS` to pin what made
    // the spec finite. With `--config` the file supplies `INIT`, `NEXT`,
    // `INVARIANT` and `CONSTANTS`, and a command-line value overrides the
    // file's with a warning, which is `ApalacheConfigResolver`'s precedence.
    let cfg_default_path = args.spec.with_extension("cfg");
    let mut config = nixie_tla_syntax::TlcConfig::default();
    let mut cfg_init: Option<String> = None;
    let mut cfg_next: Option<String> = None;
    // The roles a `SPECIFICATION` formula names: each a definition's name or
    // a formula written inline, read in the module its conjunct was written
    // in (issue #46).
    let mut spec_form: Option<nixie_tla_syntax::SafetyForm<'_>> = None;
    // The fairness the formula also states: assumed by a temporal property's
    // pass (issue #47), announced for the invariants pass, which it does not
    // change. Said out loud below, before anything is checked.
    let mut cfg_fairness: Vec<nixie_tla_syntax::FairnessClause<'_>> = Vec::new();
    let mut cfg_invariants: Vec<String> = Vec::new();
    let mut cfg_deadlock: Option<bool> = None;
    match &args.config {
        Some(path) => {
            if !path.exists() {
                eprintln!(
                    "error: specified TLC config file not found: {}",
                    path.display()
                );
                return EXIT_SYSTEM;
            }
            let text = match std::fs::read_to_string(path) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("error: {}: {e}", path.display());
                    return EXIT_SYSTEM;
                }
            };
            config = match nixie_tla_syntax::parse_config(&text) {
                Ok(c) => c,
                Err(e) => {
                    eprintln!("could not parse {}: {e}", path.display());
                    return EXIT_SYSTEM;
                }
            };
            match config.behavior.clone() {
                nixie_tla_syntax::BehaviorSpec::InitNext { init, next } => {
                    cfg_init = Some(init);
                    cfg_next = Some(next);
                }
                // No INIT/NEXT in the file: the defaults or the command line
                // decide, exactly as when there is no file at all.
                nixie_tla_syntax::BehaviorSpec::Unspecified => {}
                // `SPECIFICATION Spec`, where `Spec == Init /\ [][Next]_vars`
                // (issue #46). Read for the two roles a bounded check
                // unrolls: `[Next]_vars` is `Next` or a stuttering step, and
                // a stuttering step reaches no new state, so the states an
                // invariant is checked over are the ones `INIT Init` /
                // `NEXT Next` check over – which is how TLC and Apalache both
                // read the form. A fairness conjunct is reported and left
                // unassumed (said out loud below, where it matters whether
                // the check is for invariants or for a liveness property).
                // Anything else in the formula – `[]P`, a second action – is
                // refused **by name**: a clause that excludes states or steps
                // cannot be dropped from a check that then reports on the
                // specification.
                nixie_tla_syntax::BehaviorSpec::Temporal(name) => {
                    // The configuration's boolean constants settle a guarded
                    // conjunct (`Fair => WF_vars(A)`), as TLC reads it, and
                    // its `x <- Def` replacements are what a guard's names
                    // stand for when it is read.
                    let constant = |n: &str| match config.assignments.get(n) {
                        Some(nixie_tla_syntax::ConfigValue::Bool(b)) => Some(*b),
                        _ => None,
                    };
                    let replaced = |n: &str| {
                        config
                            .replacements
                            .get(n)
                            .filter(|r| r.module.is_none())
                            .and_then(|r| {
                                nixie_tla_syntax::visible_definition(&spec, module, &r.to)
                            })
                            .filter(|d| d.params.is_empty())
                    };
                    match nixie_tla_syntax::safety_form_configured(
                        &spec,
                        module,
                        &nixie_tla_syntax::check_spec(&spec),
                        &name,
                        &constant,
                        &replaced,
                    ) {
                        Ok(form) => {
                            // Apalache's own three lines, in its own words.
                            println!(
                                "  > {}: Using SPECIFICATION {name}",
                                path.file_name()
                                    .and_then(|n| n.to_str())
                                    .unwrap_or("config")
                            );
                            let (init, next) = (form.init_name(), form.next_name());
                            println!(
                                "  > Set the initialization predicate to {}",
                                describe_roles(&form.init)
                            );
                            println!(
                                "  > Set the transition predicate to {}",
                                form.next.describe()
                            );
                            cfg_init = init.map(std::string::ToString::to_string);
                            cfg_next = next.map(std::string::ToString::to_string);
                            let nixie_tla_syntax::SafetyForm {
                                init,
                                next,
                                fairness,
                                subscript,
                                settled,
                            } = form;
                            for g in &settled {
                                println!(
                                    "  > The configuration's constants settle `{}` ({}): {}",
                                    g.rendered,
                                    g.span,
                                    if g.holds {
                                        "its guard holds, so what it guards is part of the \
                                         specification"
                                    } else {
                                        "its guard is false, so it adds nothing"
                                    }
                                );
                            }
                            cfg_fairness = fairness;
                            // The subscript stays with the roles for a
                            // liveness check (issue #51); the invariants
                            // pass reads none of the three forms' fairness.
                            spec_form = Some(nixie_tla_syntax::SafetyForm {
                                init,
                                next,
                                fairness: Vec::new(),
                                subscript,
                                settled: Vec::new(),
                            });
                        }
                        Err(e) => {
                            // Where the formula is defined, for the location
                            // in the diagnostic: it need not be this file.
                            let in_module =
                                nixie_tla_syntax::visible_definition(&spec, module, &name)
                                    .map(|d| format!(" (module {})", d.module.name.name))
                                    .unwrap_or_default();
                            eprintln!(
                                "error: {} names SPECIFICATION {name}{in_module}, which cannot \
                                 be checked as written: {e}",
                                path.display()
                            );
                            // Only a clause that changes the question gets
                            // the note: fairness is reported, not refused.
                            use nixie_tla_syntax::UnsupportedClause;
                            if matches!(
                                &e,
                                nixie_tla_syntax::BehaviorFormError::Unsupported(
                                    UnsupportedClause::Other { .. }
                                )
                            ) {
                                eprintln!(
                                    "note: a temporal clause other than fairness excludes states or \
                                     steps from the specification; this checker cannot preserve it, \
                                     and ignoring it would answer a different question. To check \
                                     the invariants of the safety fragment alone, write `INIT \
                                     <init>` and `NEXT <next>` in the configuration"
                                );
                            }
                            return EXIT_EVAL;
                        }
                    }
                }
            }
            cfg_invariants = config.invariants.clone();
            if let Some(deadlock) = config.check_deadlock {
                cfg_deadlock = Some(deadlock);
            }
        }
        None => {
            // Apalache's own hint, in its own words – including naming the
            // file by its *name*, not the caller's whole path, which is what
            // `warnIfTLCConfigIsPresent` prints.
            if cfg_default_path.exists() {
                let name = args
                    .spec
                    .file_stem()
                    .and_then(|s| s.to_str())
                    .unwrap_or("spec");
                eprintln!(
                    "  > TLC config file found in specification directory. To \
                     enable it, pass --config={name}.cfg."
                );
            }
        }
    }

    // Precedence: the command line wins, with a warning naming both sides –
    // `ApalacheConfigResolver.overrideString`'s contract, which a caller
    // scripts against.
    let resolve = |cli: &Option<String>, cfg: Option<String>, what: &str| -> String {
        match (cli, cfg) {
            (Some(c), Some(f)) => {
                eprintln!("warning: --{what}={c} overrides `{what}` from the config ({f})");
                c.clone()
            }
            (Some(c), None) => c.clone(),
            (None, Some(f)) => f,
            (None, None) => String::new(),
        }
    };
    let init = resolve(&args.init, cfg_init, "init");
    let init = if init.is_empty() {
        "Init".to_string()
    } else {
        init
    };
    let next = resolve(&args.next, cfg_next, "next");
    let next = if next.is_empty() {
        "Next".to_string()
    } else {
        next
    };
    // Under `SPECIFICATION Spec` the formula names both roles. A
    // command-line `--init`/`--next` would override one half of it and check
    // a specification the configuration does not describe, so – unlike the
    // `INIT`/`NEXT` case below, where the override is Apalache's own
    // contract – it is refused rather than applied or ignored.
    if matches!(config.behavior, nixie_tla_syntax::BehaviorSpec::Temporal(_)) {
        let (i, n) = (&args.init, &args.next);
        if i.is_some() || n.is_some() {
            eprintln!(
                "error: --init/--next cannot be combined with a SPECIFICATION in the config: \
                 `{}` names the initial predicate and the action itself. To check other \
                 definitions, write INIT/NEXT in the configuration",
                match &config.behavior {
                    nixie_tla_syntax::BehaviorSpec::Temporal(t) => t.as_str(),
                    _ => unreachable!("checked just above"),
                }
            );
            return EXIT_SYSTEM;
        }
    }
    // The deadlock setting, Apalache's precedence: the command line wins
    // over the `.cfg`, with the warning `resolveDeadlockSetting` prints.
    let check_deadlocks = if args.no_deadlock {
        if cfg_deadlock == Some(true) {
            eprintln!("warning: TLC CHECK_DEADLOCK=TRUE is overridden by --no-deadlock.");
        }
        false
    } else if let Some(value) = cfg_deadlock {
        eprintln!("Using CHECK_DEADLOCK={value} from the TLC configuration.");
        value
    } else {
        true
    };
    // ======== what this run is made of ========
    //
    // A `check` is one or more **passes** over the same configuration: the
    // invariants and the deadlock question over the ordinary unrolling, and
    // one pass per temporal property over the lasso encoding (issue #29).
    // A property is named by `--temporal=P` or by the configuration's
    // `PROPERTY`/`PROPERTIES`, which Apalache checks too. Until they were
    // read here a configuration could say `NoError` with a liveness property
    // in it unexamined – the silent-gap shape, in the direction that matters.
    // The command line wins over the file, with a warning, as `--inv` does
    // over `INVARIANT`.
    let mut properties: Vec<String> = config.properties.clone();
    if let Some(t) = &args.temporal {
        if !properties.is_empty() {
            eprintln!(
                "warning: --temporal={t} overrides PROPERTY from the config ({})",
                properties.join(",")
            );
        }
        properties = vec![t.clone()];
    }
    // Every property must resolve before anything is checked: a subset would
    // answer a narrower question than the caller asked.
    for t in &properties {
        if !names_visible_zero_arg(&spec, module, t) {
            eprintln!("error: the module has no zero-argument definition named `{t}`");
            return EXIT_EVAL;
        }
    }
    // `--no-stutter` (issue #51): said once for the run, since every
    // temporal answer it gives is about a transition relation that is not
    // TLA+'s – and the pass's own lines say so again.
    // `--prove` (issue #48) is for a temporal property: the unbounded
    // question is a liveness one. Without a property there is nothing to
    // prove, and silently running the bounded check instead would answer a
    // different question.
    if args.prove.is_some() && properties.is_empty() {
        eprintln!(
            "error: --prove is for a temporal property: name one with --temporal (or PROPERTY \
             in the --config file); the unbounded question is whether any behaviour violates it"
        );
        return EXIT_SYSTEM;
    }
    if args.prove.is_some() && args.max_errors > 1 {
        eprintln!("note: --prove reports one counterexample; --max-error > 1 is not applicable");
    }
    if args.no_stutter && !properties.is_empty() {
        println!(
            "Checking liveness without stuttering steps (--no-stutter, Apalache's semantics); \
             TLA+'s `Init /\\ [][Next]_v` behaviours may stutter"
        );
    }
    // A liveness property under a specification that states fairness: an
    // unfair lasso is not a behaviour of the specification, so the property
    // is checked with every fairness clause **assumed** (issue #47) – said
    // out loud, since it is what makes a reported lasso a counterexample.
    if !cfg_fairness.is_empty() && !properties.is_empty() {
        let clauses = fair_text(&cfg_fairness);
        println!(
            "Assuming fairness of the temporal propert{}: {clauses}",
            if properties.len() == 1 { "y" } else { "ies" }
        );
    }
    let inv: Vec<String> = match (&args.inv, cfg_invariants.is_empty()) {
        (Some(cli), false) => {
            eprintln!(
                "warning: --inv={} overrides INVARIANT from the config ({})",
                cli.join(","),
                cfg_invariants.join(",")
            );
            cli.clone()
        }
        (Some(cli), true) => cli.clone(),
        (None, false) => cfg_invariants,
        // No invariant is legal **iff** deadlock checking is on or a property
        // is to be checked: a deadlock-only check is a complete question on
        // its own, and so is a liveness property. With none of the three,
        // there is nothing to check at all.
        (None, true) if check_deadlocks || !properties.is_empty() => Vec::new(),
        (None, true) => {
            eprintln!(
                "error: nothing to check: name an invariant with `--inv` (or \
                 put INVARIANT in the --config file), a temporal property with \
                 `--temporal`, or leave deadlock checking on"
            );
            return EXIT_SYSTEM;
        }
    };
    // Invariants and deadlocks under a specification that states fairness:
    // checked on the safety fragment, which gives the same answers – a
    // fairness clause removes no state from any finite prefix (see
    // `nixie_tla_syntax::behavior`). Said out loud, as Apalache says it.
    if !cfg_fairness.is_empty() && (!inv.is_empty() || check_deadlocks) {
        let clauses = fair_text(&cfg_fairness);
        eprintln!(
            "warning: the specification states fairness ({clauses}); invariants and deadlocks \
             are checked on every state reachable under `Init /\\ [][Next]_vars`, which is also \
             where TLC and Apalache check them"
        );
    }
    // Every name in the list must resolve, or none of them is checked: a
    // subset would answer a narrower question than the caller asked, which is
    // the same silent narrowing a dropped assumption is. A name resolves
    // wherever a bare name does in this module: a unit of it, a member of an
    // **unnamed** instance (`--inv=Safety` with `INSTANCE y2k WITH …`), or a
    // definition of a module it extends – the model-file shape, where
    // `MC.tla` EXTENDS the specification and every role lives there.
    for name in &inv {
        match nixie_tla_syntax::visible_definition(&spec, module, name) {
            None => {
                eprintln!("error: the module has no zero-argument definition named `{name}`");
                return EXIT_EVAL;
            }
            // A trace invariant: one parameter, the trace so far (Apalache's
            // third kind of invariant; `Bmc::prepare` binds it).
            Some(d) if d.params.len() == 1 => {}
            Some(d) if !d.params.is_empty() => {
                eprintln!(
                    "error: expected a state/action invariant `{name}` (0 parameters) or a trace \
                     invariant (1 parameter), found {} parameters",
                    d.params.len()
                );
                return EXIT_EVAL;
            }
            Some(_) => {}
        }
    }

    let cinit: Vec<&str> = args.cinit.as_deref().into_iter().collect();
    // The invariants pass runs when there is an invariant to check or a
    // deadlock question to ask; then one pass per temporal property.
    let mut passes: Vec<Pass<'_>> = Vec::new();
    if !inv.is_empty() || check_deadlocks {
        passes.push(Pass::Invariants);
    }
    passes.extend(properties.iter().map(String::as_str).map(Pass::Property));
    let inv_names: Vec<&str> = inv.iter().map(String::as_str).collect();
    // Under `SPECIFICATION Spec` the two roles are whatever the formula
    // says, read where it says it (issue #46); everywhere else they are the
    // `INIT`/`NEXT` names, read in the root's scope as TLC reads them.
    let roles: SpecRoles<'_> = match &spec_form {
        Some(form) => SpecRoles {
            init: form.init.clone(),
            next: form.next.clone(),
            inv: &inv_names,
            constraints: &cinit,
            // The `v` of the formula's `[][Next]_v`, as an expression read
            // where the formula was written (issue #51).
            subscript: form
                .subscript
                .map(|expr| nixie_tla_syntax::RoleSource::Expr {
                    expr,
                    home: form.home(),
                    // Read through the instance the roles are, when they are.
                    through: form.through().to_vec(),
                }),
        },
        None => SpecRoles::named(
            &init,
            &next,
            module,
            Roles {
                init: &init,
                next: &next,
                inv: &inv_names,
                constraints: &cinit,
            },
        ),
    };
    if args.dump.is_some() && !args.explicit {
        eprintln!(
            "error: --dump needs --engine=explicit: a bounded unrolling has no state graph to \
             write, only the search that exhausts the states has"
        );
        return EXIT_SYSTEM;
    }
    // The memory limit and the disk are the explicit search's: a bounded
    // unrolling holds the solver's clauses, not states, and a limit on them
    // is the solver's own budget.
    if !args.explicit
        && (args.max_memory.is_some() || args.disk.is_some() || args.disk_after_states.is_some())
    {
        eprintln!(
            "error: --max-memory, --disk and --disk-after-states need --engine=explicit: a \
             bounded unrolling holds no states to limit or to move"
        );
        return EXIT_SYSTEM;
    }
    if args.disk.is_none() && args.disk_after_states.is_some() {
        eprintln!("error: --disk-after-states needs --disk=DIR: there is no disk to move to");
        return EXIT_SYSTEM;
    }
    if args.disk.is_some() && args.max_memory.is_none() && args.disk_after_states.is_none() {
        eprintln!(
            "error: --disk needs --max-memory=SIZE, to say when the memory is reached, or \
             --disk-after-states=N: otherwise no state would ever move to it"
        );
        return EXIT_SYSTEM;
    }
    if args.coverage && !args.explicit {
        eprintln!(
            "error: --coverage needs --engine=explicit: the actions are counted by the search \
             that exhausts the states"
        );
        return EXIT_SYSTEM;
    }
    if args.explicit {
        return run_explicit(
            args,
            &spec,
            module,
            &roles,
            &inv,
            &properties,
            &cfg_fairness,
            &config,
            check_deadlocks,
        );
    }
    let ctx = PassCtx {
        args,
        spec: &spec,
        module,
        config: &config,
        roles,
        fairness: &cfg_fairness,
        check_deadlocks,
        multi: passes.len() > 1,
        stuttering: if args.no_stutter {
            nixie_tla_check::temporal::Stuttering::Excluded
        } else {
            nixie_tla_check::temporal::Stuttering::Allowed
        },
    };

    let mut tm = TermManager::new();
    if args.simulate {
        // Sampling walks behaviours; it does not search for a lasso, and a
        // property in the configuration is neither checked nor silently
        // dropped: said out loud, and the run is about the sampled runs.
        if !properties.is_empty() {
            eprintln!(
                "note: simulate does not check temporal properties; {} not checked",
                properties
                    .iter()
                    .map(|p| format!("`{p}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
        }
        let mut bmc = match prepare(&ctx, Pass::Invariants, &mut tm) {
            Ok(b) => b,
            Err(code) => return code,
        };
        return run_simulate(args, &mut bmc, &mut tm);
    }

    let mut found = 0usize;
    let mut undecided: Vec<String> = Vec::new();
    let mut deadlock: Option<(u32, bool)> = None;
    // The property passes proved for every behaviour (issue #48), with the
    // states each exhausted: the run's outcome line says so.
    let mut proved: Vec<(String, Proof)> = Vec::new();
    // A pass in which every behaviour stopped short of the bound (issue
    // #183). The run's last outcome line must not then say `NoError`: with
    // `Init` unsatisfiable under `--no-deadlock` there are no behaviours at
    // all, a property pass over them finds no lasso, and a caller reading
    // the final line would take a vacuous run for a clean one.
    let mut too_short = false;
    for (i, pass) in passes.iter().enumerate() {
        if ctx.multi {
            println!("checking {}", pass.what(ctx.roles.inv));
        }
        match run_pass(&ctx, *pass, &mut tm, &mut found) {
            Ok(PassEnd::Deadlock(step, empty_init)) => {
                deadlock = Some((step, empty_init));
                break;
            }
            Ok(PassEnd::Unknown(why)) => undecided.push(why),
            Ok(PassEnd::Proved { prop, proof }) => proved.push((prop, proof)),
            Ok(PassEnd::TooShort) => too_short = true,
            Ok(PassEnd::Found | PassEnd::Clean) => {}
            Err(code) => return code,
        }
        // `--max-error` counts counterexamples across the whole run, as
        // Apalache's does; what is left is not looked for, and said so.
        if ctx.multi && i + 1 < passes.len() && found >= args.max_errors {
            eprintln!(
                "note: --max-error={} reached; the remaining passes are not run",
                args.max_errors
            );
            break;
        }
    }

    if let Some((step, empty_init)) = deadlock {
        if ctx.multi {
            println!("The outcome is: Deadlock");
        }
        if empty_init {
            println!(
                "No initial state is enabled: `Init` is unsatisfiable. Apalache reports a \
                 deadlock at state {step} for this as well; the exit code is its 12."
            );
        }
        println!("EXITCODE: ERROR ({EXIT_COUNTEREXAMPLE})");
        return EXIT_COUNTEREXAMPLE;
    }
    if found == 0 {
        if !undecided.is_empty() {
            for why in &undecided {
                eprintln!("undecided: {why}");
            }
            println!("The outcome is: Unknown");
            println!("EXITCODE: ERROR (255)");
            return EXIT_SYSTEM;
        }
        if ctx.args.prove.is_some() && proved.len() == properties.len() && !proved.is_empty() {
            // A proof (issues #48, #29): an unbounded result, in its own words.
            let names = proved
                .iter()
                .map(|(p, _)| format!("`{p}`"))
                .collect::<Vec<_>>()
                .join(", ");
            let how: Vec<String> = proved
                .iter()
                .map(|(_, proof)| match proof {
                    Proof::States(n) => {
                        format!("{n} reachable state(s) exhausted, no fair lasso violates it")
                    }
                    Proof::Ranking { function, fairness } => format!(
                        "by the ranking function `{function}` under {fairness}, each \
                         condition of the progress rule proved by nixie-spacer"
                    ),
                })
                .collect();
            println!(
                "The outcome is: NoError (PROVED: {names} holds of every behaviour of the \
                 specification; {})",
                how.join("; ")
            );
        } else if too_short {
            // Apalache's `ExecutionsTooShort`, exit 0 as its is. A single
            // pass has said so already; a run of several says it once more
            // as the run's own outcome, which is the line a caller reads.
            if ctx.multi {
                println!("The outcome is: ExecutionsTooShort");
            }
        } else if matches!(passes[..], [Pass::Property(_)]) {
            // Apalache's exit code for a passing temporal check is OK too;
            // the outcome line says what was actually established – and,
            // under fairness, what was assumed to establish it.
            if ctx.args.no_stutter {
                println!(
                    "The outcome is: NoError (no violating lasso within the bound, stuttering \
                     steps not modelled: --no-stutter)"
                );
            } else if ctx.fairness.is_empty() {
                println!("The outcome is: NoError (no violating lasso within the bound)");
            } else {
                println!(
                    "The outcome is: NoError (no violating lasso within the bound satisfies \
                     the specification's fairness assumptions)"
                );
            }
        } else {
            println!("The outcome is: NoError");
        }
        println!("EXITCODE: OK");
    } else {
        for why in &undecided {
            eprintln!("note: the search stopped early: {why}");
        }
        if found < args.max_errors {
            eprintln!(
                "note: {found} counterexample(s) found; --max-error/--max-run={} asked for more",
                args.max_errors
            );
        }
        println!("The outcome is: Error");
        println!("EXITCODE: ERROR ({EXIT_COUNTEREXAMPLE})");
        return EXIT_COUNTEREXAMPLE;
    }
    EXIT_OK
}

/// One query a `check` run is made of.
#[derive(Debug, Clone, Copy)]
enum Pass<'a> {
    /// The invariants and the deadlock question, over the ordinary unrolling.
    Invariants,
    /// One temporal property, over the lasso encoding (issue #29).
    Property(&'a str),
}

impl Pass<'_> {
    /// What the pass checks, for its heading in a multi-pass run.
    fn what<'a>(&'a self, inv: &'a [&'a str]) -> std::borrow::Cow<'a, str> {
        match self {
            Self::Invariants if inv.is_empty() => "deadlocks".into(),
            Self::Invariants => std::borrow::Cow::Owned(format!("invariant(s) {}", inv.join(", "))),
            Self::Property(t) => std::borrow::Cow::Owned(format!("temporal property `{t}`")),
        }
    }
}

/// How one pass ended, when it did not end the run.
#[derive(Debug)]
enum PassEnd {
    /// A counterexample was reported (into the run's running count).
    Found,
    /// Nothing within the bound.
    Clean,
    /// Every behaviour stopped short of the bound.
    TooShort,
    /// A reachable state has no successor: the run stops there, as it
    /// always did. The flag: no initial state was enabled at all.
    Deadlock(u32, bool),
    /// The search could not decide.
    Unknown(String),
    /// The property was proved for every behaviour (issues #48, #29): the
    /// reachable states exhausted, no fair lasso violating it; or a ranking
    /// function found, each condition of the progress rule proved.
    Proved {
        /// The property, by name.
        prop: String,
        /// How.
        proof: Proof,
    },
}

/// How a property was proved for every behaviour.
#[derive(Debug, Clone)]
enum Proof {
    /// The reachable states exhausted (issue #48).
    States(usize),
    /// A ranking function under a fairness assumption (issue #29, step 6).
    Ranking { function: String, fairness: String },
}

/// Everything a pass needs that is the same for every pass.
struct PassCtx<'a> {
    args: &'a Args,
    spec: &'a nixie_tla_syntax::LoadedSpec,
    module: &'a nixie_tla_syntax::Module,
    config: &'a nixie_tla_syntax::TlcConfig,
    /// The roles of the invariants pass: the two the configuration names,
    /// the invariants and the constraints.
    roles: SpecRoles<'a>,
    /// The fairness the `SPECIFICATION` states, for a temporal property's
    /// pass to assume (issue #47); empty for an `INIT`/`NEXT` configuration.
    fairness: &'a [nixie_tla_syntax::FairnessClause<'a>],
    /// Whether the run looks for deadlocks (before the temporal exception).
    check_deadlocks: bool,
    /// Whether the run has more than one pass: per-pass lines are then
    /// indented under the pass's heading, and the outcome is printed once.
    multi: bool,
    /// Whether a temporal property's lasso may stutter (issue #51): TLA+'s
    /// `Next \/ UNCHANGED v` by default, `Next` alone under `--no-stutter`.
    stuttering: nixie_tla_check::temporal::Stuttering,
}

/// Run one pass, adding its counterexamples to `found`.
///
/// Prints every counterexample as it is confirmed; the run's single outcome
/// line is the caller's. A deadlock ends the run (it is the outcome, as it
/// always was), and so do the setup and the assumption failures, which
/// return their exit code.
///
/// # Errors
///
/// The exit code to end the run with, for a failure that is the run's own
/// outcome (a set-up error, contradictory assumptions).
#[allow(clippy::too_many_lines)]
fn run_pass(
    ctx: &PassCtx<'_>,
    pass: Pass<'_>,
    tm: &mut TermManager,
    found: &mut usize,
) -> Result<PassEnd, u8> {
    let before = *found;
    let temporal = match pass {
        Pass::Property(t) => Some(t),
        Pass::Invariants => None,
    };
    let indent = if ctx.multi { "  " } else { "" };
    let mut bmc = prepare(ctx, pass, tm)?;

    // Up to `--max-error` counterexamples. A bounded query has one *shortest*
    // counterexample, so asking again without ruling that one out returns it
    // forever; each trace found is blocked before the next query. Blocking
    // only narrows the search, so a later trace is still a real model of the
    // encoded formula – and is still replayed before it is written.
    let mut undecided: Option<String> = None;
    // `--prove` (issue #48): the unbounded question, asked once. A fair
    // violating lasso is reported like a bounded counterexample (and
    // replayed like one); a proof has its own line; anything less is
    // `Unknown`.
    let proving = ctx.args.prove.is_some() && temporal.is_some();
    let mut proved_here: Option<(String, Proof)> = None;
    if proving && ctx.args.length != 10 {
        eprintln!(
            "note: --length={} is not used by --prove: the proof exhausts the state space",
            ctx.args.length
        );
    }
    // The slice (issue #157): said once, on stderr – the verdict lines are
    // what a harness reads.
    if let Some(s) = bmc.slice() {
        let in_cone = s
            .kept
            .iter()
            .filter(|n| !nixie_tla::lower::is_skolem_witness(n))
            .count();
        eprintln!(
            "note: the invariant sweep searches the cone of the invariant(s): {in_cone} state \
             variable(s) in it, {} left out (they cannot change the verdict; a counterexample \
             candidate is confirmed against the specification before it is reported)",
            s.dropped.len()
        );
    }
    while *found < ctx.args.max_errors {
        let outcome = match if proving {
            match ctx.args.prove {
                Some(Prove::Ranking) => bmc.prove_progress(tm),
                _ => bmc.prove(ctx.args.max_states.unwrap_or(PROOF_STATES), tm),
            }
        } else {
            bmc.check(ctx.args.length, tm)
        } {
            Ok(o) => o,
            Err(e) => {
                eprintln!("{e}");
                return Err(exit_for(&e));
            }
        };
        match outcome {
            Outcome::Proved { states } => {
                let t = temporal.unwrap_or("the property");
                println!(
                    "{indent}proved: `{t}` holds of every behaviour of the specification; all \
                     {states} reachable state(s) enumerated, and no fair lasso among them \
                     violates it (an unbounded result, resting on a finite state space)"
                );
                proved_here = Some((t.to_string(), Proof::States(states)));
                break;
            }
            Outcome::ProvedByRanking { function, fairness } => {
                let t = temporal.unwrap_or("the property");
                println!(
                    "{indent}proved: `{t}` holds of every behaviour of the specification under \
                     {fairness}: the ranking function `{function}` descends on every step of \
                     the fairness action and never rises, and the action is enabled wherever \
                     the property is pending (an unbounded result; each condition of the \
                     progress rule was proved by nixie-spacer, and no counterexample was \
                     searched for)"
                );
                proved_here = Some((t.to_string(), Proof::Ranking { function, fairness }));
                break;
            }
            Outcome::NoViolationWithin(k) => {
                if *found == before {
                    match temporal {
                        // A lasso search's bound: no lasso of k steps or
                        // fewer violates the property. Not a proof – a
                        // longer lasso may.
                        Some(t) => {
                            if ctx.stuttering == nixie_tla_check::temporal::Stuttering::Excluded {
                                // Said out loud: TLA+'s behaviours may
                                // stutter, and a loop that does is one this
                                // search did not look for (issue #51).
                                println!(
                                    "{indent}no lasso of {k} step(s) or fewer without stuttering \
                                     violates `{t}` (--no-stutter: Apalache's semantics; TLA+'s \
                                     behaviours may stutter); this is a bound, not a proof that \
                                     the property holds"
                                );
                            } else {
                                println!(
                                    "{indent}no lasso of {k} step(s) or fewer violates `{t}`; this is a \
                                     bound, not a proof that the property holds"
                                );
                            }
                        }
                        None => match bmc.induction_proof() {
                            // The invariant is inductive (issue #156): the
                            // bound was not what established it.
                            Some(i) => println!(
                                "{indent}no counterexample of {k} step(s) or fewer; and the \
                                 invariant is inductive at k = {i}, so it holds of every \
                                 reachable state: no counterexample of {i} step(s) or fewer \
                                 (the base case), and {i} step(s) out of any state that \
                                 satisfies it end in one that does (the inductive step, over \
                                 pairwise distinct states) – an unbounded result"
                            ),
                            None => println!("{indent}no counterexample of {k} step(s) or fewer"),
                        },
                    }
                }
                break;
            }
            // A reachable state with no successor. The same exit code as a
            // counterexample – Apalache's – with the distinction in the
            // message: "Deadlock", not "Error".
            Outcome::Deadlock { step } => {
                if !ctx.multi {
                    println!("The outcome is: Deadlock");
                }
                let empty_init = step == 0 && bmc.init_is_empty();
                if empty_init {
                    println!(
                        "{indent}no initial state is enabled: `Init` is unsatisfiable (Apalache \
                         reports this as a deadlock too)"
                    );
                } else {
                    println!(
                        "{indent}a reachable state after {step} step(s) has no successor; the \
                         no-successor claim is a proved `Unsat`, not a sample"
                    );
                }
                return Ok(PassEnd::Deadlock(step, empty_init));
            }
            // Every behaviour stopped short of the bound. Exit 0 – Apalache's
            // code – with the outcome line saying what actually happened,
            // because "no error" and "nothing ran that far" are different
            // facts a caller may treat differently.
            Outcome::ExecutionsTooShort => {
                if *found == before {
                    println!("{indent}The outcome is: ExecutionsTooShort");
                    println!(
                        "{indent}no behaviour of the full length exists; with deadlock checking \
                         off this is not a statement about errors"
                    );
                }
                return Ok(PassEnd::TooShort);
            }
            // The specification has no behaviours. Not "no error": an
            // invariant vacuously holds over an empty behaviour set, and a
            // caller that greps for the zero exit would congratulate itself
            // on a specification whose assumptions cannot all be true.
            Outcome::AssumptionsUnsatisfiable => {
                eprintln!(
                    "error: the assumptions are contradictory; the specification has no behaviours"
                );
                return Err(EXIT_SYSTEM);
            }
            Outcome::Unknown(why) => {
                undecided = Some(why);
                break;
            }
            Outcome::Violation { step } => {
                *found += 1;
                let broken = bmc.violated_invariants();
                let which = if broken.len() == 1 {
                    broken[0].clone()
                } else {
                    format!("[{}]", broken.join(", "))
                };
                match bmc.loop_start() {
                    Some(l) => {
                        print!(
                            "{indent}counterexample {found}: a lasso of {step} step(s) whose last \
                             state returns to state {l}, violating `{which}`"
                        );
                        // A loop that stutters (issue #51): the behaviour
                        // stays in one state forever, which `Init /\
                        // [][Next]_v` permits and TLC reports the same way.
                        // Said on the line, since it is the usual reason a
                        // liveness property fails without fairness – and
                        // what a fairness assumption rules out.
                        if bmc.loop_stutters().is_some_and(|n| n > 0) {
                            println!("; the loop stutters");
                        } else {
                            println!();
                        }
                    }
                    None => println!(
                        "{indent}counterexample {found}: {step} step(s), invariant {which}"
                    ),
                }
                if let Some(v) = bmc.verification() {
                    println!("{indent}  independently replayed: {}", describe(v));
                }
                let out_dir = ctx.args.out_dir.as_ref().or(ctx.args.run_dir.as_ref());
                if let Some(dir) = out_dir {
                    let name = ctx
                        .args
                        .spec
                        .file_name()
                        .and_then(|n| n.to_str())
                        .unwrap_or("spec");
                    let path = write_itf_as("violation", &bmc, dir, name, *found)?;
                    println!("{indent}  wrote {path}");
                }
                if *found >= ctx.args.max_errors {
                    break;
                }
                // Nothing to say "not that one" with means asking again would
                // hand back the same states. Stop, and say why.
                if !bmc.block_counterexample(tm) {
                    eprintln!(
                        "note: that counterexample could not be ruled out, so no further \
                         traces were searched for"
                    );
                    break;
                }
            }
        }
    }

    if let Some(why) = undecided {
        return Ok(PassEnd::Unknown(why));
    }
    if let Some((prop, proof)) = proved_here {
        return Ok(PassEnd::Proved { prop, proof });
    }
    Ok(if *found > before {
        PassEnd::Found
    } else {
        PassEnd::Clean
    })
}

/// Prepare the checker for one pass: the formulas, the flags and the view.
///
/// # Errors
///
/// The exit code to end the run with, when the pass cannot be prepared or
/// the view cannot be used.
fn prepare(ctx: &PassCtx<'_>, pass: Pass<'_>, tm: &mut TermManager) -> Result<Bmc, u8> {
    let prepared = match pass {
        Pass::Property(t) => {
            let invs = [t];
            let roles: SpecRoles<'_> = SpecRoles {
                init: ctx.roles.init.clone(),
                next: ctx.roles.next.clone(),
                inv: &invs,
                constraints: &[],
                subscript: ctx.roles.subscript.clone(),
            };
            Bmc::prepare_temporal_spec(
                ctx.spec,
                ctx.module,
                roles,
                t,
                ctx.fairness,
                ctx.config,
                ctx.stuttering,
                tm,
            )
        }
        Pass::Invariants => {
            Bmc::prepare_spec(ctx.spec, ctx.module, ctx.roles.clone(), ctx.config, tm)
        }
    };
    let mut bmc = match prepared {
        Ok(b) => b,
        Err(e) => {
            eprintln!("{e}");
            return Err(exit_for(&e));
        }
    };
    // A temporal pass does not look for deadlocks unless asked (issue
    // #29/#44): the lasso encoding's "state with no successor" is a
    // question about the **encoding's** variables – a loop state has a
    // successor by construction, and the prefix's is the ordinary
    // checker's question – while the search for one is, on a lasso spec
    // with a ranged variable, the hardest query of the whole run (the
    // `Range == {v \in Int : 0 <= v <= 50}` liveness cells spent 0.5 s,
    // 8 s, 11 s per depth on it, against < 1 ms on the property itself).
    let check_deadlocks =
        ctx.check_deadlocks && (matches!(pass, Pass::Invariants) || ctx.args.deadlock);
    bmc.set_check_deadlocks(check_deadlocks);
    bmc.set_paranoid(ctx.args.paranoid);
    // The deadlock pass's walk draws its disjunct order from the same seed
    // as `simulate` (issue #157).
    bmc.set_seed(ctx.args.seed);
    if let Some(n) = ctx.args.max_conflicts {
        bmc.set_conflict_limit(n);
    }
    bmc.set_sat_relevancy(ctx.args.sat_relevancy);

    // The view: a state-level definition whose value at a step is what the
    // author considers "the same" counterexample. Anything above state
    // level (an action or temporal view) cannot be evaluated per step and
    // is refused by name.
    if let Some(v) = &ctx.args.view {
        let levels = root_levels(ctx.spec);
        match levels.trusted_level_of(v) {
            Some(lev) if lev <= nixie_tla_syntax::Level::State => {}
            Some(_) => {
                eprintln!("error: --view={v} is above state level; a view is evaluated per state");
                return Err(EXIT_SYSTEM);
            }
            None => {
                eprintln!("error: --view={v} could not be level-checked; refusing it");
                return Err(EXIT_SYSTEM);
            }
        }
        let mut low = nixie_tla::Lowerer::new();
        low.add_spec(ctx.spec);
        match low.lower_named(ctx.module, v) {
            Ok(body) => bmc.set_view(body),
            Err(e) => {
                eprintln!("error: --view={v} could not be lowered: {e}");
                return Err(EXIT_SYSTEM);
            }
        }
    }
    Ok(bmc)
}
/// The roles of a `SPECIFICATION`'s initial predicate, as Apalache's line
/// names them: `Init`, or the formula when it is written inline.
fn describe_roles(roles: &[nixie_tla_syntax::RoleSource<'_>]) -> String {
    roles
        .iter()
        .map(nixie_tla_syntax::RoleSource::describe)
        .collect::<Vec<_>>()
        .join(" /\\ ")
}

/// The fairness clauses of a `SPECIFICATION`, as one list for a diagnostic.
fn fair_text(clauses: &[nixie_tla_syntax::FairnessClause<'_>]) -> String {
    clauses
        .iter()
        .map(|c| format!("`{}`", c.rendered))
        .collect::<Vec<_>>()
        .join(", ")
}

/// The root module's level report, with everything it `EXTENDS` resolved –
/// the report a role's level is read from, wherever the role is defined.
fn root_levels(spec: &nixie_tla_syntax::LoadedSpec) -> nixie_tla_syntax::LevelReport {
    nixie_tla_syntax::check_spec(spec)
        .into_iter()
        .find(|(n, _)| n == &spec.root)
        .map(|(_, r)| r)
        .unwrap_or_default()
}

/// Why `spec`, whose root parses, is no specification: a module an `EXTENDS`
/// or `INSTANCE` names that does not parse, or that no text was found for –
/// the specification's own directory, `NIXIE_TLA_LIB`, and the carried
/// library were all searched – or a name used outside the binder that binds
/// it. Each is an error, as SANY's: the alternative – a missing module's
/// operators as opaque names – declined or mis-answered downstream with a
/// message about the symptom (`OptionTests.tla`'s `OptionMap` was "no encoding
/// yet", its `LAMBDA` "a bare `LAMBDA`").
fn unsound_modules(spec: &nixie_tla_syntax::LoadedSpec, path: &Path) -> Option<String> {
    let dirs = std::env::var("NIXIE_TLA_LIB").unwrap_or_default();
    let dirs = if dirs.is_empty() {
        String::new()
    } else {
        format!(" (`{dirs}`)")
    };
    let beside = match path.parent() {
        Some(p) if !p.as_os_str().is_empty() => p,
        _ => Path::new("."),
    };
    spec.why_missing(&format!(
        " (searched `{}`, the directories of `NIXIE_TLA_LIB`{dirs} and the carried library)",
        beside.display(),
    ))
    .or_else(|| nixie_tla_syntax::unbound_in_domain(spec))
}

/// `--engine=explicit`: the whole check by explicit-state search.
#[allow(clippy::too_many_arguments)]
fn run_explicit(
    args: &Args,
    spec: &nixie_tla_syntax::LoadedSpec,
    module: &nixie_tla_syntax::Module,
    roles: &SpecRoles<'_>,
    inv: &[String],
    properties: &[String],
    fairness: &[nixie_tla_syntax::FairnessClause<'_>],
    config: &nixie_tla_syntax::TlcConfig,
    check_deadlocks: bool,
) -> u8 {
    use nixie_tla_check::explicit::{self, Verdict};
    if args.length != 10 {
        eprintln!(
            "note: --length={} is not used by --engine=explicit: the search exhausts the \
             reachable states",
            args.length
        );
    }
    // A function, not a closure: what it returns borrows its arguments (a
    // `Spec` keeps what it was lowered from, for the threads to lower
    // again), and a closure cannot say so.
    fn lower<'a>(
        limit: Option<u64>,
        spec: &'a nixie_tla_syntax::LoadedSpec,
        module: &'a nixie_tla_syntax::Module,
        roles: &'a SpecRoles<'a>,
        properties: &'a [String],
        fairness: &'a [nixie_tla_syntax::FairnessClause<'a>],
        config: &'a nixie_tla_syntax::TlcConfig,
        inv: &'a [String],
    ) -> Result<explicit::Spec, u8> {
        match explicit::Spec::prepare_limited(
            limit, spec, module, roles, inv, properties, fairness, config,
        ) {
            Ok(p) => Ok(p),
            Err(e @ nixie_tla_check::bmc::SetupError::Memory { .. }) => {
                // A limit this side of the specification is `Unknown`: no
                // state was searched, and the reason is said.
                eprintln!("undecided: {e}");
                println!("The outcome is: Unknown");
                println!("EXITCODE: ERROR ({EXIT_SYSTEM})");
                Err(EXIT_SYSTEM)
            }
            Err(e) => {
                eprintln!("{e}");
                println!("EXITCODE: ERROR ({})", exit_for(&e));
                Err(exit_for(&e))
            }
        }
    }
    let mut whole = match lower(
        args.max_memory,
        spec,
        module,
        roles,
        properties,
        fairness,
        config,
        inv,
    ) {
        Ok(p) => p,
        Err(code) => return code,
    };
    for n in &whole.notes {
        eprintln!("note: {n}");
    }
    // ======== the invariants the variables' values prove ========
    let mut by_values: Vec<String> = Vec::new();
    if args.values {
        by_values = explicit::proved_by_values(&whole);
        whole.without(&by_values);
        for name in &by_values {
            println!(
                "  the variables' values: `{name}` holds of every reachable state – it leaves \
                 the search"
            );
        }
        if !by_values.is_empty()
            && whole.checks_nothing()
            && !check_deadlocks
            && args.dump.is_none()
            && !args.coverage
        {
            println!(
                "The outcome is: NoError (no state searched: nothing is left to check; \
                 PROVED: {})",
                by_values
                    .iter()
                    .map(|n| format!("`{n}`"))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            println!("EXITCODE: OK");
            return EXIT_OK;
        }
    }
    let reduce = args.reduce != Reduce::None;
    if args.coverage && reduce {
        eprintln!(
            "error: --coverage and --reduce cannot go together: a reduced search leaves \
             steps out, and an action it took none of may have some"
        );
        return EXIT_SYSTEM;
    }
    if args.dump.is_some() {
        // The graph is what TLC dumps: every state and every step of the
        // whole search. A reduced search leaves steps out, and one that
        // asks the solver replays from the first state, writing the first
        // pass's graph over again.
        if reduce {
            eprintln!(
                "error: --dump and --reduce cannot go together: the graph written is the \
                 whole one, and a reduced search leaves steps out of it"
            );
            return EXIT_SYSTEM;
        }
        if args.induct {
            eprintln!(
                "error: --dump and --induct cannot go together: a search that asks the \
                 solver replays from the first state, and would write the graph twice"
            );
            return EXIT_SYSTEM;
        }
    }
    if let Some(dir) = &args.disk {
        // The disk is for the search that finds the states whole: the
        // reduction replays it, the dump writes every state of one
        // thread's walk, and a property decided on the graph needs every
        // state at random.
        let why = if reduce {
            Some("--reduce replays the search from its first state")
        } else if args.dump.is_some() {
            Some("--dump writes every state of the one thread's walk")
        } else if whole.wants_graph() {
            Some(
                "a temporal property is decided on the full state graph, which needs every \
                 state at random",
            )
        } else {
            None
        };
        if let Some(why) = why {
            eprintln!(
                "error: --disk={} cannot go with this run: {why}",
                dir.display()
            );
            return EXIT_SYSTEM;
        }
    }
    let opts = explicit::Options {
        check_deadlock: check_deadlocks,
        max_states: args
            .max_states
            .unwrap_or(explicit::Options::default().max_states),
        workers: args.workers,
        small_layer: explicit::Options::default().small_layer,
        reduce,
        audit: args.reduce == Reduce::Audit,
        dump: args.dump.clone(),
        max_memory: args.max_memory,
        disk: args.disk.clone(),
        disk_after_states: args.disk_after_states,
        coverage: args.coverage,
        shape: false,
        progress: (args.progress > 0).then(|| {
            (
                std::time::Duration::from_secs(args.progress),
                say_progress as _,
            )
        }),
    };
    println!(
        "checking by explicit-state search: {}{}{}",
        if inv.is_empty() {
            "no invariant".to_string()
        } else {
            format!("invariant(s) {}", inv.join(", "))
        },
        if check_deadlocks { ", deadlocks" } else { "" },
        if properties.is_empty() {
            String::new()
        } else {
            format!(", temporal propert(y/ies) {}", properties.join(", "))
        }
    );
    // ======== the solver's 1-induction, once the search shows itself long ========
    // `--induct` asks it: a type invariant reads what every action writes,
    // and until the solver proves it there is nothing for a reduction to
    // take. The gate is the search itself – one that ends before it pays
    // nothing – and the question is bounded. An invariant the solver proves
    // holds of every reachable state; the search stops checking it from
    // there, and what it read stops keeping an action visible to the
    // reduction. Not asked by `--reduce` alone: after the fast branch the
    // evaluations it saves cost less than the proof.
    let asks = args.induct;
    let mut proved_named: Vec<explicit::Proved> = Vec::new();
    let started = nixie_time::Instant::now();
    let mut stats = explicit::Stats::default();
    let verdict = if asks {
        let mut ask = |prepared: &explicit::Spec| -> Vec<explicit::Proved> {
            println!("  the search goes on: asking the solver's 1-induction");
            let then = nixie_time::Instant::now();
            let answer = nixie_tla_check::inductive(prepared, spec, module, roles, config);
            let seconds = then.elapsed().as_secs_f64();
            for n in &answer.notes {
                eprintln!("note: {n}");
            }
            for p in &answer.proved {
                let with = if p.with.is_empty() {
                    String::new()
                } else {
                    format!(
                        ", under {}",
                        p.with
                            .iter()
                            .map(|w| format!("`{w}`"))
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                };
                println!(
                    "  the solver's 1-induction: `{}` holds of every reachable state{}: every \
                     step out of a state that satisfies it preserves it – it leaves the search",
                    p.name, with
                );
            }
            println!(
                "  the solver's 1-induction: {} of {} invariant(s) proved in {seconds:.2} s, {} \
                 left to the search",
                answer.proved.len(),
                answer.proved.len() + answer.remaining.len(),
                answer.remaining.len()
            );
            proved_named.extend(answer.proved.iter().cloned());
            answer.proved
        };
        explicit::check_inductively(&whole, &opts, &mut stats, &mut ask)
    } else {
        explicit::check(&whole, &opts, &mut stats)
    };
    println!(
        "  {} distinct state(s) found, {} generated, depth {}, in {:.2} s",
        stats.states,
        stats.generated,
        stats.depth,
        started.elapsed().as_secs_f64()
    );
    if let Some((states, steps)) = stats.dumped {
        println!(
            "  the state graph is in {}: {} state(s), {} step(s), in TLC's dot format",
            args.dump
                .as_ref()
                .map_or_else(|| "-".to_string(), |p| p.display().to_string()),
            states,
            steps
        );
    }
    if !stats.coverage.is_empty() {
        println!("  the actions of `Next`, states first reached : steps generated");
        // Only a search that saw every state knows of an action that it is
        // never taken: one that stopped may have stopped at that action.
        let untaken = if matches!(verdict, Verdict::NoError { .. }) {
            " – never taken"
        } else {
            " – not taken before the search ended"
        };
        for c in &stats.coverage {
            let at = c.at.as_ref().map_or_else(String::new, |at| {
                format!(
                    " line {}, col {} of module {}",
                    at.line, at.column, at.module
                )
            });
            println!(
                "    <{}{at}>: {}:{}{}",
                c.name,
                c.distinct,
                c.generated,
                if c.generated == 0 { untaken } else { "" }
            );
        }
    }
    if args.workers > 1 {
        println!(
            "  on {} thread(s): {} layer(s) of {} shared, the rest the calling thread's own",
            args.workers, stats.shared_layers, stats.depth
        );
    }
    if stats.spilled > 0 {
        println!(
            "  {} state(s) moved to {} as the search went, {} at the most; removed at exit",
            stats.spilled,
            args.disk
                .as_ref()
                .map_or_else(|| "-".to_string(), |p| p.display().to_string()),
            explicit::describe_bytes(stats.disk_bytes)
        );
    }
    if let (Some(limit), Some(peak)) = (args.max_memory, stats.peak_bytes) {
        println!(
            "  memory: {} at the most, of {} allowed",
            explicit::describe_bytes(peak),
            explicit::describe_bytes(limit)
        );
    }
    if stats.invariant_memo_hits > 0 {
        println!(
            "  the state invariants: {} check(s) on fresh states, {} kept from an \
             earlier state with the same values of what an invariant reads",
            stats.invariant_evaluations, stats.invariant_memo_hits
        );
    }
    if let Some(at) = stats.induction_at {
        println!(
            "  the solver's 1-induction was asked once the search had {at} state(s); {} \
             invariant(s) were proved and left the search, and the search goes on with the \
             rest",
            proved_named.len()
        );
    }
    if reduce {
        if let Some(why) = &stats.not_reduced {
            eprintln!("note: --reduce does not apply: {why}");
            if why.contains("invisible") && !args.induct {
                eprintln!(
                    "note: --induct asks the solver to prove that invariant; proved, it \
                     leaves the search, and so does what it reads"
                );
            }
        } else {
            println!(
                "  ample-set reduction: {} state(s) expanded through an ample set, {} \
                 enabled action(s) left to another state, in {} pass(es) ({} actions \
                 from {} leaves)",
                stats.reduced, stats.postponed, stats.replays, stats.actions, stats.leaves
            );
        }
    }
    let vars: Vec<String> = whole.variables().iter().map(ToString::to_string).collect();
    let source = args.spec.display().to_string();
    let write = |trace: &nixie_tla_check::trace::Trace, violated: Vec<String>, loop_start| {
        let Some(dir) = args.out_dir.as_ref().or(args.run_dir.as_ref()) else {
            return;
        };
        let doc = nixie_tla_check::itf::to_itf(
            trace,
            &vars,
            &[],
            &nixie_tla_check::itf::Meta {
                description: "Created by nixie-tla (explicit-state search)".into(),
                source: source.clone(),
                violated,
                loop_start,
            },
        );
        let path = dir.join("violation1.itf.json");
        match serde_json::to_string_pretty(&doc)
            .map_err(|e| e.to_string())
            .and_then(|t| {
                std::fs::create_dir_all(dir).map_err(|e| e.to_string())?;
                std::fs::write(&path, t).map_err(|e| e.to_string())
            }) {
            Ok(()) => println!("  the counterexample is in {}", path.display()),
            Err(e) => eprintln!("could not write {}: {e}", path.display()),
        }
    };
    match verdict {
        Verdict::NoError {
            proved: property_proved,
        } => {
            let mut proved: Vec<String> = property_proved;
            proved.extend(proved_named.iter().map(|p| p.name.clone()));
            proved.extend(by_values);
            if proved.is_empty() {
                if reduce && stats.not_reduced.is_none() {
                    println!(
                        "The outcome is: NoError ({} state(s) explored under ample-set \
                         reduction)",
                        stats.states
                    );
                } else {
                    println!(
                        "The outcome is: NoError (all {} reachable state(s) explored)",
                        stats.states
                    );
                }
            } else {
                println!(
                    "The outcome is: NoError (all {} reachable state(s) explored; PROVED: {})",
                    stats.states,
                    proved
                        .iter()
                        .map(|p| format!("`{p}`"))
                        .collect::<Vec<_>>()
                        .join(", ")
                );
            }
            println!("EXITCODE: OK");
            EXIT_OK
        }
        Verdict::Invariant { name, trace } | Verdict::ActionInvariant { name, trace } => {
            println!("  `{name}` is violated:");
            print!("{trace}");
            write(&trace, vec![name], None);
            println!("The outcome is: Error");
            println!("EXITCODE: ERROR ({EXIT_COUNTEREXAMPLE})");
            EXIT_COUNTEREXAMPLE
        }
        Verdict::Deadlock { trace } => {
            println!("  a reachable state has no successor:");
            print!("{trace}");
            write(&trace, Vec::new(), None);
            println!("The outcome is: Deadlock");
            println!("EXITCODE: ERROR ({EXIT_COUNTEREXAMPLE})");
            EXIT_COUNTEREXAMPLE
        }
        Verdict::Safety { name, trace, step } => {
            if step {
                println!(
                    "  `{name}` is violated on a step: the last step of the trace fails a \
                     `[][A]_v` conjunct of the property, an implied action, which TLC checks \
                     on every step whatever fairness the specification states:"
                );
            } else {
                println!(
                    "  `{name}` is violated in a state: the last state of the trace fails a \
                     `[]P` conjunct of the property, an implied invariant, which TLC checks \
                     in every state whatever fairness the specification states:"
                );
            }
            print!("{trace}");
            write(&trace, vec![name], None);
            println!("The outcome is: Error");
            println!("EXITCODE: ERROR ({EXIT_COUNTEREXAMPLE})");
            EXIT_COUNTEREXAMPLE
        }
        Verdict::Property {
            name,
            trace,
            cycle_at,
        } => {
            println!(
                "  `{name}` is violated by a fair lasso (the loop starts at state {cycle_at}):"
            );
            print!("{trace}");
            write(&trace, vec![name], Some(cycle_at));
            println!("The outcome is: Error");
            println!("EXITCODE: ERROR ({EXIT_COUNTEREXAMPLE})");
            EXIT_COUNTEREXAMPLE
        }
        Verdict::Unknown(why) => {
            eprintln!("undecided: {why}");
            println!("The outcome is: Unknown");
            println!("EXITCODE: ERROR ({EXIT_SYSTEM})");
            EXIT_SYSTEM
        }
    }
}

/// `check --compat=tlc`: the whole run, read and reported as TLC's.
fn run_as_tlc(args: &Args) -> u8 {
    if args.simulate || !args.not_tlc.is_empty() {
        let what = if args.simulate {
            "`simulate`".to_string()
        } else {
            args.not_tlc.join(", ")
        };
        eprintln!(
            "error: --compat=tlc does not go with {what}: what TLC checks is written in its \
             configuration file (SPEC.cfg, or --config=FILE)"
        );
        return EXIT_SYSTEM;
    }
    let opts = nixie_tla_check::tlc::Options {
        spec: args.spec.clone(),
        config: args.config.clone(),
        workers: args.workers,
        coverage: args.coverage,
        dump: args.dump.clone(),
        no_deadlock: args.no_deadlock,
        library: std::env::var("NIXIE_TLA_LIB")
            .map(|lib| nixie_tla_check::tlc::library_path(&lib))
            .unwrap_or_default(),
        max_states: args.max_states,
    };
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    match nixie_tla_check::tlc::run(&opts, &mut out) {
        Ok(code) => code,
        Err(e) => {
            eprintln!("error: the report could not be written: {e}");
            EXIT_SYSTEM
        }
    }
}

/// Whether `name` is a zero-argument definition a role may name in `module`:
/// one of its own, a member of an unnamed instance, or one of a module it
/// extends.
fn names_visible_zero_arg(
    spec: &nixie_tla_syntax::LoadedSpec,
    module: &nixie_tla_syntax::Module,
    name: &str,
) -> bool {
    nixie_tla_syntax::visible_definition(spec, module, name).is_some_and(|d| d.params.is_empty())
}

/// Write one counterexample as `violation<n>.itf.json` (check) or one
/// sampled trace as `example<k>.itf.json` (simulate – Apalache's naming).
fn write_itf_as(prefix: &str, bmc: &Bmc, dir: &Path, spec: &str, n: usize) -> Result<String, u8> {
    let Some(doc) = bmc.counterexample_itf(spec) else {
        eprintln!("the counterexample could not be read back, so no ITF was written");
        return Err(EXIT_COUNTEREXAMPLE);
    };
    let text = match serde_json::to_string_pretty(&doc) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("could not render the counterexample as ITF: {e}");
            return Err(EXIT_SYSTEM);
        }
    };
    if let Err(e) = std::fs::create_dir_all(dir) {
        eprintln!("could not create {}: {e}", dir.display());
        return Err(EXIT_SYSTEM);
    }
    let out = dir.join(format!("{prefix}{n}.itf.json"));
    if let Err(e) = std::fs::write(&out, text) {
        eprintln!("could not write {}: {e}", out.display());
        return Err(EXIT_SYSTEM);
    }
    Ok(out.display().to_string())
}

/// Which of Apalache's exit codes a setup failure is.
fn exit_for(e: &SetupError) -> u8 {
    match e {
        SetupError::Types(_) | SetupError::NoSort { .. } => EXIT_TYPES,
        // A violated assumption is not a counterexample and not a defect in
        // the specification's *other* parts: TLC and Apalache report it and
        // abort, which is the 255 bucket here. It must never read as 12 –
        // there is no behaviour to show.
        SetupError::AssumptionViolated { .. } => EXIT_SYSTEM,
        // A frame the paranoid probe refused is a declined check, not a
        // counterexample: the 255 bucket, with the named cause in the
        // message.
        SetupError::FrameEscaped { .. } => EXIT_SYSTEM,
        // `--inv=P` where `P` is a temporal formula: Apalache's integration
        // corpus has this exact cell at **255** (`check --inv=FalseLiveness
        // LongPrefix.tla` → EXITCODE: ERROR (255)), unlike a merely
        // malformed role, which is 75. The property is fine; the *question*
        // was asked with the wrong flag, and that is a usage error.
        SetupError::Level { found, .. } if found == "a temporal formula" => EXIT_SYSTEM,
        // The memory limit reached while preparing is the run's `Unknown`.
        SetupError::Memory { .. } => EXIT_SYSTEM,
        SetupError::NoSuchDefinition(_)
        | SetupError::Lower { .. }
        | SetupError::Encode { .. }
        | SetupError::Level { .. }
        | SetupError::Replacement { .. } => EXIT_EVAL,
    }
}

fn describe(v: &nixie_tla_check::bmc::Verification) -> String {
    use nixie_tla_check::bmc::Verification;
    match v {
        Verification::Replayed => "yes".to_string(),
        Verification::NotDecoded(why) => format!("no, the model could not be read back: {why}"),
        Verification::NotReplayed(why) => format!("no, the trace does not replay: {why}"),
    }
}
