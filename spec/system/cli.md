# The command line: `nixie-cli`

**Scope.** The `nixie` binary: what it reads, what it prints, how it exits,
which of its front doors are compiled in. The crate is a product layer
([`architecture.md`](architecture.md) §1): it parses, configures, calls
`nixie-solver` and prints.

## 1. Invocation

```
nixie [OPTIONS] [FILE]...
```

1. **Inputs** are SMT-LIB 2 files by default; `-` or no file reads the
   standard input; glob patterns and `-R/--recursive` expand to files.
   `--input-format` selects `smtlib`, `dimacs`, `qdimacs`, `tptp` or
   `wcnf`; a `.wcnf` file selects the MaxSAT path on its own, `--dimacs`
   the DIMACS path, `--maxsat` the MaxSAT path. An SMT-LIB script whose
   first top-level `set-logic` is `HORN` (or a script with no `set-logic`
   run under `--logic HORN`) selects the Horn-clause path on its own, from
   a file, the standard input, or the REST server (`/solve`, `/check-sat`).
   `tptp` (and a `.p` or `.tptp` file) needs the `tptp` feature (§2).
2. **Streams.** SMT-LIB responses go to the standard output (or `-o`); every
   diagnostic – the progress line, statistics, warnings – goes to the
   standard error stream. A pipe on the standard output carries the
   responses and nothing else.
3. **Exit status.** `0` when every input was processed to its end;
   `1` when an input could not be processed (an I/O error, an unsupported
   logic name, a command-line error). An SMT-LIB error inside a script is a
   response (`(error "…")`) after which execution continues, so it exits
   `0`.
4. **Several files** are processed in order, each with a fresh context; the
   response stream of one ends before the next begins.
5. **Output formats**: `-f smtlib` (default), `-f json`, `-f yaml` (a
   document per input with each result, its timing and its error).

## 2. Front doors that are features

A front end that is not the solver is a Cargo feature, off by default; a
flag whose feature is missing exits with a message naming the feature
instead of solving without it (ADR [0013](../ADRs/0013-cli-features.md)).

| Feature | Flag | What it runs |
|---|---|---|
| `lsp` | `--lsp` | a Language Server Protocol server for SMT-LIB files |
| `server` | `--server [--port N]` | a REST/WebSocket API: solve scripts, `/optimize`, progress events |
| `dashboard` (needs `server`, `bench`) | `--dashboard [--dashboard-port N]` | the live dashboard: the solve's own counters over HTTP and a WebSocket feed of its own, with pause and cancel that reach the solver (issue #144) |
| `bench` | `nixie dashboard render` | the SMT-COMP-style performance report |
| `ml` | `--ml-tactic-selection` | the learned tactic selector (`nixie-ml`) choosing a solver posture per formula and learning from outcomes |
| `tptp` | `--input-format tptp`, `--tptp-output`, a `.p` or `.tptp` file | the TPTP front end: TPTP in, SMT-LIB out of it, SZS status output |
| `count` | `--count-models`, `--count-method`, `--count-samples`, `--count-export` | the model counter, exact and approximate |
| `distributed` | `--coordinator HOST:PORT`, `--worker HOST:PORT`, `--num-cubes N` | the distributed solver: a coordinator that listens and workers that connect |
| `tutorial` | `--tutorial [SECTION]` | the built-in tutorial |
| `all-fronts` | – | all of the above, what `just build`, `just test` and `just verify` compile |

`cargo build -p nixie-cli` is the solve-only binary: no TPTP parser, no
model counter and no listening socket is linked into it; `tokio` stays a
plain dependency because `cli_main` is async whatever the features.
Integration tests of a feature are `#![cfg(feature = …)]`, skipped rather
than failed in a default build.

## 3. Solver configuration from the command line

1. `--preset NAME`: `fast`, `balanced`, `thorough`, `minimal` for SMT-LIB
   input; `default`, `industrial`, `random`, `cryptographic`, `hardware`,
   `aggressive`, `conservative`, `glucose`, `minisat`, `cadical` for DIMACS
   input. An unknown name is an error that lists the valid ones.
2. `--logic NAME` sets the logic before the script; a `(set-logic …)` in
   the script replaces it.
3. Resource limits: `--timeout` (seconds, `0` = none), `--memory-limit`
   (MB), `--conflict-limit`, `--decision-limit`, `--mbqi-max-rounds`.
4. `--simplify` enables the orchestrator's preprocessing; `--strategy`
   selects the search posture; `--parallel`, `--threads`,
   `--portfolio-mode` and `--portfolio-timeout` the parallel drivers of the
   SAT core.
5. `--certified-mode` requires certified mode for the whole run
   ([`proof-and-certification.md`](proof-and-certification.md) §4.1).

## 4. Modes of use

| Mode | Flags | Contract |
|---|---|---|
| batch solve | default | responses on stdout, exit per §1.3 |
| interactive | `-i/--interactive` | a REPL with highlighting and completion. Commands share declarations and definitions in the current scope. Each response precedes the next prompt |
| watch | `-w/--watch` | re-run on every change of the input file |
| SMT-COMP output | `--smtcomp` | the verdict lines only, in the competition's spelling |
| DIMACS | `--dimacs` / `--input-format dimacs` | the verdict in SMT-LIB spelling; with `--dimacs-output`, the SAT-competition spelling `s SATISFIABLE`/`s UNSATISFIABLE` and a `v …` model line |
| QDIMACS | `--input-format qdimacs` | posed to the solver as a quantified formula ([`sat-core.md`](sat-core.md) §5.4) |
| MaxSAT | `--maxsat` / `--optimize` with CNF input | `unsat`, `optimal <cost>`, `sat <cost>` or `unknown`, then the model ([`optimization.md`](optimization.md) §1.1) |
| Horn clauses | `(set-logic HORN)` in the script, or `--logic HORN` | the CHC-COMP verdict: `sat` (an interpretation of the predicates exists), `unsat` (a derivation of `false` exists) or `unknown`; honors `--timeout` / REST `timeout_ms`; one verdict per script, `get-model` unanswered ([`model-checking.md`](model-checking.md) §4) |
| TPTP (`tptp`) | `--input-format tptp`, `--tptp-output` | the TPTP front end; SZS status output |
| model enumeration | `--enumerate-models`, `--max-models` | every model distinct and validated |
| model counting (`count`) | `--count-models`, `--count-method`, `--count-samples`, `--count-export` | a count is exact or an estimate, labelled |
| unsat cores | `--unsat-core`, `--minimize-core` | the core printed after `unsat` |
| proofs | `--proof-log FILE`, `--verify-proof-log FILE`, `--validate-proof`, `--verify-proof`, `--proof-dot FILE` | a binary proof log written after each solve; offline verification prints `PROOF VALID` or `PROOF INVALID: <reason>`; model validation with `--validate-model` |
| interpolation | `--interpolate`, `--interpolate-format`, `--interpolate-algorithm` | a Craig interpolant of an unsatisfiable `A ∧ B` ([`proof-and-certification.md`](proof-and-certification.md) §1.4), where the script names the partitions with the CLI's `assert-partition A/B` commands; when the proof's steps cannot be attributed to the partitions the mode says so and returns no interpolant |
| analysis | `--analyze`, `--classify`, `--auto-tune`, `--dependencies`, `--diagnostic` | problem statistics, classification, a recommended configuration, the assertion dependency graph, diagnostic checks – none of them solves |
| formatting | `--format-smtlib`, `--validate-only` | pretty-print without solving; syntax validation only |
| CI/CD | `--cicd`, `--cicd-report FILE`, `--cicd-strict` | machine-readable report; non-zero exit on any error |
| caching and checkpoints | `--cache`, `--cache-dir`, `--benchmark-file`, `--checkpoint*`, `--resume*` | results cached by content hash; a long run's state checkpointed and resumable |
| distributed (`distributed`) | `--coordinator HOST:PORT`, `--worker HOST:PORT`, `--num-cubes N` | one coordinator and worker processes sharing cubes |
| completions | `--completions bash\|zsh\|fish\|elvish\|powershell` | the shell completion script |
| tutorial (`tutorial`) and examples | `--tutorial [SECTION]`, `--examples` | the built-in tutorial; usage examples |

Rules for every mode:

1. A mode that reports a verdict reports the solver's verdict; none of
   them promotes `unknown`.
2. A mode that reports a model, a core, a count or an interpolant reports
   one that was checked ([`overview.md`](overview.md) §3).
3. `--verbose`/`-v`, `--quiet`/`-q`, `--no-color`, `--time`, `--stats`,
   `--memory`, `--progress` change diagnostics only. `--verbosity debug`
   (or `trace`) enables every diagnostic target at that level;
   `RUST_LOG=<target>=debug` names the targets of the one trace a run is
   after ([`configuration.md`](configuration.md) §6).

## 5. The REST server (`--server`)

1. The server accepts an SMT-LIB script and returns the responses; it
   exposes `/optimize` for the `Optimizer` ([`optimization.md`](optimization.md)
   §2). It publishes no progress events: the live dashboard (`--dashboard`,
   §4) is a server of its own, fed by the search's poll.
2. A request's solve runs with the request's `timeout_ms`: handed to the
   solver as a leading `(set-option :timeout N)` is, it is read where the
   search polls and in the theory callbacks, and a `check-sat` that runs out
   of it answers `unknown` (issue #144). `None` and `0` leave the solver
   unbounded. Searches run off the async runtime threads. When the server
   detects a disconnect, it releases the session and signals the worker
   to stop at the next search poll. The interrupted check answers
   `unknown` internally and the abandoned request publishes no result.
   A step without a poll can still run to completion (issue #212).

   `/optimize` reads one Int or Real objective in the script's final scope
   and minimizes it by default. The direction may also be `maximize`.
   All probes share one timeout. The response contains `optimal_value`
   and the attaining `model` for both `optimal` and `sat`. Only `optimal`
   proves that no better solution exists. Other outcomes are `unsat`,
   `unbounded`, `unknown` and an input error (issue #211).
3. The server is a library consumer like any other: the verdict contract
   holds, and nothing it prints reaches the response stream.
4. **A panic in a request is that request's error, not the server's
   end.** Every route is served through a panic boundary that answers a
   panicking handler with status 500 and `{"error": "internal: …"}`
   carrying the panic's message, logs it at `error`, and serves the next
   request; the language server's boundary answers a JSON-RPC internal
   error and keeps the connection. Each boundary is tested with a request
   that panics under `cfg(test)`. The boundary runs in the `server`
   profile, which unwinds; a `release` build aborts on the panic instead,
   which is the shipped solver's policy (ADR
   [0024](../ADRs/0024-panic-policy-and-unsafe-policy.md)).

## 6. Builds

`cargo build -p nixie-cli` builds the solve-only binary;
`cargo build -p nixie-cli --features all-fronts` builds every front door;
`cargo install --path nixie-cli` installs the default. `just build` and
`just verify` select `--all-features`. The servers are built and shipped
with `cargo build --profile server -p nixie-cli --features server` (and
`--features lsp` for the language server): the `server` profile is
`release` with `panic = "unwind"`, without which §5.4's boundary never
runs ([`engineering.md`](engineering.md) §1.4).
