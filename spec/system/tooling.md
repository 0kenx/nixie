# Tooling

**Scope.** The crates that are not the product: learned heuristics, the
SMT-COMP entry tooling, the test-input loader, the `no_std` smoke binary,
the benchmark harnesses, and the fuzz targets. None of them is a dependency
of a product ([`architecture.md`](architecture.md) §4.1).

## 1. `nixie-ml`: learned heuristics

1. The crate provides the models (`DecisionTree`, `LinearModel`,
   `NeuralNetwork` under `models`), the learners for branching
   (`BranchingLearner`), restarts (`AdaptiveRestart`, `RestartPolicyLearner`)
   and clause deletion (`DeletionPolicy`, `UsefulnessPredictor`), the
   tactic selector (`TacticSelector`, `MlTacticEngine`, `Portfolio` with
   `FormulaFeatures` extracted by `FeatureExtractor`), and the training
   loop (`DataCollector`, `OfflineTrainer`, `OnlineLearner`).
2. **A prediction never changes a verdict.** A learned heuristic chooses a
   posture, an order or a budget; the answer comes from the solver, under
   the verdict contract, whatever the heuristic decided.
3. **A prediction carries its confidence** (`Prediction<T>` with
   `is_confident(threshold)`); below the threshold the default posture is
   used, so a model that is unsure is inert.
4. **A learned heuristic is a heuristic**: enabling it by default is a
   measurement-protocol decision ([`measurement.md`](measurement.md) §3),
   and its training labels, features and hyper-parameters are recorded with
   every measurement that claims a gain. The CLI's `--ml-tactic-selection`
   is off by default.
5. `#![forbid(unsafe_code)]`; the crate writes to no stream.

## 2. `nixie-smtcomp`: the competition entry

1. **What it is**: the runner for an SMT-COMP StarExec entry – benchmark
   loading (`loader`, `svcomp`), logic detection from a benchmark's name
   and content (`logic_detector::{detect_logic, detect_theory_bits,
   logic_from_bits}`), the result reporter (`reporter`), the statistics
   (`statistics`), memory and time limits (`memory::MemoryLimiter`,
   `starexec`), parallel execution (`parallel::ParallelRunner`),
   resumption of an interrupted run (`resumption`), the virtual-best
   solver (`virtual_best`), filtering, sampling, the predictor, the
   submission packager, and the reports: HTML, PDF, plots, the regression
   tracker, the CI integration and the dashboard (`dashboard`, `websocket`).
2. **Model verification**: `model_verify::ModelVerifier` re-checks every
   `sat` answer of a run against the benchmark; a disagreement is reported
   as a wrong answer, never as a match.
3. **The honest comparator.** In every comparison a tool of this crate
   makes, an `unknown` from either solver never counts as an agreement;
   a benchmark only counts as *correct* when both solvers decide it and
   agree.
4. **Determinism of a run**: the runner records the seed, the limits and
   the binary's hash with every result; two runs with the same inputs
   produce the same verdicts.
5. `#![forbid(unsafe_code)]`; the crate writes reports to files the caller
   names and to no stream unless asked.

## 3. Benchmark harnesses

| Crate | Role | Rule |
|---|---|---|
| `bench-regression` | performance regression testing on corpora, with a history directory | compares a candidate with a baseline at identical deterministic counters ([`measurement.md`](measurement.md) §2) |
| `bench-profile` | profiling benchmarks (criterion) of the hot paths | a benchmark's numbers are for the machine that produced them; they are never compared across hosts |
| `nixie-z3-parity` | the Z3 differential suite, `just parity` | the honest comparator (§2.3), per-logic results, a fixed reference binary version recorded with the run; a MaxSAT family that runs through the shipped path |
| `nixie-obligation` | the obligation generator and runner for the encode-depth benchmarks | generated instances are content-addressed and reproducible from a seed |

Every bench crate is a workspace member (`publish = false`) so that all of
them resolve against the one `Cargo.lock` (ADR
[0009](../ADRs/0009-workspace-shape.md)). A harness's inputs, cells and
records follow the result-store rules of [`measurement.md`](measurement.md)
§5. Every directory under `bench/` carries a README stating its role, its
entry point and the corpora it needs (`just doc-gate` fails on one
without), and the benchmarking guide maps them.

## 4. `nixie-testcorpus`: the one loader for test inputs

1. Every test obtains its input through `nixie-testcorpus`
   (`read`, `read_bytes`, `read_opt`, `read_bytes_opt`, `require_path`, the
   `read_or_skip!` macro), which resolves the path against the workspace
   root (`repo_root`, `corpus_path`). There is no other way.
2. Two kinds of input exist: tracked fixtures under
   `<crate>/tests/fixtures/`, xz-compressed when their plain form would
   exceed the repository's size ceiling and decompressed on read; and the
   external corpora at the workspace root, gitignored and fetched out of
   band (`is_external`).
3. **A soundness test that cannot run its input never reports success.** A
   missing external input fails loudly with a `[corpus-missing]` diagnosis
   that names the file and the fix; `NIXIE_CORPUS_MISSING=skip` turns that
   into a visible `[corpus-skip]` note and an early return for a run that
   deliberately goes without (`skip_requested`). A linked worktree reads
   the primary checkout's copy.
4. The crate is a test helper and is never shipped.

## 5. `nixie-nostd-smoke`

The `no_std` configuration's smoke binary: it runs the solver compiled
without `std` on a small goal and exits non-zero on any answer but the
expected one. `just verify` builds and runs it
([`verification.md`](verification.md) §2).

## 6. Fuzzing

1. The fuzz targets live under `fuzz/` as a standalone crate (cargo-fuzz
   needs a nightly toolchain): the SMT-LIB parser, the term builder, the
   solver, the arithmetic, bit-vector and array theories, the quantifier
   paths, the tactics and parse-and-solve.
2. A fuzz target's oracle is the verdict contract: a panic, a hang past
   the target's timeout, or a wrong verdict against the target's own
   checker is a finding; `unknown` is not.
3. `just fuzz-smoke` runs every target for a short budget; `just
   fuzz-nightly` for the longer one. A corpus a target finds is kept under
   `fuzz/corpus/`, never committed; a minimized reproducer becomes a
   regression test.

## 7. Scripts

`scripts/` holds the generators and the gates' helpers: the two
documentation generators ([`engineering.md`](engineering.md) §5), the
unreachable-public-API census (`unreachable_pub.py`, `just audit-pub`), the
per-member feature assertion (`member_features.py`, `just member-check`),
the wasm build, the flamegraph, the perf checks and the parity and SMT-COMP
packaging helpers. A script that generates a page or a gate's input is the
only way that page or input changes.
