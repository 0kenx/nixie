# Handoff – the architecture pass over issues 61, 62, 89–97

**Handoff** – 2026-11-29, branch `arch/smooth` from `main` @ `1ff92151`,
merged to `main`. The session read the eleven issues together with the
source and found that #61, #90 and #92 are one defect – the orchestrator
had no boundary a theory could be written against, so theory code and
theory state accreted inside `Solver` – and took the first step of that
boundary plus the duplicated-concern deletions (#62) and the SAT core's
half of ADR 0028 (#96). ADR 0030 records the decisions.

## What landed

| commit | issue | what |
|---|---|---|
| `bc5fbdbe` | #61 | the ground passes of arrays, bit-vectors, datatypes, floats and strings (≈11K lines) move to `nixie-theories` under their theory as methods of `nixie_theories::goal::Goal`; the orchestrator builds the views in `solver::goal_view`; the string model's publication stays (`solver::string_model`) |
| `e5121315` | #90 | `nixie_solver::Solver` 127 → 35 fields, seventeen components in `solver::state`, each with its own `reset` |
| `605b1f41` | #62 | seven of eight "portfolios" and the other unreached modules of the same census deleted (11,285 lines); the CLI's is the one a product reaches |
| `db9cbf4a` | #90 | `nixie_sat::Solver` 197 → 29 fields (hot state stays at the top), eleven components |
| `151d2b83` | #96 | the SAT core's default, presets and constructor read no environment: `nixie_sat::SatEnvOverrides`, applied by the CLI's DIMACS paths and carried by the orchestrator's `from_env` |
| `ac852adf` | – | ADR 0030; the theory, solver, configuration, engineering, architecture and verification pages; `just fields-gate` at 29/35 and a 40-field ceiling per component |

`scripts/componentize.py` is the tool both splits used (a plan maps
fields to components; it regroups the struct, the constructor literal and
the exhaustive census and rewrites the paths; the compiler is the check).
The plans used are not kept; the state modules are the record.

## Measured

* Paired instruction counts (`bench/perf_gate/paired_instructions.sh`,
  candidate = `ac852adf`, baseline = `1ff92151`, both `--release` with
  LTO): geomean instruction ratio **1.0000 over 12 cells** (the 8 gate
  corpus cells and the 4 `satcomp2025-big` cells present), every cell's
  verdict and conflict count identical – the splits change no trajectory
  and cost nothing measurable.
* `cargo nextest run --workspace --all-features --lib --bins --tests` on
  `ac852adf`, private target, in a worktree: **11,718 run, 11,711 pass,
  4 time out, 3 fail, 20 skipped**. The four timeouts are the four the
  previous handoff recorded (the BV random differentials and the two array
  memory-alias shapes; the second of those is now
  `solver::array_ground_tests::memory_alias_shape_converges`, the same
  test moved with its file). The three failures are
  `nixie-z3-parity::cross_env_verdict_agreement`, which reads
  `bench/z3_parity/results.<os>-<arch>.json`: those records are
  gitignored (`/.gitignore:10`) and exist only in the main checkout's
  working tree, so every fresh worktree fails them – an environment fact,
  not a regression; it is worth deciding whether the records should be
  tracked, as the test's own message says they must be.
* `cargo clippy --workspace --all-features --all-targets -D warnings`,
  `cargo fmt --check`, `cargo machete`, `cargo check -p nixie
  --no-default-features`, and the documentation, manifest, configuration,
  fields, citations and public-API gates: green.

## Open, with the next step

1. **The write half of the view (#61, #92).** A view through which a pass
   adds a ground lemma, mints an atom and records an undo entry; then the
   axiom passes (`array_axioms`, `dt_axioms`, `fp_fold`) and the model
   passes (`set_model`, `bag_model`, `array_completion_certify`) follow,
   and ADR 0027 rule 3's single certification entry point with them.
2. **The typed knob registry (#96).** One declared table per crate,
   filled by `from_env`, carried in the configuration. A read-only survey
   this session found ≈70% of the 312 sites scriptable and four real
   blockers: eight different truthiness rules, names read with two
   meanings (`NIXIE_PRESUB`, `NIXIE_PRESUB_Z3PROBE`, `NIXIE_CWRITE`,
   `NIXIE_PREWALK`), four knobs whose unset default differs between `std`
   (on) and `no_std` (off) – `GATE_SUBSUME`, `SSR_BIN`, `ELS_PRESEARCH`,
   `ASSERT_FOLD` – and ≈120 diagnostic gates that belong to `tracing`, not
   a knob struct.
3. **`Solver::reset` leaves fields alone.** With each component's `reset`
   beside its fields it is visible which ones `reset` never touched before
   either (e.g. `DistinctState`'s specs, `FpState`'s fold ledger,
   `SetBagState`'s flags). A probe (`distinct` over 40 variables, `reset`,
   a fresh goal) showed no wrong answer; each component's list is the
   audit.

## Artifacts

* `/media/data/proj/nixie-base-1ff9` (baseline worktree) and the release
  directories are removed after the comparison; the agent worktree under
  `.claude/worktrees/` is locked by the harness and its build directory
  was cleaned.
