# Handoff – issue #129: the items half, all ten library crates in; the rule (classify first, then one compile and two verdicts); what is left is the owner's to decide

**Handoff** – 2026-12-12, on `refactor/129-items-rest` at its last commit, on top
of `main` at `e6507004`. Issue #129 is the dead-`pub`
sweep. Its buckets A and B (the modules) and its first five crates
(`nixie-math`, `nixie-base`, `nixie-opt`, `nixie-nlsat`, `nixie-core`)
landed in #213. This page is the other five: `nixie-proof`, `nixie-sat`,
`nixie-theories`, `nixie-spacer`, `nixie-solver`. Every library crate of
the workspace has now been through the rule; what remains is a list of
decisions, not work.

## What landed

| commit | what |
|---|---|
| `16016043` | `nixie-proof`: 15 modules nothing reaches and nothing names deleted with 188 tests; 31 narrowed, 54 behind `cfg(test)`; 24 modules the specification names left as on `main`. Report 330 → 181 |
| `f6df6721` | `nixie-sat`: 22 modules deleted with 202 tests; 156 narrowed, 106 behind `cfg(test)`; 22 modules the specification names left. Report 558 → 210 |
| `efda164f` | `nixie-theories`: 14 modules deleted with 246 tests; 404 narrowed, 667 behind `cfg(test)`, about 200 public items nothing reaches pruned; 8 modules the specification names left. Report 1 047 → 277 |
| `d0606d59` | `nixie-spacer`: 4 modules deleted with 31 tests; 56 narrowed, 87 behind `cfg(test)`; 9 modules the specification names left. Report 235 → 97 |
| `821d7aaf` | two fields only a `clear()` still wrote: the dead-state gate named them once it could fail |
| `4e4b04b7` | `nixie-solver`: 2 modules deleted with 65 tests; 158 narrowed, 152 behind `cfg(test)`, about 45 public items nothing reaches pruned; the environment guide's generator reads a crate-private knob table |
| `the commit that follows` | this page and the tools as they stand |

Across the ten crates: the report went **4 944 → 1 200** items (the
honest count; the script had under-counted `pub(crate)` items as public
before #213) and 14 modules; 59 modules nothing reaches and nothing
names were deleted with 1 014 tests; about 57 000 lines are gone.

Gate at the tip, rebased onto `main` at `e6507004`: `just
verify` green on the whole tree (build, clippy `-D warnings`, check,
rustfmt, rustdoc, every gate with `audit-pub` at 1 200 items and 14
modules, `dead-state`, `env`, `no_std` with warnings denied, both wasm32
builds, every member alone); the five crates with default features and
warnings denied and the minimal wasm build with warnings denied; `just
test` under nextest with `--no-fail-fast`: 10 461 of 10 469 pass; the
six failures are `main`'s own at that commit – five `nixie-wasm`
`js_api` tests and `get_value_scalar_rows`, all from its last commit, in
code this branch never touches – and the two timeouts are the recorded
ones. `just test-doc` fails on `main`'s doctest of `nixie-tla`.

## The rule, as it ended up

1. **Classify before touching.** One analysis compile of the pristine
   crate (`rootreach.py`): the crate's root is made private in a scratch
   copy, so no export counts as live, and the items other crates name in
   their `use nixie_x::…` trees are seeded (`#[allow(dead_code)]` makes
   rustc treat an item as a liveness root) – each type with every method
   of its impl blocks in every file of the crate. What rustc then reports
   is what production cannot reach, exactly. Two earlier mistakes made
   this step necessary: a name scan (a `Clause` in ten modules is not one
   structure) and a seed set that missed `impl Solver` blocks outside the
   defining file both called live modules dead.
2. **Read the specification for every unreached module.** A module the
   spec names (`sat-core.md` §3's techniques, `model-checking.md` §3's
   BMC and interpolation, `theories.md`'s `pb` and `utvpi`) and nothing
   reaches is **left as on `main`** – wire up or delete is the question
   #138 asked of the QE trio, and the owner's to answer. A module named
   nowhere – not by the spec, the guides, a README or another module's
   production code – is **deleted with its tests** (ADR 0023 #1). A test
   that exists only to keep dead code compiled is not a use
   (`nixie-solver`'s `s10_dead_modules.rs` says so of itself).
3. **Then the loop, on the reached modules only** (`run.sh CRATE plan`):
   narrow every reported `pub` to `pub(crate)`; the compiler keeps what
   must stay public; and `dead_code` gives two verdicts in **one
   compile**, because `cargo check --all-targets` builds the crate as its
   plain unit and again as the unit-test harness. Dead in both: deleted.
   Dead in the plain unit alone: the tests reach it, `#[cfg(test)]`, tests
   kept. Dead in the harness alone: a public item nothing reaches – left
   for the prune (4). The harness unit's verdict is read from cargo's
   cache (`--lib --profile test` right after a green compile: 0.1–0.4 s,
   no rustc); the plain unit's is in the compile's own count. A real
   compile of the harness unit alone gives the same 89 diagnostics as the
   replay: the cache read is sound.
4. **The prune** (`prune.py`): the public items nothing reaches, compile
   by compile, with a keep set of what other crates name by path, what
   the crate's own `tests/`, `benches/` and `examples/` name, and what
   the docs write as code. The workspace compile and the doctests are the
   check: `nixie-solver`'s doctests gave back two documented items the
   keep set had missed.
5. **Fields are by hand** (`fieldgate.py` finds the sites, the compiler
   names them): read by the tests alone → the field and every write
   behind `cfg(test)`; never read → deleted with its writes. Grouped
   diagnostics (`fields \`a\` and \`b\` are never read`) give one line for
   several fields: gate each field by its own line, bottom-up.
6. **Then the bar**: `verify.sh CRATE` (fmt, check, clippy, rustdoc,
   doctests); the workspace check; **every configuration with warnings
   denied** – default features, `no_std`, both wasm32 builds of
   `nixie-wasm` (the `minimal` one included: it is clean on `main` only
   because exported items cannot be called dead); the crate's tests;
   `just verify`; `just test`.

## What the rule found that the first five crates' commits had wrong

The first five crates were swept on the harness unit's verdict alone, and
that deleted public items nothing reaches under the label "dead even with
the tests" (about 150: the tactic probes and e-matching heuristics,
`CondTactic`, the model converters). #213's record says so. The audit
found nothing reachable lost, with one exception the sweep restored
(`OrElseTactic`, `RepeatTactic`, `ThenTactic`: named by
`extension-points.md` §4). The five crates here prune the same class of
item, but knowingly, after the specification was read, and the prunes are
listed in each commit.

## The decisions that are the owner's

Each line is a module (or group) the specification names and no product
reaches. Each is as on `main`, counted by the ratchet, with its tests.

| crate | spec-named and unreached | what the spec says |
|---|---|---|
| `nixie-opt` | the six solvers `rc2`, `maxhs`, `pmres`, `ihs`, `sortmax`, `cardinality_network` | `optimization.md` §1.2: "`nixie --maxsat` reaches none of them" |
| `nixie-math` | the F4 algorithm, `hilbert_basis`, `SparseMatrix` | `foundations.md` §2.1 |
| `nixie-proof` | 24 modules, 165 reported items, 304 tests: the Coq/Lean/Isabelle exports, DRAT/Alethe/LFSC/Carcara with their converters, the builders and the checker, the proof operations, `interpolant` | `proof-and-certification.md` §2 |
| `nixie-sat` | 22 modules, 140 items: the §3 techniques (`subsumption`, `cce`, `els`, `gate`, `vivification`, `distillation`, …), `tactics`, `cube`, `cube_solver`, and §6's `allsat`, `backbone`, `unsat_core`, `maxsat` | `sat-core.md` §3, §6 – the solver's in-processing lives in `solver/*` and calls none of them |
| `nixie-theories` | 8 modules: `pb`, `utvpi`, `special_relations`, and the submodules `arithmetic/lia/pb`, `bv/word_level`, `set/membership`, `set/subset`, `string/string_length_reasoning` | `theories.md` §14, §3.4, §4.2, §6.2, §9 |
| `nixie-spacer` | 9 modules: `bmc` with its tactic, `abduction`, `recursive`, `nonlinear`, `Interpolator`, `invariant`, `ChcParser`, `SafetyProof` | `model-checking.md` §3 – the engine decides by PDR alone |

The question for each is #138's: a route waiting to be wired, or a second
copy of something already in the tree. On #138 the answer was "delete,
all four, and widen the sweep".

## Findings about `main` on the way

* **Two tests race in `mid_bva_soundness.rs`** (`nixie-sat`): a parallel
  test sets `NIXIE_ANDGATE` in the same process; under a full `cargo
  test` run `mid_andgate_differential_soundness` fails on `main` 4 times
  in 10, as its own comment predicts (nextest is safe).
* **`qfidl_qlock_11_base_is_unsat`** (`nixie-solver`) asserts `unsat`
  where its message says "unknown/timeout is acceptable but weak"; under
  a full parallel run at a load of 20+ it fails at 20 s, and passes alone
  three times in 8–18 s. It fails on `main` too, at the
  same 20 s. A complete run (`--no-fail-fast`: nextest halts at the first
  failure otherwise) of `main` at `ad3be378` (one rebase earlier) is 11 186 of 11 199 passed
  with 8 failures – five in `nixie-wasm`'s `js_api`, this one,
  `get_value_scalar_rows` and `uflra…set9` – and 5 timeouts; of this
  branch 10 436 of 10 441 with this one failure and 4 timeouts.
* **`just test-doc` fails on `main`**: a doctest of `nixie-tla`
  (`slice.rs:19`, "y is outside the cone of x").
* **The minimal wasm build was never denied warnings**: `verify` runs it
  by exit code alone; with `-Dwarnings` it is clean on `main` only
  because exported items cannot be dead. `nixie-theories`' `ania_ground`,
  `nia_cdcl` and `nl_dispatch` sat outside the `nlsat` feature that
  exists to keep them out of that module; they are behind it now.
* **The environment guide's generator** knew only `pub struct` as a knob
  table; narrowed, `SolverDiagnostics` and `SatDiagnostics` would have
  relabelled 33 diagnostics knobs as experiment switches.
* **Two worktrees of one repository must not share a `target/`**: cargo
  hashes package ids relative to the workspace root, so each worktree
  reuses the other's binaries. A suite run after a `main` worktree shared
  mine ran `main`'s test binary (it looked for fixtures under a path
  that no longer existed). Separate target directories, or `touch` the
  sources after.
* The session outlived the volume twice: `/media/data` is shared with
  other projects and fell to 12 M. `target/debug/build` and
  `target/debug/incremental` were most of this worktree's share.

## How to continue (if a decision above is "delete")

The tools are beside this page, `2026-12-11-issue-129-items-half.tools.sh`:
`sh` it into a scratch directory (they hard-code `/tmp/nixie-129` and the
worktree `/media/data/proj/nixie-wt-129`; `NIXIE_SWEEP_WORKTREE`
overrides the latter).

1. `python3 mkroots.py CRATE nixie_crate` writes `roots-CRATE.json` from
   what the other crates name; `python3 rootreach.py CRATE roots.json`
   compiles the analysis and prints the per-module table (`live`, `dead`).
   A module with only `default`, `fmt`, `clone` live is unreached.
2. Read the spec for each unreached module (`spec/system/*.md`, the
   guides, the crate's README, and `grep -rn crate::mod::` for users
   inside the crate). Unnamed: `python3 post.py drop-module CRATE files…`
   (then `librebuild.py CRATE BASE swept-lib.rs DROP,… KEEP,…` rebuilds
   `lib.rs` from `BASE`'s). Named: leave it.
3. `python3 census.py WORKTREE`; a plan is its rows of one crate whose
   `vis` is `pub` and class `nobody`/`src-only`, minus the modules left
   as on `main`, minus rows whose file is gone.
4. `run.sh CRATE plan` (or `resume`): the loop. It stops at the
   fields-and-variants pass and on `NO PROGRESS`.
5. `dead.py apply` for the dead-even fields; `fieldgate.py CRATE
   names…` for the test-only ones (read the constructors afterwards);
   `prune.py CRATE keep.json` for the public items nothing reaches.
6. `verify.sh CRATE`, then the configurations with warnings denied, the
   crate's tests under nextest, `just verify`, `just test`; re-record the
   ratchet (`--fail-over N` and the sentence in the `justfile`).

Three registries under the scratch directory decide what the repair may
delete: `gated-names.txt` (behind `cfg(test)`), `gone-names.txt` (deleted
by hand) and `dead-names.txt` (deleted by the loop). `run.sh` resets all
three per crate. A module dropped by hand must land in the second before
the next compile – `post.py drop-module` does it.

## What the tools got wrong, and what was done about it

Each of these deleted or mis-gated something in this session; each is
fixed in the bundle, and each is the reason a step above says "by hand".

* **`census.py` placed a row one line high** for an undocumented item
  with a blank line above it (`^\s*` started the match at the blank
  line). Every plan before `nixie-solver` happened to have a doc comment
  above each item.
* **`fix.py` deleted the tests' caller of a gated item**: when it gated
  an item for naming a gated one it did not register the item's name, so
  the next item up the chain was taken for a deleted item's orphan. This
  is what deleted 194 unit tests in the first `nixie-math` attempt and
  `calculate_quality` here; a gated reference now registers its item.
* **`fix.py` cut a construction as a match arm** ("no variant … named
  `X` found" at a `Path::X {..}` literal) and ate the arm above it; an
  arm is known by its arrow on the error's line.
* **`dead.py cfgtest` gated a type and left its impl blocks** dangling;
  they are gated with it now, in the type's own file only (`nixie-sat`
  has two `BinaryImplicationGraph`s).
* **`fix.py` gated a `use` statement whole** when one leaf was tests-only;
  the leaf moves to a statement of its own.
* **`gone-names.txt` was not reset per crate**: a `nixie-proof` name
  (`Clause`, `Symbol`) made the repair delete a `nixie-sat` test.
* **`fieldgate.py` wrote its gates top-down**, each shifting the next
  position: four gates landed on one field. Bottom-up now, and useless on
  grouped diagnostics.
* **`librebuild.py` and line-based import removal** left attributes
  dangling above the next item (a `#[cfg(feature = "std")]` that gated a
  struct out of `no_std`). After any of them: `grep -n -A1 '#\[cfg'` for
  an attribute followed by a blank line or a comment.

## What it left

The worktree `/media/data/proj/nixie-wt-129` (branch
`refactor/129-items-rest`), its `target/` (under 2 G now),
`/tmp/nixie-129` (scratch, logs, the registries) and, until it is
removed, `/tmp/nixie-129/mainwt` with its own `target`
(`/tmp/nixie-129/main-target`), created for one run of `main`'s suite:
`git worktree remove --force /tmp/nixie-129/mainwt` and `rm -rf
/tmp/nixie-129/main-target` when done. Nothing in the worktree is not on
`origin`.
