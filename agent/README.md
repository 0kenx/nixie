# Agent memory

`agent/` is where a working session keeps what it learns and what it hands
on. Everything under `agent/memory/` is **transient state**: it describes
the tree as it was when it was written and is expected to go stale. Nothing
here is a requirement. The requirements are in [`spec/`](../spec/README.md);
a page here that disagrees with a page there is stale, and the
specification wins (ADR [0014](../spec/ADRs/0014-documentation-split.md)).

## The four kinds

| Directory | Holds | Written when | Read when |
|---|---|---|---|
| [`memory/guides/`](memory/guides/) | how to use and work on the tree as it is: tutorials, per-feature usage and limits, tuning advice, the corpora, the environment registry | a feature's shape changes enough that a user would be misled | before using a feature or running a harness |
| [`memory/handoffs/`](memory/handoffs/) | the state of a piece of work between sessions: what was done, what is left, what was measured, what to read first | at the end of a session, or when a step is closed | at the start of a session that continues the work |
| [`memory/studies/`](memory/studies/) | measurements and their evidence: a question, its method, its numbers, its verdict – including the negative ones | when an experiment is run or a measurement is recorded | before repeating an experiment, and when a decision's evidence is wanted |
| [`memory/soundness-record.md`](memory/soundness-record.md) | a dated census of the wrong answers: a row per wrong answer with its layer, its finder and the test that pins it, and the planted-fault score of the certified gate | when a wrong answer is found, or an older one is read and dated | before a soundness fix, and when the ledger's rows are asked for |
| [`memory/debug-only-ledger.md`](memory/debug-only-ledger.md) | a registry of the tree's debug-only checks: a row per `debug_assert!` and `cfg(debug_assertions)` item, saying what it guards and the worst a release build does; held to the code by `just debug-only-gate` | when a check is kept debug-only, or one becomes an `assert!` | before adding a `debug_assert!`, and when a release build misbehaves where the debug one panics |
| [`scripts/recursion_allowed.txt`](../scripts/recursion_allowed.txt) | the recursion ledger: one line per function the audit finds on a cycle of a library crate's call graph, saying what bounds its depth – the stack budget it checks, a cap, a structure of the input, or a check on every path back to it; held to the code by `just recursion-gate` | when a function recurses, or a recursion becomes a loop or checks the budget | before writing a recursive walker, and when a small stack overflows where a large one did not |

## Rules

1. **Date what you write.** A guide's first lines say what it was verified
   against (a commit, a date); a handoff names the session and the HEAD it
   describes; a study names its date and its inputs. A page that was not
   verified against the tree says so.
2. **Say what kind of page it is.** The first line of a page carries one of
   `Guide`, `Handoff`, `Study`, so a reader knows what to expect of its
   truth value.
3. **Never a requirement.** A rule a contribution must follow belongs in
   `spec/`; if a page here states one, move it there and cite the ADR.
4. **Negative results are records.** A study whose verdict is "no gain" or
   "unsound" is finished work and stays; a cancelled idea with a recorded
   verdict is a step that does not need repeating.
5. **Raw data stays small and in pieces.** No tracked file exceeds 1 MB;
   a study's data lives beside it under `assets/` or `data/` in pieces below
   the ceiling, and a machine-specific result tree (`precompile/<commit>/`)
   is never committed.
6. **Links from memory into the specification are one-way.** A page here may
   cite a specification page; a specification page cites a page here only
   as the place a generated registry or a piece of evidence lives, never as
   authority.
7. **Leave the tree as you found it, plus your record.** A session that
   opened worktrees or artifacts for a step removes them when the step
   lands; its handoff says what it left.

## Conventions

- **File names**: guides are `kebab-case.md` by topic; handoffs are
  `YYYY-MM-DD-<topic>.md`; studies are `YYYY-MM-DD-<topic>.md` (the older
  `YYYY-MM-<topic>.md` names are kept as they are). Assets sit in a
  directory named after the page (`assets/<date>-<topic>/`), data in
  `data/`.
- **`AGENTS.md`** is untracked local guidance (`/.gitignore`). Older
  handoffs that say "read `AGENTS.md` first" refer to it; the rules it
  carried that apply to every contribution are now in
  [`spec/system/verification.md`](../spec/system/verification.md) (the
  verification bar and the soundness rules),
  [`spec/system/measurement.md`](../spec/system/measurement.md) (the
  benchmarking protocol) and
  [`spec/system/engineering.md`](../spec/system/engineering.md) §7 (git
  discipline).
- **Typographic conventions** are the specification's
  ([`spec/system/engineering.md`](../spec/system/engineering.md) §6): en
  dashes, one idea per sentence.

## Where to start

| You want to | Read |
|---|---|
| use the solver from Rust, the CLI or SMT-LIB | [`guides/getting-started.md`](memory/guides/getting-started.md), then the per-theory [`guides/theory-guide.md`](memory/guides/theory-guide.md) |
| tune a formula or a run | [`guides/performance.md`](memory/guides/performance.md), [`guides/pitfalls.md`](memory/guides/pitfalls.md) |
| write a theory, a propagator or a heap formula | [`guides/custom-theory.md`](memory/guides/custom-theory.md), [`guides/cp-constraints.md`](memory/guides/cp-constraints.md), [`guides/graph-constraints.md`](memory/guides/graph-constraints.md), [`guides/fsm-constraints.md`](memory/guides/fsm-constraints.md), [`guides/heap.md`](memory/guides/heap.md) |
| use a specific theory | the guides for [transcendentals](memory/guides/transcendental.md), [sequences](memory/guides/sequences.md), [finite fields](memory/guides/finite-fields.md), [floating point](memory/guides/fp-hybrid.md), [quantifiers](memory/guides/quantifiers.md) |
| run the test corpora or a benchmark | [`guides/corpora.md`](memory/guides/corpora.md), [`guides/benchmarking.md`](memory/guides/benchmarking.md) |
| keep a baseline binary, or find a recorded run | [`guides/precompile-cache.md`](memory/guides/precompile-cache.md) |
| know why `cargo` waits, who holds a build slot, or how to free the disk the slots hold | [`guides/build-slots.md`](memory/guides/build-slots.md) |
| know which `NIXIE_*` variable does what today | [`guides/environment.md`](memory/guides/environment.md) (generated) |
| use the wasm package | [`guides/wasm/`](memory/guides/wasm/) |
| continue a piece of work | the newest handoff on its topic under [`handoffs/`](memory/handoffs/) |
| know what was tried and what it measured | [`studies/`](memory/studies/) – the index is the directory listing, newest last by name |
| know which upstream fixes were ported | [`studies/upstream-ports.md`](memory/studies/upstream-ports.md) |
