# Handoff – the explicit search on several threads, the liveness search behind it, and three defects of the front end

> **Handoff** – 2026-12-19, the session behind the follow-up to #238, from
> `perf/tla-explicit-threads` (a branch off `2eb81dba`, the head of the
> #238 branch `feat/tla-explicit-fast`, then rebased onto `main` after
> #238 and #245 merged), twelve commits. Builds #242's
> design. Found on the way, in the order of their importance: a
> configuration's replacement of a definition did not reach the model's
> own uses of it (the mutants checked the unmutated model); a recursive
> operator read through an extending module was inlined; fairness behind a
> constant written as a disjunction was refused; the liveness search's
> quadratic; the lowerer's budget and depth.

## Read first

- The study: `agent/memory/studies/2026-12-19-explicit-threads.md`.
- The contract: `spec/system/tla.md` §4.18 (the threads).
- The design: #242; what it said blocked the threads, and what was built.

## What landed

- `nixie-tla/src/value.rs`, `kera.rs`, `memo.rs`, `eval.rs`: a `Value` is
  shared through `Arc`, a `Name` is interned in the process (64 shards),
  and a `const` asserts `Value: Send + Sync`.
- `nixie-tla-check/src/explicit/search.rs` (new): the layer-synchronous
  search, the merge, the fairness facts read as the states are expanded.
- `nixie-tla-check/src/explicit.rs`: `Spec<'a>` keeps what it was lowered
  from; `Options::workers` and `Options::small_layer`; the graph phase
  apart (`graph_phase`); `Stats::shared_layers`; `NIXIE_TLA_DEBUG_FACTS`.
  The engine runs wherever no reduction applies, except with #245's gate
  (`--induct`) in force and a table asked for; there the loop stays, since
  the gate may switch the reduction on and replay. In the engine the gate
  is read before a layer (`search::layers`), and the layers carry
  `skipped`, the invariants the solver proved.
- `nixie-tla-check/src/bmc/prove.rs`: the liveness search's passes made
  proportional (`components_of`, `Scratch`, `entered`, `prefix_len_of`,
  the mark for `comp.contains`, the adjacency in two arrays); `Facts:
  PartialEq + Eq` for the audit.
- `nixie-tla-check/src/bmc.rs`: `Times` is the crate's, for the laps.
- `nixie-tla-check/src/bin/nixie-tla.rs`: `--workers=N`.
- `nixie-tla/src/lower.rs`, `lower/scope.rs`: `replace_definition` lands
  in the defining module's table too (`Lowerer::root`); the step budget is
  a million, the inlining depth 1,024.
- `nixie-tla/src/lower.rs`, `lower/frames.rs`, `lower/modules.rs`: an
  instance context is marked when it is a module read in its own scope
  (`InstanceCtx::identity`); under it a recursive operator is a call
  (`call_through`), its body lowered once under the defining module's
  context (`recursive_definitions`, `instance_substitutions`,
  `push_instance_context`).
- `nixie-tla-syntax/src/behavior.rs`, `nixie-tla-check/src/fairness.rs`:
  `c \/ F` with `c` a formula of the constants is `~c => F`
  (`constant_formula`, `fairness_only`, `decompose`).
- `spec/system/tla.md`: §4.17 (the threads); §3.4, §3.6, §3.7 (the three).
- Tests: 10 in `tests/threads.rs` (registered in `tests/main.rs`); 3 in
  `tests/explicit.rs` (`run_loaded`, `loaded`: a model and its checks);
  1 in `nixie-tla-syntax/tests/behavior.rs`; 2 in
  `nixie-tla/tests/lower.rs`; 1 in `kera.rs`; `tests/reduce.rs` lowers
  inside `with_spec`, the terms borrowing what they were lowered from.

## The gate

On the tree as it stands: `cargo nextest run -p nixie-tla -p nixie-tla-check
-p nixie-tla-syntax --all-features --lib --bins --tests` – 1,014 passed, 1
skipped (the three TLA crates; none is in the `no_std` or wasm
configurations); their doc tests; `cargo doc --no-deps` with warnings
denied. `cargo clippy` on the three with the workspace flags;
`cargo fmt --all -- --check`; the script gates `clock-gate`, `env-gate`,
`unsafe-gate`, `state-gate`, `cite-gate`, `config-gate`, `fields-gate`,
`dead-state-gate`, `manifest-gate`, `doc-gate`, `audit-pub`.

**Not run**: `just verify` and `just test` over the workspace,
`member-check` (every member alone), `just test-doc`, `just fuzz-smoke`.
The machine was at a load average above 40 throughout.

## What is left

1. **A quiet machine.** Every wall-clock number in the study was taken
   under a load of 40 to 60; the heavy cells should be timed again, TLC
   and nixie interleaved on the same cores.
2. **The corpus passes with the fixes** were still running at the end of
   the session: the eight-thread pass (the table), the one-thread pass in
   shards (the reference the eight-thread outputs are held to), and the
   mutants on one thread (the oracle: each must fail what its first line
   names). At the time of writing: 163 cells at eight threads (158 of
   them identical on one thread, no difference), 312 of the first 314
   mutants as expected, the two others fixed in the branch. The passes ran
   on the build before the rebase onto `main`; the rebase changes no
   default run. The runner, the snapshot and the logs are under `/tmp/nixie-threads/` and go with the machine; the
   runner is `corpus_run.py` (`--tool tlc|nixie --workers N --shard k/n
   --mutants`), the comparison `corpus_compare.py`. A process killed with
   `rc -9` was out of memory on a machine other work held two-thirds of:
   run the cell alone.
3. The buffers the liveness fixpoint allocates per round.
4. The reduction on several threads (#242 left it on one).
5. **The composition's nine cells** (TLC checks them): a property through
   a named instance whose body is a specification written as a property.
   It needs the temporal walk through an instance's substitution, and
   `Init` in a property binding the first state alone, where the engine's
   `[]P` conjuncts bind every state.
6. **The cost of a model with dozens of actions** (260 µs per generated
   state against TLC's 28): unprofiled; its largest configuration does not
   finish in 900 s.
7. **TLC's own conventions**, for whoever compares next: with 8 workers it
   reports a depth one or two above the graph's (with 1 worker, nixie's);
   and it counts more states generated than nixie's enumeration does on
   some models, the distinct states equal – the #238 binary's number too.
8. Whether `--workers` should default to the machine's cores, as TLC's
   `-workers auto` does. It defaults to one: a run is reproducible and
   `measurement.md` §2 is kept without argument.

## How to run it

```sh
cargo build --profile perf -p nixie-tla-check
NIXIE_TLA_LIB=<the models a composition instances> target/perf/nixie-tla check \
  --engine=explicit --workers=8 --config=Spec.cfg Spec.tla
```

The outcome line says how many layers of the search were shared. With
`NIXIE_TLA_TIMES=1` each phase's time is on stderr, the graph's search
with its SCC passes; with `NIXIE_TLA_DEBUG_FACTS=1` the threads' fairness
facts are checked against a pass over the graph.

## What the session left

- The worktree `/media/data/proj/nixie-threads` and the branch; nothing
  under `precompile/`.
- Nothing committed to the main checkout: its own uncommitted work (the
  Farkas certificates) was left as it was found.
