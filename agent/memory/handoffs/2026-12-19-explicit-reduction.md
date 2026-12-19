# Handoff – the explicit-state engine's reduction, the invariant memo and a frame soundness fix

> **Handoff** – 2026-12-19, the session behind #237, landed from
> `perf/tla-explicit-reduction` (a branch off `75fd4632`, the merge of
> #227). Tracking issue #234; designs #228–#233; soundness #236.

## Read first

- The study: `agent/memory/studies/2026-12-19-explicit-engine-reduction.md`.
- The contract: `spec/system/tla.md` §4.15 (the reduction) and §4.16 (the
  memo).

## What landed

- `nixie-tla-check/src/explicit/actions.rs` (new): the action table –
  `Next` split into leaf actions, each instantiated per member of its bound
  set (over a set-valued variable's frame when the set is one, with the
  membership as a guard), each with its footprint; the independence matrix;
  visibility under the checked predicates.
- `nixie-tla-check/src/explicit/successors.rs`: `Gen::enabled`, the
  enumeration's own walk stopped at the first branch.
- `nixie-tla-check/src/explicit.rs`: `--reduce` (ample sets on independence,
  the cycle condition by replay, the audit, the per-state frame check) and
  the memo of the state invariants; `Stats` carries the counters.
- `nixie-tla-check/src/frames.rs`: a universe still growing at the round
  cap frames nothing (#236).
- `nixie-tla-check/src/bin/nixie-tla.rs`: `--reduce[=audit]`; the outcome
  lines.
- Tests: 21 in `actions.rs`; 17 in `tests/reduce.rs`; 3 in
  `tests/frames.rs` (two new, one rewritten: it pinned the defect as a
  feature).

## The gate #237 cleared

A lightweight gate, scoped to what the change can reach: only the three TLA
crates depend on the TLA crates, and none of the three is in the `no_std`
or wasm configurations. Everything in `just verify` and `just test` that
applies to them, on the tree that was merged:

- `cargo build -p nixie-tla -p nixie-tla-check -p nixie-tla-syntax
  --all-features`.
- `cargo clippy` on the same three, `--all-targets --all-features`, with
  the workspace flags (`-D warnings --force-warn clippy::expect_used
  --force-warn clippy::panic`).
- `RUSTFLAGS="-W dead_code -W unused_variables -W unused_imports -W
  unused_mut -W unreachable_code" cargo check` on the same three.
- `cargo fmt --all -- --check`; `cargo doc --no-deps --all-features` on the
  three, warnings denied.
- The `just` script gates: `clock-gate`, `env-gate`, `doc-gate`,
  `manifest-gate`, `unsafe-gate`, `state-gate`, `cite-gate`,
  `config-gate`, `fields-gate`, `dead-state-gate`, `audit-pub`.
- `cargo nextest run -p nixie-tla -p nixie-tla-check -p nixie-tla-syntax
  --all-features --lib --bins --tests`, and the doc tests of the three.
- Each TLA member checked on its own (`member-check`'s rule for them).

**Not run**: `just verify` and `just test` over the whole workspace, and
`just fuzz-smoke`. The change touches no solving path (no SAT, theory or
encoding default), so the perf gate of `measurement.md` §2 does not apply;
the next full `just verify` on a quiet machine covers the rest.

## What is left

1. **#230** (SMT-certified commutativity): designed, not built. The study's
   verdict is that visibility, not independence, is the limit on the corpus.
   Build it only with a cell where an invariant leaves room and the
   footprints do not.
2. **#233** (the existential shortcut): not built; low prevalence.
3. **SMT preservation** (the second half of #231): not built; a small
   ceiling and a narrow coverage. Decide whether to close as not planned.
4. **#232**: close with the assessment once #231 is settled.
5. **The default**: `--reduce` is opt-in and should stay so until the audit
   has run over the private corpus of #227; a cell with a reduced search
   that the audit passes is what the default flip would rest on
   (`measurement.md` §6.8).

## How to run it

```sh
cargo build --profile perf -p nixie-tla-check
NIXIE_TLA_LIB=<community modules> target/perf/nixie-tla check --engine=explicit \
  --reduce=audit --config=Spec.cfg Spec.tla
```

The outcome line says how many states were expanded through an ample set,
how many actions were left to another state, in how many passes, and – when
the reduction did not apply – why. A second line says how many invariant
evaluations were made and kept.

## What the session left

- Nothing: the worktree `/media/data/proj/nixie-explicit-smt` and the
  branch were removed when #237 landed. The worktree had been removed once
  during the session, by another session's cleanup, which committed the
  work in it first; it was recreated from that commit. Commit before
  stepping away from a worktree on this machine.
- Nothing under `precompile/`; the measurement inputs are the public
  corpus.
