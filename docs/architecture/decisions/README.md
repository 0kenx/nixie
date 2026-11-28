# Decision log

One file per decision, numbered, newest last. Each records the **context**
(the force that made a decision necessary), the **decision**, and its
**consequences** – including what it makes harder – so the "why" that the
studies and handovers justify only in passing has one discoverable home.
Decisions are amended by a new record that names the one it supersedes,
never by rewriting history.

| # | Decision | Date |
|---|---|---|
| [0001](0001-nixie-time.md) | `nixie-time`: the clock behind one crate | 2026-10 (recorded 2026-11-28) |
| [0002](0002-sat-core-tactics.md) | The SAT core depends on `nixie-core`'s tactics | 2026-10 (recorded 2026-11-28) |
| [0003](0003-inprocessing-off.md) | Inprocessing is off by default | 2026-09-07 (recorded 2026-11-28) |
| [0004](0004-fork-policy.md) | The fork tracks OxiZ release by release | 2026-11-10 (recorded 2026-11-28) |
| [0005](0005-core-scope.md) | `nixie-core` holds only what has a caller | 2026-11-28 |
| [0006](0006-theory-seam.md) | One theory trait; combination lives in `TheoryManager` | 2026-11-28 |
| [0007](0007-env-snapshot-tracing.md) | The environment is read once; libraries write to no stream | 2026-11-28 |
| [0008](0008-lint-policy.md) | Lints: warnings on, opt-outs reasoned | 2026-11-28 |
| [0009](0009-workspace-shape.md) | Workspace shape: what a bare build pays for | 2026-11-28 |
| [0010](0010-wasm-features.md) | `nixie-wasm` has one feature | 2026-11-28 |
| [0011](0011-optimization-stack.md) | One optimization stack per input: MaxSAT in `nixie-opt`, OMT in `nixie-solver` | 2026-11-28 |
| [0012](0012-module-layout.md) | Module layout: one kind of code per file; parents hold types and construction | 2026-11-28 |
| [0013](0013-cli-features.md) | The CLI's other front ends are features; one DIMACS reader | 2026-11-28 |
