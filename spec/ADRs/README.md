# Architecture decision records

One file per decision, numbered, newest last. Each records the **context**
– the force that made a decision necessary – the **decision** as a set of
rules, and the **consequences**, including what it makes harder. A record
is normative ([`../README.md`](../README.md)): it states the rule the tree
shall follow and why, never the state of the tree at the time.

A decision is amended by a new record that names the one it supersedes,
never by rewriting history. A record carries its decision date, which is
part of the record, and nothing else that dates it: no issue numbers, no
commit hashes, no counts of what a change deleted or added.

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
| [0014](0014-documentation-split.md) | Documentation is a normative specification plus agent memory | 2026-11-28 |
| [0015](0015-dependency-policy.md) | Dependency policy: pure Rust, enforced by `deny.toml` | 2026-11-28 |
| [0016](0016-verdict-honesty.md) | An answer is proved or it is `unknown`; certified mode is fail-closed | 2026-11-28 |
| [0017](0017-logic-contract.md) | A declared logic is a contract, and engines route from capabilities | 2026-11-28 |
| [0018](0018-measurement-protocol.md) | Search changes are measured against a matched null at deterministic counters | 2026-11-28 |
| [0019](0019-test-inputs.md) | Test inputs come through one loader; a missing input fails loudly | 2026-11-28 |
| [0020](0020-member-builds-alone.md) | Every member builds alone, and the solver as a dependency is `std` + `nlsat` (amends 0009) | 2026-11-29 |
| [0021](0021-default-members-and-inheritance.md) | A default member is the library stack and its two front doors; every member inherits the workspace's `rust-version` (amends 0009) | 2026-11-29 |
| [0022](0022-dependencies-have-references.md) | A dependency has a reference, and a feature selects something (extends 0015) | 2026-11-29 |
| [0023](0023-dead-modules-are-deleted.md) | A module no product reaches is deleted, with its tests; the specification lists no surface the binding does not export (amends 0006, 0014) | 2026-11-29 |
| [0024](0024-panic-policy-and-unsafe-policy.md) | The shipped solver aborts on a panic; the servers unwind behind a request boundary; the `unsafe` policy is the tree's (amends 0013) | 2026-11-29 |
| [0025](0025-solver-state-is-the-solvers.md) | A solver's functional state is the solver's own, never the thread's | 2026-11-29 |
| [0026](0026-the-base-crate.md) | `nixie-base`: the base of the foundation is below the term language (narrows 0002, amends 0001) | 2026-11-29 |
| [0027](0027-the-model-pipeline-is-named-once.md) | The model pipeline is named once, and a stage has one module (extends 0006) | 2026-11-29 |
| [0028](0028-the-typed-configuration-is-the-interface.md) | A construction from a typed configuration reads no environment; the reads below it only shrink (amends 0007) | 2026-11-29 |
| [0029](0029-solver-fields-are-components.md) | A `Solver`'s fields are its components'; the count is a ratchet (supersedes in part 0012) | 2026-11-29 |
| [0030](0030-theory-passes-live-with-their-theory.md) | A theory's ground passes live with the theory; a `Solver`'s state is components by concern (extends 0006, 0029; amends 0028) | 2026-11-29 |
| [0031](0031-knobs-are-table-rows-traces-are-targets.md) | A knob is a row of a declared table carried by the configuration; a trace is a `tracing` target (amends 0028, 0007) | 2026-12-02 |
| [0032](0032-overflow-is-a-panic-in-every-build.md) | An integer that overflows is a panic in every build; the competition binaries alone opt out (extends 0024) | 2026-12-20 |
| [0033](0033-shared-build-slots.md) | A build leases a slot of a shared pool; tests run from an archive (extends 0009) | 2026-12-21 |

## Writing a record

1. **Title** the decision as the rule, in one line.
2. **Context** names the force: what made a decision necessary, what the
   alternatives cost. It may describe the situation at decision time; it
   carries no state of the tree.
3. **Decision** is written as rules (`is`, `shall`, numbered), so a system
   page can cite it as authority.
4. **Consequences** say what the decision makes harder as plainly as what
   it makes possible.
5. **Status** is the decision's (`accepted`, `superseded by NNNN`,
   `deprecated`), never the implementation's.
