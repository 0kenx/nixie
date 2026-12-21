# Verification

**Scope.** How conformance to the other pages is checked, and the bar every
contribution shall clear before it lands. There is no continuous
integration configuration: the merge gate is run locally, before a landing.

## 1. The bar

A contribution lands on `main` only after:

1. `just verify` is green: build, clippy with warnings denied, `rustfmt`
   check, `cargo doc`, the gates (§3), the `no_std` configuration and
   both shipped wasm profiles (§4).
2. `just test` is green: every test of every crate, with every feature on
   (`--workspace --all-features --lib --bins --tests`, built into a
   nextest archive and run from it, so the build's slot is free while the
   tests run: [`engineering.md`](engineering.md) §1.8).
3. `just test-doc` is green: the doc-tests, which include the extension
   recipes of [`extension-points.md`](extension-points.md).
4. A change to a solving path – the SAT core, a theory, the combination,
   the preprocessing, a default – also clears the landing gate of
   [`measurement.md`](measurement.md) §2: the perf gate, and a fresh
   differential against the reference solver with zero verdict
   disagreements at the landing commit.
5. `just lint` is green when only documentation changed: `cargo deny check
   bans` and the gates.

## 2. Soundness rules

1. **A wrong answer is a bug at n = 1.** No statistics are required to
   condemn a wrong `sat` or a wrong `unsat`; a heuristic that wins on
   average and answers wrongly once is reverted, not tuned.
2. **Every soundness fix lands with its regression test**, and the test
   fails on the tree without the fix. The test is named for what it pins
   (the goal, the path) and lives in the crate of the fix.
   Its name joins the row of the invariant it holds in the
   [`soundness-ledger.md`](soundness-ledger.md), and a wrong answer joins
   the record that page cites; `just ledger-gate` holds both to the tree.
7. **A check that is compiled out is accounted for.**  A check whose
   failure would be a wrong verdict is an `assert!`; a `debug_assert!` – and
   the code behind `#[cfg(debug_assertions)]` – stays only with a row in the
   [`agent/memory/debug-only-ledger.md`](../../agent/memory/debug-only-ledger.md)
   saying what the worst outcome in a release build is and what catches it.
   `just debug-only-gate` fails on a place without a row, on a count that
   moved and on a stale row.  And a release build answers as the debug build
   does: `bench/differential/two_build.py` runs the parity corpus and the
   soundness pins through both binaries and is red on any verdict that
   differs (§6.4).
8. **Every recursion is seen and bounded or excused in writing.**  A walker
   that recurses on its input goes as deep as the input, and a stack that
   runs out ends the process – `abort`, not a panic, and never `unknown`
   ([`solver.md`](solver.md) §3: a check ends in finite time on every
   budget).  The remedy is ordered: make it a loop over a work list; else
   check the stack budget ([`nixie_base::stack`](../../nixie-base/src/stack.rs))
   as the first statement and, when it is refused, return a stand-in that
   claims less – never a conflict, a model or a verdict – before memoising
   anything, so that the walk unwinds; the operation's top level then finds
   the budget exhausted and answers `unknown` with the reason `stack budget
   exhausted` (`Solver::check`, which stays there until `reset`; a
   library's public entry points answer with their own error).  A member of
   a cycle is covered when every path back to it passes such a check: a
   closure by the function that creates it.  What remains without a check
   has a line in
   [`scripts/recursion_allowed.txt`](../../scripts/recursion_allowed.txt)
   saying why: its depth is a logarithm of the size or a small constant;
   or a depth cap holds it that is small enough to bound the stack on every
   stack the solver runs on, the line naming the cap and its value.  A cap
   that bounds only work is no excuse – the SMT-LIB parser's 2^16 levels is
   one: a 5,000-level bit-vector adder chain is within it and overflowed a
   2 MiB stack before the budget.
   `just recursion-gate` reads the MIR of the unoptimized build of every
   library crate (nothing is inlined away there), takes each crate's call
   graph and fails on a recursion without a line, on a stale line and on a
   `budget` line whose function neither checks the budget nor is covered
   by a check.  A call through a trait
   object or a function pointer is not in the graph; the audit prints how
   many such sites there are, so the blind spot is counted.
3. **A test that cannot run its input never reports success**
   ([`tooling.md`](tooling.md) §4.3): the soundness pins that read the
   external corpora fail loudly without them, and the two pins whose
   inputs are in no corpus on any machine are tracked, compressed.
4. **Exhaustion never fabricates.** A budget's end is `unknown`; a fallback
   path returns the trusted path's answer or `unknown`; no procedure
   produces a model, a conflict or a consequence it has not checked
   (`overview.md` §3).
5. **Models and cores are checked before they are published**
   ([`solver.md`](solver.md) §6, §8); **a differential's `unknown` is never
   a match** ([`tooling.md`](tooling.md) §2.3).
6. **Every one of the configurations of §4 stays green**: a change that
   compiles on the host and not on `wasm32-unknown-unknown` or without
   `std` is not landed.

## 3. Gates

A gate is a recipe that fails on a rule violation. Each names its rule.

| Gate | Recipe | Fails when | Rule |
|---|---|---|---|
| clock | `just clock-gate` | a `std::time::Instant`/`SystemTime`/`UNIX_EPOCH` read, or a `use std::time` naming one, appears in a crate compiled into the wasm build, in a library crate's tests and examples, or in the two tooling crates that hold themselves to the rule | [`foundations.md`](foundations.md) §1.1 |
| environment | `just env-gate` | a `std::env::var`, `env::var_os`, `nixie_core::env::var` or `getenv` appears in a library crate outside the snapshot (tests excluded), or the generated registry is stale | [`configuration.md`](configuration.md) §4 |
| documentation | `just doc-gate` | the generated crate section of `spec/system/architecture.md` is stale: a member lacks a group, or a manifest changed | [`architecture.md`](architecture.md) §3 |
| lints | `just lint` (`clippy -D warnings`, `--force-warn` on `expect_used` and `panic`) | any warning in any crate; an `expect`/`panic!` without a message; an opt-out without a reason | [`engineering.md`](engineering.md) §3 |
| dead code | `just verify`'s `cargo check` with `-W dead_code …` | an item nothing calls, an unused binding | [`engineering.md`](engineering.md) §3 |
| formatting | `just fmt-check` | a file `rustfmt` would change | [`engineering.md`](engineering.md) §6 |
| dependencies | `cargo deny check` (in `just lint` and `just audit`) | a banned crate, a licence outside the allow-list, a wildcard path, a non-registry source | [`engineering.md`](engineering.md) §4.1 |
| `Solver` fields | `just fields-gate` | a `Solver` struct's field count or `pub(super)` count rises above the recorded ceiling, or a component in `solver::state` exceeds 40 fields | [`engineering.md`](engineering.md) §2.5 |
| configuration | `just config-gate` | a library crate's environment reads outside a knob table's `from_env` rise above the recorded per-crate ceiling (zero today) | [`configuration.md`](configuration.md) §4.7 |
| citations | `just cite-gate` | the number of distinct studies and handoffs production code cites rises above the recorded ceiling | [`engineering.md`](engineering.md) §8.4 |
| thread state | `just state-gate` | a `thread_local!` or interior-mutable `static` in a library crate without a `// stateless:` reason | [`engineering.md`](engineering.md) §3.7, [`solver.md`](solver.md) §4.5 |
| `unsafe` opt-outs | `just unsafe-gate` | an `unsafe_code` opt-out without a `reason`, or in a file outside the audited list of `scripts/unsafe_optouts.py` | [`engineering.md`](engineering.md) §3.6 |
| overflow | `just overflow-gate` | rustc builds a profile that ships without `overflow_checks`, or builds `competition` with it | [`engineering.md`](engineering.md) §1.4 (ADR [0032](../ADRs/0032-overflow-is-a-panic-in-every-build.md)) |
| soundness ledger | `just ledger-gate` | an invariant or a census row names no test, a named test is not a function in the tree, or a census row's study is missing | [`soundness-ledger.md`](soundness-ledger.md) §2 |
| debug-only checks | `just debug-only-gate` | a `debug_assert!` or `cfg(debug_assertions)` site in a library crate's production code with no row in the debug-only ledger, a row whose count moved, a stale row or a row with no class | [`verification.md`](verification.md) §2.7 |
| recursion | `just recursion-gate` | a function on a cycle of a library crate's call graph with no line in `scripts/recursion_allowed.txt`, a line that excuses nothing, or a `budget` line whose function calls no budget | [`verification.md`](verification.md) §2.8 |
| unused dependencies | `cargo machete` in `just lint`; the edge count in `just doc-gate` | a third-party dependency no source of the member names; a workspace edge no production file of the dependent names | [`engineering.md`](engineering.md) §4.4 |
| public API | `just audit-pub` | the number of public items no other crate names rises above the recorded ceiling | [`engineering.md`](engineering.md) §3.4 |
| manifests | `just manifest-gate` | a member does not inherit `rust-version`, `version` or `edition` from `[workspace.package]` | [`engineering.md`](engineering.md) §1.5 |
| members | `just member-check` | a member fails to build alone (`cargo check -p <member>`), or a direct consumer of `nixie-solver` resolves it without `std` and `nlsat` and is not a `no_std` root | [`engineering.md`](engineering.md) §1.7 |

A gate is added with the rule it enforces, in the same commit, and its
message names the rule's page.

## 4. Configurations

| Configuration | Command | Proves |
|---|---|---|
| hosted, every feature | `just verify` | the product and every tooling crate build and lint |
| `no_std` | `RUSTFLAGS=-Dwarnings cargo check -p nixie --no-default-features`; `cargo run -p nixie-nostd-smoke` | the solver builds without `std` and answers a goal |
| wasm, `nlsat` on and off | `cargo check -p nixie-wasm --target wasm32-unknown-unknown [--no-default-features]` | the shipped profiles compile on the frozen clock |
| TLA+ front end | `cargo build -p nixie-tla-check` | `nixie-tla` builds on request |
| every member alone | `just member-check` | each package resolves and compiles on its own, with the solver features its manifest asks for |

## 5. Test corpora

1. The external corpora (SMT-LIB, the SAT competitions) are gitignored and
   fetched out of band; the guide `agent/memory/guides/corpora.md` is the
   one page that says how, and what a fresh clone can run without them.
2. A test that needs one goes through the loader and follows §2.3.
3. A new soundness pin on a corpus instance names the instance by content
   (its hash) as well as by path, so a re-fetch that renames does not
   silently skip it.

## 6. Fuzzing and differential

1. `just fuzz-smoke` before a landing that touches the parser, the term
   builder or a theory's assertion path; a finding becomes a regression
   test before the fix lands (§2.2).
2. The Z3 differential suite (`just parity`) is the standing check of the
   whole solver against a reference; a landing that touches solving runs
   it, and its report states per-logic results under the honest comparator.
3. A reference solver's disagreement with Nixie on a goal is a finding
   until the goal is decided by hand; the decision is recorded with the
   test that pins it.
4. **The two-build differential** (`bench/differential/two_build.py`) is
   run before a landing that changes what a debug build checks or what a
   release one runs: every instance of the parity corpus and every soundness
   pin through the debug and the release binary, red on any verdict that
   differs, on a debug binary that panics and on one build deciding where
   the other answers `unknown`.  Its controls are run with it
   (`--self-test`, `--control`): a planted debug-only verdict change must go
   red.
