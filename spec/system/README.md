# System specifications

Each page is normative ([`../README.md`](../README.md)): it states what
the system shall do and how a contribution shall be made, never what the
tree currently does. Pages are grouped by the layer they specify.

## The system

| Page | Specifies |
|---|---|
| [`overview.md`](overview.md) | purpose, products, the verdict contract every answer obeys, terms |
| [`architecture.md`](architecture.md) | the crates, their responsibilities, which may depend on which, the path of a goal, the build configurations, the extension seams |

## The library stack, bottom up

| Page | Crate(s) |
|---|---|
| [`foundations.md`](foundations.md) | `nixie-time`, `nixie-math`, `nixie-base` |
| [`term-language.md`](term-language.md) | `nixie-core`: sorts, terms, parser, printer, rewriting, tactics, e-matching, quantifier elimination, models |
| [`sat-core.md`](sat-core.md) | `nixie-sat` |
| [`theories.md`](theories.md) | `nixie-theories`, `nixie-nlsat`: every theory's semantics and obligations |
| [`solver.md`](solver.md) | `nixie-solver`: the CDCL(T) loop, the logic contract, combination, models, scopes, quantifiers, cores, limits, the `Context` |
| [`smtlib.md`](smtlib.md) | the SMT-LIB surface: commands, options, logics, responses, departures from the standard |
| [`optimization.md`](optimization.md) | `nixie-opt` (MaxSAT), the `Optimizer` (OMT) |
| [`proof-and-certification.md`](proof-and-certification.md) | `nixie-proof`, certified mode |
| [`extension-points.md`](extension-points.md) | the `Theory` and `Tactic` traits, the explained user propagator and its clients, the heap API, a proof format, an SMT-LIB command |
| [`model-checking.md`](model-checking.md) | `nixie-spacer` |

## The products

| Page | Product |
|---|---|
| [`cli.md`](cli.md) | the `nixie` binary |
| [`wasm.md`](wasm.md) | the WebAssembly package |
| [`tla.md`](tla.md) | the TLA+ front end and `nixie-tla` |
| [`tooling.md`](tooling.md) | `nixie-ml`, `nixie-smtcomp`, `nixie-testcorpus`, `nixie-nostd-smoke`, the bench harnesses, fuzzing, scripts |

## How work is done

| Page | Specifies |
|---|---|
| [`configuration.md`](configuration.md) | the typed configuration, the presets, the environment snapshot and the registry of its variables |
| [`verification.md`](verification.md) | the bar every contribution clears, the soundness rules, the gates, the configurations, the corpora |
| [`soundness-ledger.md`](soundness-ledger.md) | the invariants a verdict rests on, each with the tests that hold it, and the gate that keeps the names current |
| [`measurement.md`](measurement.md) | how a search change is measured, claimed and landed |
| [`engineering.md`](engineering.md) | workspace, module layout, lints, dependencies, conventions, landing, the documentation itself |
