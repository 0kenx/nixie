# Upstream ports

Nixie is a detached fork of [OxiZ](https://github.com/cool-japan/oxiz). The
fork does not merge from upstream; it tracks upstream release by release as a
*capability migration*. Each OxiZ release is audited, the fixes and features
this solver lacks are ported one at a time behind this fork's own tests, and
each port is recorded here. This file is the record: the code does not carry
"(ported from upstream vX.Y.Z)" markers, so that `rg 'upstream v0' -t toml
-t rust` finds nothing and provenance has exactly one home.

Upstream's copyright stays in the source headers, `LICENSE` and
`THIRD_PARTY_NOTICES.md`. Package metadata (`repository`, `authors`, the
`@0kenx/nixie` npm scope) names this repository.

## Policy

- **Release by release, not commit by commit.** An absent upstream filename
  does not establish an absent feature: before a port, check whether the fork
  already has the capability under another shape.
- **The fork's tests gate every port.** A port that fails a fork test is
  adapted or not taken; the adaptation is noted below.
- **Correctness first, heuristics second.** A heuristic control upstream
  introduced without a SAT-only landing gate is not ported as a default (see
  the protocol correction in
  [`studies/2026-11-09-upstream-0.3.4-migration.md`](studies/2026-11-09-upstream-0.3.4-migration.md)).
- **When a port changes an architectural decision**, the decision log under
  [`architecture/decisions/`](architecture/decisions/) says so.

## Ports from upstream v0.3.3

Unless noted, the entries below arrived from `v0.3.3`.

### Parser and term language (`nixie-core`)

| Where | What |
|---|---|
| `smtlib/parser/mod.rs` | `DefineFunsRec(Vec<RecFunDecl>)`: `define-fun-rec` / `define-funs-rec` are one command variant. The defined name is registered as an ordinary declared function and the body is never expanded at call sites. |
| `smtlib/parser/sorts.rs` | `RoundingMode` is a first-class sort (`SortKind::RoundingMode`), `RegLan` a reserved name; `reject_unsupported_rounding_mode_position`. |
| `smtlib/parser/commands.rs` | `RoundingMode` is rejected in a function's argument and result positions (its closure axiom attaches only to a nullary declaration). |
| `smtlib/lexer.rs` | A character that can neither start nor continue a symbol is consumed instead of yielding a zero-width token forever; `lex_until_eof`. |
| `ast/term.rs` | `RoundingMode::ALL` in canonical SMT-LIB order. |
| `ast/manager/mod.rs` | `hash_term_key`: the interning key hash reproduces the previous `(TermKind, SortId)` key hash bit for bit. |
| `ast/manager/builder.rs` | `try_mk_bv_concat`, the checked form of `mk_bv_concat`. |
| `ast/manager/query/substitute.rs` | An ill-typed substitution declines to rebuild a `concat` and keeps the original term. |
| `model/factory.rs` | `RoundingMode` default value is the canonical `RNE`. |
| `traits/propagator.rs` | `::core::cmp::Reverse` so the module builds on `no_std`. |

### Context and solver (`nixie-solver`)

| Where | What |
|---|---|
| `Cargo.toml` | `nlsat` is split out of `std`: with it off the cell-decomposition dispatch compiles out and nonlinear atoms answer `unknown`. |
| `context.rs` | `mod rounding_mode`: a closure axiom per declared `RoundingMode` constant plus the pairwise distinctness of the five modes; a repeated `check-sat` threads assumptions through the recfun driver's rounds. |
| `context/recfun.rs` | The fuel-bounded `define-fun-rec` unfolding driver and its verdict contract (C1 saturation, C2 model re-computation, everything else `unknown` in finite time). Fork-adapted. |
| `context/model_fmt.rs` | Printing a `RoundingMode` value by its canonical name. |
| `solver/model_builder.rs` | `extract_rounding_mode_model`. |
| `solver/mod.rs` | `nl_algebraic_values`: the all-or-nothing `(get-model)` side-channel for algebraic witnesses, populated only by a real cell decomposition's `Sat`. The NIA-over-LP relaxation engine is `std`-gated, not `nlsat`-gated. |
| `solver/check_nlsat.rs` | The algebraic side-channel is cleared on entry to the only procedure that populates it; the exact-value channel; the publication gate (`adopt_nl_witness`, fork-adapted to `refuted_under`). |
| `solver/verdict_cache.rs` | The algebraic side-channel travels with the model, not the stack. |
| `solver/nla_relax.rs` | NIA-over-LP relaxation dispatch, outside the `nlsat` gate. |
| `solver/model_eval.rs` | `refuted_negated_equality`: the trail-polarity half of the numeric-disequality gate. |
| `solver/model_blocking.rs` | Bounded blocking of refuted candidate models (upstream issue #40). Fork adaptation: no wall-clock refinement ceiling; the round budget is the only bound. |
| `solver/trail.rs` | `NumericEqSplitPairAdded` is retracted on `pop` (found through the recfun port). |
| `solver/array_axioms.rs` | `row_same_guard`: the order-awareness guard for flat read-over-write encodings (found through upstream's `store_commutativity_without_distinctness_is_sat`). |
| `solver/check_array.rs` | `store_chains_concretely_equal` requires each chain's own index terms to be pairwise provably distinct. |
| `z3_compat_ext3.rs` | `RoundingMode` reports `Other`, not `Uninterpreted`. |

### Theories (`nixie-theories`, `nixie-nlsat`)

| Where | What |
|---|---|
| `nixie-theories/Cargo.toml` | The `nlsat` feature, on by default. |
| `nixie-theories/src/recfun.rs` | `RecFunSolver`: the registry half of the recfun work; the insertion-ordered application trail that makes `pop`'s retraction exact. |
| `nixie-theories/src/lib.rs` | `nl_eval` (exact re-verification of a nonlinear witness) and `nl_witness`. |
| `nixie-theories/src/nl_dispatch.rs` | The nonlinear dispatch result types, kept outside the `nlsat` gate. |
| `nixie-theories/src/nlsat.rs` | All-or-nothing rational model maps; `algebraic_witness_from_real_translator`; `root_obj_coefficients`. |
| `nixie-theories/src/arithmetic/mod.rs` | `nla`, NIA-over-LP, `std`-gated because its witness re-verification is. |
| `nixie-theories/src/arithmetic/lia/branching.rs` | Root cutting planes (GMI cuts) asserted before any branch-and-bound `push`. |
| `nixie-nlsat/src/solver/mod.rs` | The `arith_witnesses` ledger (`resample::WitnessLedger`); committing an algebraic witness point exactly as the rational arm commits its value. |
| `nixie-nlsat/src/solver/decide.rs` | `AlgebraicValue { point: CadPoint }`; an exhausted cell decomposition on a pure case is a proof of emptiness. |
| `nixie-nlsat/src/solver/resample.rs` | Fork note: the ledger has upstream's shape; the fork's resampler drives only part of the surface so far. |

### SAT core (`nixie-sat`)

| Where | What |
|---|---|
| `src/clause.rs` | `>`, not `>=`, in the equal-length subsumption primitive. |
| `src/trail.rs` | `reset_propagation_head` and why rewinding is always safe. |
| `src/solver/learn.rs` | Rewinding the propagation head after in-place strengthening and after in-process probe passes. |
| `src/solver/propagate.rs` | No lazy hyper-binary resolution on a binary reason. |
| `src/config_presets.rs` | The history of the inprocessing note (a soundness defect inherited from upstream v0.3.2, since closed in the fork). |

### Meta-crate, wasm, benchmarks

| Where | What |
|---|---|
| `nixie/Cargo.toml` | `nlsat` joins the meta-crate's defaults. |
| `nixie-wasm/Cargo.toml` | The `nlsat` bundle-size measurement (194,260 raw / 68,268 gzip on a comparably shaped shim), recorded where the feature is declared. |
| `bench/regression/src/main.rs` | `--history-dir` is resolved against the current working directory first. |

## Ports from upstream 0.3.4

The 0.3.4 migration is recorded slice by slice in
[`studies/2026-11-09-upstream-0.3.4-migration.md`](studies/2026-11-09-upstream-0.3.4-migration.md)
and its protocol audit. Items in the tree that name 0.3.4 directly:

| Where | What |
|---|---|
| `nixie-solver/src/solver/array_completion_certify.rs` | Read-only reference for the bounded array-model completion certificates. |
| `nixie-solver/tests/upstream034_model_publication.rs` | Public model regressions from the 0.3.4 publication migration. |
| `nixie-opt/tests/sls_totalizer_pinning.rs` | Seeded SLS and totalizer encoding trajectories pinned to 0.3.4, with the four infeasible upstream snapshots corrected. |
