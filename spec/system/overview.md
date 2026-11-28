# System overview

**Scope.** What Nixie is, the forms it ships in, the contract every answer
obeys, and the words the other pages use.

## 1. Purpose

Nixie is a satisfiability-modulo-theories (SMT) solver written in pure
Rust. It decides whether a formula built from Boolean structure, arithmetic,
bit-vectors, arrays, strings, floating point, datatypes, sequences, sets,
finite fields and uninterpreted functions is satisfiable, and when it is it
produces a model; when it is not it can produce an unsat core or a proof.
Around that core sit a MaxSAT stack, a CHC/PDR model checker, a separation-
logic API, a WebAssembly binding and a TLA+ front end.

The constraints that shape every page of this specification:

- **Pure Rust.** No C, C++ or Fortran dependency, no FFI, no linked solver
  ([`engineering.md`](engineering.md) §4). Reference solvers are read as
  specifications and as sources of ported algorithms, never linked.
- **A detached fork.** Nixie descends from OxiZ and tracks it release by
  release as a capability migration; it merges nothing (ADR
  [0004](../ADRs/0004-fork-policy.md)). Architectural decisions are made
  here.
- **Honest answers.** An answer is one of `sat`, `unsat`, `unknown` (and the
  transcendental engine's `delta-sat`), and nothing is ever guessed (§3).
- **Determinism.** Given the same input, the same options and the same seed,
  a run produces the same verdict and the same search trajectory; wall-clock
  time is never an input to a decision ([`measurement.md`](measurement.md)).

## 2. Products

| Product | Entry point | Specification |
|---|---|---|
| The solver library | the `nixie` meta-crate and the crates below it | [`solver.md`](solver.md), [`smtlib.md`](smtlib.md) |
| The command-line solver | `nixie` (crate `nixie-cli`) | [`cli.md`](cli.md) |
| The WebAssembly package | `nixie-wasm` (`@0kenx/nixie`) | [`wasm.md`](wasm.md) |
| The TLA+ model checker | `nixie-tla` (crate `nixie-tla-check`) | [`tla.md`](tla.md) |
| The MaxSAT stack | `nixie-opt`, reached by `nixie --maxsat` | [`optimization.md`](optimization.md) |
| The CHC/PDR engine | `nixie-spacer` | [`model-checking.md`](model-checking.md) |
| The heap API | `nixie-heap` | [`extension-points.md`](extension-points.md) §6 |
| Competition and benchmark tooling | `nixie-smtcomp`, `bench/*` | [`tooling.md`](tooling.md) |

## 3. The verdict contract

Every solving entry point – the library's `Solver::check` and its
assumption-based and limited variants, the `Context` that executes SMT-LIB,
the CLI, the wasm binding, the TLA+ checker – answers through one contract:

1. **`sat` SHALL come with a model that satisfies every active assertion.**
   The model SHALL be checked against the original assertions before it is
   published; a model the solver cannot check is not published and the
   answer is `unknown`.
2. **`unsat` SHALL rest on a refutation**: a conflict under the search's
   theory lemmas, or a proof in the enabled format. A refutation by an
   incomplete procedure (an exhausted enumeration, a relaxation) is not a
   refutation and SHALL answer `unknown`.
3. **`unknown` is the answer whenever neither holds**: a resource limit was
   reached, a budget was exhausted, a fragment is outside a procedure's
   decidable class, a certificate failed. `unknown` is never promoted to
   `sat` or `unsat` by a heuristic.
4. **`delta-sat` is the transcendental engine's `sat`** and SHALL be printed
   under that name by every product ([`theories.md`](theories.md) §12). Its
   `unsat` is exact.
5. **A closed logic is a contract.** When `(set-logic L)` names a logic of
   the SMT-LIB catalog, a formula outside L's language SHALL be rejected
   with an error, and an unsupported logic name SHALL be rejected likewise;
   neither is solved in a wider language ([`solver.md`](solver.md) §2).
6. **Limits produce `unknown`, never a guess and never a hang.** Every
   budget in the system has a structural bound besides the clock, so the
   frozen wasm clock cannot turn a terminating search into a non-
   terminating one (ADR [0001](../ADRs/0001-nixie-time.md)).
7. **A theorem prover's `unknown` on a goal another solver decides is not a
   defect; a wrong `sat` or a wrong `unsat` is, at any sample size.**

Certified mode tightens 1 and 2 for callers who want the tightening
([`proof-and-certification.md`](proof-and-certification.md)): a candidate
verdict becomes observable only after an independent checker accepts its
certificate, and everything else becomes `unknown`.

## 4. What the solver consumes and produces

- **Input**: SMT-LIB 2 scripts ([`smtlib.md`](smtlib.md)), DIMACS CNF and
  QDIMACS through the one reader in `nixie_sat::dimacs`, WCNF for MaxSAT,
  TLA+ modules through the front end.
- **Output**: the SMT-LIB responses; models in SMT-LIB value syntax; unsat
  cores as the named assertions and failed assumptions; proofs in the
  enabled format; statistics; the reason for an `unknown`
  (`(get-info :reason-unknown)`).
- **Side effects**: none from a library crate. A library crate writes to no
  stream; diagnostics are `tracing` events and the binary picks the
  subscriber (ADR [0007](../ADRs/0007-env-snapshot-tracing.md)).

## 5. Terms

| Word | Meaning in this specification |
|---|---|
| term | a hash-consed node in a `TermManager`: a variable, a constant, an application, a binder, a let, an annotation |
| sort | a term's type; `Bool`, `Int`, `Real`, `(_ BitVec n)`, `Array`, `RoundingMode`, `String`, `Seq`, a finite-field sort, a datatype, an uninterpreted sort |
| theory | a solver for one sort family or function family, reached through `nixie_theories::Theory` |
| atom | a theory predicate or a Boolean term; the Boolean abstraction gives each a SAT variable |
| goal | the set of assertions a check is asked about |
| assertion stack | the assertions in force, with the `push`/`pop` scopes above the root |
| check | one call to the solver about the current goal; it produces a verdict and, on request, a model, a core or a proof |
| verdict | `sat`, `unsat`, `unknown`, `delta-sat` |
| model | an assignment of a value to every declared symbol under which every active assertion evaluates to true |
| unsat core | a subset of the named assertions and assumptions that is by itself unsatisfiable |
| proof | a derivation of the empty clause or the goal's negation in a checkable format |
| logic | an SMT-LIB logic name, or `ALL`, or none |
| capability | a feature a formula requires (arithmetic, bit-vectors, quantifiers, …), collected structurally from the formula |
| tactic | a transformation of a goal: `Tactic::apply` returns sub-goals, a verdict, or that it does not apply |
| preset | a named configuration of the SAT core or of the solver (`ConfigPreset`, the SMT presets) |
| gate | a check in `just verify` or `just lint` that fails on a rule violation; see [`verification.md`](verification.md) |

## 6. Versions and compatibility

- The workspace has one version, carried by every crate and by the npm
  package; the meta-crate's version is the product's.
- The library API is `0.x`: a breaking change is announced in the crate's
  README and the release notes, and never in a patch release.
- The SMT-LIB surface follows the SMT-LIB 2.7 standard; departures and
  extensions are listed in [`smtlib.md`](smtlib.md) and nowhere else.
