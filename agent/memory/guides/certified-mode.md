> **Guide** – describes the tree as it is, not a requirement; see
> [`spec/`](../../../spec/README.md) for those. Observed against `a0997bc6`
> (2026-11-28) with the `nixie` binary built with default features; a
> statement here may be stale by the time you read it – re-run the example.

# Certified mode: what the gate accepts today

The policy is specified in
[`spec/system/proof-and-certification.md`](../../../spec/system/proof-and-certification.md)
§4; this page records which certificates the tree produces, and what to do
when a verdict becomes `unknown`.

## Turning it on

```sh
nixie --certified-mode problem.smt2      # the embedding policy: the input cannot weaken it
```

```smt2
(set-option :certified-mode true)        # reversible by the script
```

```rust
use nixie::solver::SolverConfig;
let config = SolverConfig::certified();  // the typed form
```

`Context::require_certified_mode()` is what the CLI uses: neither
`set-option` nor `reset` turns it off.

## What is accepted

**`sat`**: the model is the certificate. The checker evaluates every
original active assertion under the concrete assignment with an explicit
stack and exact arithmetic – integers and rationals exactly, bit-vectors
in arbitrary precision at their width, finite-field arithmetic in exact
modular arithmetic. An assertion with an operator outside the evaluator's
coverage (a value it cannot evaluate) makes the result `unknown`.

**`unsat`**: only when the propositional skeleton of the assertions is
contradictory: an independent Tseitin encoder translates the original
assertion DAG, a fresh SAT solver with in-processing off refutes it while
a tracer records the original clauses and the LRAT steps, and the in-tree
LRAT checker verifies the transcript against that clause prefix. A
contradiction that needs a theory – `x > 1 ∧ x < 1` – is *not* certified
today and answers `unknown`.

**Finite fields**: a field refutation with a first-class certificate is
accepted – ideal-membership cofactors (`Σ cᵢ fᵢ = 1`, re-encoded and
re-multiplied by the gate) or a pigeonhole count; a refutation without one
(exhaustive enumeration, branch exhaustion) is `unknown`. Binary extension
fields have no exported arithmetic certificate, so their arithmetic
refutations are `unknown` in certified mode.

## When a verdict becomes `unknown`

```smt2
(set-option :certified-mode true)
(check-sat)
(get-info :reason-unknown)      ; names the certification failure
```

`Solver::certification_failure()` and `Context::certification_failure()`
return the same reason as a string. The cached model and unsat core are
cleared on a declined candidate; a `get-model` afterwards reports none.

## Extending the gate

- A **theory certificate** for a new theory: a checker that re-derives the
  refutation from the certificate and the original terms, independent of
  the search – the finite-field `FfCertificate` and its replay verifier is
  the model.
- A **model evaluator** extension: a `ModelValue` and the evaluator's arm
  for a new sort, exact and complete for the sort's operators.
- The Boolean kernel of the UNSAT gate (constants, variables, `not`,
  `and`, `or`, `xor`, `=>`, Boolean equality, `ite`) is deliberately small;
  extending it to theory lemmas requires independently checkable lemma
  certificates, not an LRAT over lemmas taken on trust.
