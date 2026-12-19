> **Guide** – describes the tree as it is, not a requirement; see
> [`spec/`](../../../spec/README.md) for those. Observed against `1515a2af`
> with the Farkas gate of 2026-12-19 on top, with the `nixie` binary built
> with default features; a statement here may be stale by the time you read
> it – re-run the example.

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

**`unsat`**: the gate builds an independent Tseitin encoding of the
original assertion DAG and must produce an LRAT refutation that the
in-tree checker accepts against that exact clause prefix. The clause set
the refutation runs over is the skeleton plus whatever theory clauses the
gate has verified itself, and nothing else:

- **A skeleton that is contradictory on its own** (`P ∧ ¬P`) is refuted
  directly.
- **Recorded theory lemmas** join the set once a verifier accepts them:
  congruence closure for equalities over uninterpreted terms, and for
  linear (in)equalities over `Int` and `Real` a **Farkas certificate with
  its cuts** – `x > 1 ∧ x < 1` certifies, and so does an integer-only
  conflict such as `x = 2y+1 ∧ x = 2z` or `3x + 3y = 1`. The gate's own
  search (`nixie-solver/src/solver/certification/lia.rs`: substitution of
  the equalities, a cut from every row that admits one, Fourier–Motzkin
  elimination of the rest) proposes the multiples and the cuts, and
  `nixie_proof::farkas::verify` recomputes every row, rounding each cut's
  constant up to the next integer; a search that finds nothing, or the
  wrong thing, only declines. Strict bounds tighten over the integers and
  keep their strictness over the reals, so `(> r 1.0) ∧ (< r 1.0)` with
  `r Real` certifies too. An application of `Int` or `Real` sort (`(f x)`)
  is read as a variable.
- **Verified model blocking**: when no recorded lemma closes the refutation,
  each candidate model of the skeleton is handed to the same two verifiers
  with both polarities; an infeasible one yields a blocking clause that is
  valid by that verification (greedily minimised, each probe re-verified).
  The loop stops at 10 000 blocks.

What still answers `unknown`: a conflict whose cuts the search does not
find (it derives only the normalization of a single row, so the deep cuts a
tight lattice geometry needs – `tightrhombus` – stay out of reach), a
lemma mixing uninterpreted and arithmetic atoms (no Nelson–Oppen at the
gate), a nonlinear atom or `div`/`mod`/`ite` inside an arithmetic one, more
than five disequalities in one lemma, a conjunction whose elimination passes
4096 rows or 1024 rounds or derives more than 64 cuts, and the blocking
cap. `(get-info
:reason-unknown)` names the last two (`model-blocking iteration cap
exceeded`, or `independent checker found a theory-consistent model`).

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
  the model, and `nixie-proof/src/farkas.rs` is the smallest one: a
  `Problem` (constraints, and each variable's `Domain`), a `Certificate`
  (a fact and a positive multiplier per summand) and `verify`, with no
  budget and no search. A new arithmetic certificate shape (a
  Chvátal–Gomory cut for the parity cases, a simplex witness from the
  theory solver's own conflict) is a new producer for the same checker, or
  a sibling of it beside.
- A **model evaluator** extension: a `ModelValue` and the evaluator's arm
  for a new sort, exact and complete for the sort's operators.
- The Boolean kernel of the UNSAT gate (constants, variables, `not`,
  `and`, `or`, `xor`, `=>`, Boolean equality, `ite`) is deliberately small;
  extending it to theory lemmas requires independently checkable lemma
  certificates, not an LRAT over lemmas taken on trust.
