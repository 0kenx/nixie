# Proofs and certified mode

**Scope.** What a proof is in Nixie, the formats, who checks it, and the
fail-closed gate a caller can put in front of every verdict.

## 1. What a proof is

1. A **SAT proof** shows that a clause set – the input clauses plus the
   clauses the solver learned – is unsatisfiable: DRAT (clause additions
   with RUP hints, deletions) or LRAT (the hints made explicit as chains of
   earlier clauses). The SAT core streams it ([`sat-core.md`](sat-core.md)
   §4).
2. An **SMT proof** shows that the goal's negation is unsatisfiable under
   the theory lemmas the search used: every theory lemma appears as a step
   with its justification, and the SAT refutation of the lemma set closes
   the derivation. A proof that treats a theory lemma as an input clause
   proves only the lemma set's unsatisfiability, not the goal's.
3. A **theory certificate** shows one theory lemma or one theory answer
   independently of the search: a Farkas combination for an arithmetic
   conflict, an ideal-membership cofactor set for a finite-field refutation,
   a model for a `sat`. Certificates are what let a checker smaller than
   the solver accept an answer.
4. **Craig interpolants** are produced from a proof of an unsatisfiable
   conjunction `A ∧ B` by the labelled algorithms (McMillan, Pudlák, Huang),
   with theory support; an interpolant `I` satisfies `A ⇒ I` and `I ∧ B`
   unsat, over the shared symbols.

## 2. `nixie-proof`

1. **Formats.** `ProofFormat` names the theorem-prover exports (`Coq`,
   `Lean3`, `Lean4`, `Isabelle`), each with its file extension; the export
   is a free function per format (`export_to_coq`, `export_to_lean`,
   `export_to_lean3`, `export_to_isabelle`, and their enhanced variants).
   A new format is a new variant and a new `export_to_*` function; there is
   no formatter trait ([`extension-points.md`](extension-points.md) §7).
2. **SAT-side formats** are DRAT (text and binary: `drat`), LRAT with its
   checker (`lrat_check`), and the Alethe and LFSC formats with their
   producers; `carcara` exports for the Carcara checker and validates
   against its rules.
3. **Recording and checking.** `ProofBuilder` and `TheoryProofBuilder`
   record steps; `ProofChecker` (`Checkable`) checks a recorded proof
   against its premises with a configured severity for each error class;
   `replay` re-executes a proof log against the solver that produced it
   (`VerificationResult`).
4. **Operations on proofs** – trimming, compression, merging, slicing,
   normalization, minimization, lazy production, streaming, parallel
   checking, incremental proofs, fingerprinting and pattern extraction –
   preserve the proof's conclusion: an operation that cannot keep every
   step justified fails instead of producing a shorter unjustified proof.
5. **Interpolation** (`interpolant`, `craig`) produces an interpolant for
   an unsatisfiable pair of formulas from the proof of their conjunction,
   or an error when the proof's rule set does not support the requested
   algorithm.
6. **Purity.** No stream, `tracing` diagnostics only.

## 3. Soundness obligations

1. A proof SHALL be derived only from the input and from steps the format's
   rules justify; a preprocessor that erases or adds a clause records the
   corresponding step, or disables proof production and says so.
2. A checker SHALL be independent of the search that produced the proof:
   it reads the proof and the input clauses and nothing of the solver's
   state.
3. `(get-proof)` after an `unsat` without `:produce-proofs` is an error;
   with it, a proof in the format the configuration selected. A goal whose
   solving path has no proof rule (the sequence reduction, the transcendental
   engine, the FP hybrid) answers `unknown` under `:produce-proofs` and in
   certified mode rather than produce a proof of a weaker statement.
4. An `unsat core` is not a proof; it is a subset of the assertions. The
   core's refutation may be proved separately.

## 4. Certified mode

Certified mode is a **fail-closed policy at the public solver exit gate**.
The search is unchanged; what changes is what may be observed.

1. **Selection.** `nixie --certified-mode`, `SolverConfig::certified()`,
   `(set-option :certified-mode true)`, and `Context::require_certified_mode()`
   for an embedding-level policy that the input cannot weaken
   (`set-option` and `reset` do not turn it off).
2. **The gate.** A candidate verdict becomes the public result only when a
   smaller checking path accepts its certificate. A certificate that is
   missing, unsupported, malformed or rejected makes the public result
   `unknown`, and the cached model and unsat core are cleared.
3. **`sat`.** The certificate is the model itself. The checker converts only
   the concrete solver assignments and evaluates every original active
   assertion with an explicit heap stack and a per-term cache, in exact
   integer and rational arithmetic and arbitrary-precision bit-vector
   arithmetic that preserves the declared width. The evaluator never
   completes an absent value and never guesses an operator: an assertion
   it cannot evaluate completely makes the result `unknown`.
4. **`unsat`.** LRAT proves a clause set unsatisfiable; by itself it does
   not prove a theory lemma. The gate therefore accepts `unsat` when
   (a) the propositional skeleton of the assertions is contradictory: a
   small independent Tseitin encoder translates the original assertion DAG
   (not the main encoder's clauses), a fresh SAT solver with in-processing
   disabled refutes it while a tracer records the original clauses and the
   LRAT steps, and the pure-Rust LRAT checker checks the transcript against
   that exact clause prefix; or (b) a first-class theory certificate is
   accepted: a finite-field refutation's ideal-membership cofactors
   (`Σ cᵢ fᵢ = 1`, re-encoded and re-multiplied by the gate) or pigeonhole
   count. Every other refutation – a theory-dependent conflict without a
   certificate, an enumeration, a binary-field arithmetic refutation – is
   `unknown`.
5. **Boolean kernel of the abstraction.** Constants, variables, `not`,
   n-ary `and`/`or`, `xor`, implication, Boolean equality and Boolean `ite`;
   every other term, theory predicates included, is an independent
   propositional atom. `P ∧ ¬P` is proved; a contradiction that needs a
   theory is not, and answers `unknown`.
6. **Diagnostics.** `Solver::certification_failure` and
   `Context::certification_failure` say why the latest candidate was
   declined; `(get-info :reason-unknown)` reports the same after a
   certification failure.
7. **A theorem to rely on.** Under certified mode no wrong `sat` and no
   wrong `unsat` can be observed unless the checker itself is wrong; the
   set of verdicts that reach the caller is a subset of the uncertified
   set, and the difference is reported as `unknown` with a reason.
