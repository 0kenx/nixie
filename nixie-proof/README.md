# nixie-proof

Proof formats, proof recording and checking, Craig interpolation: DRAT and
LRAT with its checker, Alethe and LFSC, the Carcara export and validation,
the Coq, Lean and Isabelle exports, the builders (`ProofBuilder`,
`TheoryProofBuilder`), the checker (`ProofChecker`, `Checkable`), the proof
operations (trimming, compression, merging, slicing, minimization, lazy and
streaming production, parallel checking, incremental proofs), and the
labelled interpolation algorithms (McMillan, Pudlák, Huang) with theory
support.

- Specification: [`spec/system/proof-and-certification.md`](../spec/system/proof-and-certification.md).

```rust
use nixie_proof::{Proof, ProofFormat, export_to_coq};

let proof = Proof::new();
let coq = export_to_coq(&proof);
assert_eq!(ProofFormat::Coq.extension(), "v");
assert!(coq.contains("Proof"));
```

A format is a variant of `ProofFormat` and an `export_to_*` function; there
is no formatter trait. A checker reads the proof and the input clauses and
nothing of the solver's state; an operation on a proof preserves its
conclusion or fails. The crate is a plain dependency of the orchestrator
under `std` and is re-exported as `nixie::proof`.

## Build

`cargo build -p nixie-proof`.

## License

Apache-2.0.
