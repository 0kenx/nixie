# QF_ANIA fixtures

Nonlinear integer products over array `select` (and store-defined arrays).

Solved via **assert-time arithmetic purification** (`solver/purify_arith.rs`):
under `+,-,*,div,mod` and arith comparisons, non-arith numeric subterms
(`select`, UF apps, …) become fresh constants with interface equalities
`c = select(...)`. NIA decides the pure polynomial fragment; array theory
owns store/select structure.

```bash
just t nixie-solver 'test(/qf_ania_ce::/)'
# A passing test's output: the same selection from an archive, without capture.
cargo nextest archive --workspace --all-features --lib --bins --tests --archive-file target/tests.tar.zst
cargo nextest run --archive-file target/tests.tar.zst -E 'package(nixie-solver) & test(/qf_ania_ce::/)' --no-capture
```
