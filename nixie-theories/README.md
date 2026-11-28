# nixie-theories

One solver per theory, behind one trait: EUF, the linear and difference
arithmetic theories, bit-vectors, arrays, strings, floating point,
datatypes, sets, bags, sequences, finite fields, the transcendentals, and
the explained user propagator with its clients (CP globals, finite graphs,
guarded automata).

- Specification: [`spec/system/theories.md`](../spec/system/theories.md)
  (every theory's semantics and obligations),
  [`spec/system/extension-points.md`](../spec/system/extension-points.md)
  (the trait, the propagator).
- Guides: [`agent/memory/guides/theory-guide.md`](../agent/memory/guides/theory-guide.md),
  [`agent/memory/guides/custom-theory.md`](../agent/memory/guides/custom-theory.md).

## The trait

```rust
pub trait Theory: Send + Sync {
    fn id(&self) -> TheoryId;
    fn name(&self) -> &str;
    fn can_handle(&self, term: TermId) -> bool;
    fn assert_true(&mut self, term: TermId) -> Result<TheoryResult>;
    fn assert_false(&mut self, term: TermId) -> Result<TheoryResult>;
    fn check(&mut self) -> Result<TheoryResult>;
    fn push(&mut self);
    fn pop(&mut self);
    fn reset(&mut self);
}
```

A theory that integrates through the trait alone is registered with
`Solver::register_theory` and is heard, scoped and checked by the
orchestrator with no line of it written for the theory
(ADR [0006](../spec/ADRs/0006-theory-seam.md)).

## Rust-API constraints

`nixie_theories::cp::CpModel` (all-different, table, regular, circuit,
cumulative), `nixie_theories::graph::GraphModel` (reified reachability and
acyclicity over finite vertex sets) and `nixie_theories::fsm::FsmModel`
(guarded automata) are installed with `Solver::register_cp`,
`register_graph`, `register_fsm`; the automata also have an SMT-LIB command
surface. Guides: [`cp-constraints.md`](../agent/memory/guides/cp-constraints.md),
[`graph-constraints.md`](../agent/memory/guides/graph-constraints.md),
[`fsm-constraints.md`](../agent/memory/guides/fsm-constraints.md).

## Build

`cargo build -p nixie-theories`; `no_std` + `alloc` without `std`; the
`nlsat` feature (default) enables the nonlinear dispatch.
`#![forbid(unsafe_code)]`.

## License

Apache-2.0.
