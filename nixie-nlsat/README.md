# nixie-nlsat

Nonlinear arithmetic: cylindrical algebraic decomposition for the reals
(McCallum/Collins projection, sample points from isolating intervals, a
variable-ordering heuristic), integer branch-and-bound over it, and the
solvers that compose them (`NlsatSolver`, `NiaSolver`, the `PortfolioSolver`
and the `MaxSatSolver` over nonlinear constraints).

- Specification: [`spec/system/theories.md`](../spec/system/theories.md) §13.

A `Sat` from a cell decomposition carries algebraic witness values through
the orchestrator's algebraic-value channel to `(get-model)` and
`(get-value)`, printed as `(root-obj poly index)`; an exhausted
decomposition on a pure integer case is a proof of emptiness; a relaxation's
infeasibility is never a verdict.

The crate is reached through `nixie-solver`'s `nlsat` feature and
re-exported as `nixie::nlsat`; without the feature a goal that needs the
core answers `unknown`.

## Build

`cargo build -p nixie-nlsat`.

## License

Apache-2.0.
