# nixie-opt

MaxSAT over CNF and WCNF: the core-guided and hitting-set stacks behind
`MaxSatSolver` (`FuMalik`, `Oll`, `Msu3`, `WMax`, `Pmres`), the dedicated
solvers (`Rc2Solver`, `MaxHsSolver`, `IhsSolver`, `PmresSolver`,
`SortMaxSolver`, `SlsSolver`), the hybrid and the portfolio, the cardinality
encodings (totalizer, cardinality networks), the WCNF reader
(`WcnfInstance`) and soft-clause preprocessing. It is the MaxSAT stack and
only that: optimization over SMT formulas is `nixie_solver::optimization`
(ADR [0011](../spec/ADRs/0011-optimization-stack.md)).

- Specification: [`spec/system/optimization.md`](../spec/system/optimization.md) §1.

```rust
use nixie_opt::MaxSatSolver;
use nixie_sat::{Lit, Var};

let mut solver = MaxSatSolver::new();
solver.add_hard([Lit::pos(Var::new(0))]);
solver.add_soft([Lit::pos(Var::new(1))]);
let _result = solver.solve();
let _cost = solver.cost();
```

From the command line, `nixie --maxsat FILE.wcnf` runs it and prints
`unsat`, `optimal <cost>`, `sat <cost>` or `unknown` with the model. The
crate depends on `nixie-sat` and `nixie-core`, not on `nixie-solver`.

## Build

`cargo build -p nixie-opt`; re-exported as `nixie::opt` under the
`optimization` feature.

## License

Apache-2.0.
