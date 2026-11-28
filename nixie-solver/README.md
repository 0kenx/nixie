# nixie-solver

The CDCL(T) orchestrator: how a goal becomes clauses and theory
constraints, how the SAT core and the theories are driven together, and how
a verdict, a model, an unsat core or a proof is produced. It also holds the
SMT-LIB `Context`, the logic contract, certified mode's gate and
optimization over SMT formulas.

- Specification: [`spec/system/solver.md`](../spec/system/solver.md),
  [`spec/system/smtlib.md`](../spec/system/smtlib.md).
- Guide: [`agent/memory/guides/getting-started.md`](../agent/memory/guides/getting-started.md).

## Use

```rust
use nixie_solver::{Solver, SolverResult};
use nixie_core::ast::TermManager;

let mut solver = Solver::new();
solver.set_logic("QF_LIA");
let mut tm = TermManager::new();
let x = tm.mk_var("x", tm.sorts.int_sort);
let zero = tm.mk_int(0);
let pos = tm.mk_gt(x, zero);
solver.assert(pos, &mut tm);
assert_eq!(solver.check(&mut tm), SolverResult::Sat);
```

Or execute SMT-LIB:

```rust
use nixie_solver::Context;

let mut ctx = Context::new();
let out = ctx
    .execute_script("(set-logic QF_LIA) (declare-const x Int) (assert (> x 0)) (check-sat)")
    .expect("the script executes");
assert_eq!(out[0].trim(), "sat");
```

The verdict contract: `sat` comes with a model checked against the original
assertions, `unsat` with a refutation, and anything else is `unknown` with
its reason in `(get-info :reason-unknown)`. The model, core and proof belong
to the check that produced them and are invalidated by the next mutation;
repeating `check` on an unchanged goal is a cached verdict.

## Extension

`Solver::register_theory` (any `nixie_theories::Theory`),
`register_user_propagator`, `register_cp`, `register_graph`,
`register_fsm` – see [`spec/system/extension-points.md`](../spec/system/extension-points.md).

## Build

`cargo build -p nixie-solver`; `no_std` + `alloc` without `std`; `nlsat`
compiles the cell-decomposition dispatch in or out. `#![forbid(unsafe_code)]`.

## License

Apache-2.0.
