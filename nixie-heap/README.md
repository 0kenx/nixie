# nixie-heap

A dedicated Rust API for quantifier-free Boolean combinations of exact
symbolic heaplets and linear integer arithmetic: `emp`, integer points-to
and separating conjunction over a heap that is a finite partial map from
nonzero integers to integers (zero is nil, never allocated). It owns its
term arena and its `Solver`, so a heap atom can never be checked as an
unconstrained Boolean.

- Specification: [`spec/system/extension-points.md`](../spec/system/extension-points.md) §6.
- Guide: [`agent/memory/guides/heap.md`](../agent/memory/guides/heap.md).

```rust
use nixie_heap::{HeapError, HeapSolver, Heaplet};
use nixie_solver::SolverResult;

fn main() -> Result<(), HeapError> {
    let mut solver = HeapSolver::new();
    let x = solver.int_var("x");
    let y = solver.int_var("y");
    let seven = solver.integer(7);
    let nine = solver.integer(9);
    let allocated = solver.reify(Heaplet::points_to(&x, &seven).star(Heaplet::points_to(&y, &nine)))?;
    let alias = solver.eq(&x, &y)?;
    solver.assert(&allocated)?;
    assert_eq!(solver.check(), SolverResult::Sat);
    solver.push();
    solver.assert(&alias)?;
    assert_eq!(solver.check(), SolverResult::Unsat);   // two exclusive cells cannot alias
    solver.pop()?;
    Ok(())
}
```

Validity of a supported `F` is checked as the unsatisfiability of `not F`;
an entailment `P |= Q` within the grammar as `P and not Q`. `Unsat` proves,
`Sat` gives a validated counterexample, `Unknown` proves neither.

Run `cargo run -p nixie-heap --example heap_allocation`. The API is also
reachable as `nixie::solver::heap` and adds no SMT-LIB commands.

## License

Apache-2.0.
