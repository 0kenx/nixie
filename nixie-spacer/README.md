# nixie-spacer

Property-directed reachability and bounded model checking for constrained
Horn clauses over Nixie's theories, with the solver as the SMT oracle:
PDR/IC3 (`pdr::Spacer`, `FrameManager`, `PobManager`, the `Generalizer`),
BMC and K-induction (`bmc`), abduction, interpolation between frames,
recursive and nonlinear rules, a portfolio, distributed solving, and the
invariant-synthesis helpers.

- Specification: [`spec/system/model-checking.md`](../spec/system/model-checking.md).

```rust
use nixie_spacer::chc::{ChcSystem, PredicateApp};
use nixie_spacer::pdr::{Spacer, SpacerResult};
use nixie_core::TermManager;

let mut terms = TermManager::new();
let mut system = ChcSystem::new();
let inv = system.declare_predicate("Inv", [terms.sorts.int_sort]);
let x = terms.mk_var("x", terms.sorts.int_sort);
let zero = terms.mk_int(0);
system.add_init_rule([("x".to_string(), terms.sorts.int_sort)], terms.mk_eq(x, zero), inv, [x]);
system.add_query([("x".to_string(), terms.sorts.int_sort)], [PredicateApp::new(inv, [x])], terms.mk_lt(x, zero));

let mut spacer = Spacer::new(&mut terms, &system);
assert!(matches!(spacer.solve(), Ok(SpacerResult::Safe)));
```

`Safe` carries an inductive invariant that excludes every assertion;
`Unsafe` a counterexample derivation; `Unknown` an undecided query or a
spent budget.

## Build

`cargo build -p nixie-spacer`; re-exported as `nixie::spacer` under the
`spacer` feature.

## License

Apache-2.0.
