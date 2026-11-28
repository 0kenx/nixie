# nixie-wasm

The WebAssembly binding (`@0kenx/nixie`): the solver's SMT-LIB surface –
declarations, assertions, `check-sat`, models, values, unsat cores, proofs,
scopes, options – plus term builders, quantifier elimination, Craig
interpolation, optimization (`optimize` module), asynchronous solves that
yield to the event loop, cancellation, model streaming, string and memory
pools, and lazy loading of optional modules.

- Specification: [`spec/system/wasm.md`](../spec/system/wasm.md).
- Guides: [`agent/memory/guides/wasm/`](../agent/memory/guides/wasm/).

## Build

```sh
just wasm                 # scripts/wasm_build.sh: the default profile (nlsat on) and `minimal`
./build.sh release        # or wasm-pack directly, for the web / nodejs / bundler targets
```

The crate has one feature, `nlsat` (default); `--no-default-features` is
the small build, which answers `unknown` on goals that need the nonlinear
core (ADR [0010](../spec/ADRs/0010-wasm-features.md)). The target is
`wasm32-unknown-unknown`, on `nixie-time`'s frozen clock: a wall-clock
limit inside the module cannot fire, so the binding's timeouts run on the
host's `performance.now()` and a search is bounded with
`set_option("max-conflicts", …)`.

## Use

```js
import init, { WasmSolver } from "@0kenx/nixie";

await init();
const solver = new WasmSolver();
solver.set_logic("QF_LIA");
solver.declare_const("x", "Int");
solver.assert_formula("(> x 0)");
const verdict = solver.check_sat();      // "sat"
const model = solver.get_model_string();
```

## License

Apache-2.0.
