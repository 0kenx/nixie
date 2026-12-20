# The WebAssembly binding: `nixie-wasm`

**Scope.** The `cdylib` a browser or Node loads (`@0kenx/nixie`): its
build, its surface, and the obligations the wasm target imposes on the
solver underneath.

## 1. Build

1. The crate builds for `wasm32-unknown-unknown` with `wasm-pack`
   (`just wasm`, `scripts/wasm_build.sh`) for three targets – `web`,
   `nodejs`, `bundler` – and ships `nixie_wasm.js`, `nixie_wasm.d.ts`
   and the wasm binary for each.
2. **One feature: `nlsat`** (default). Without it the cell-decomposition
   core compiles out and a goal that needs it answers `unknown`; the
   linear theories are unaffected. The Cargo idiom for the small build is
   `--no-default-features`, which the build script's two profile names map
   to. No feature of this crate gates nothing: a feature changes the set of
   compiled dependencies (ADR [0010](../ADRs/0010-wasm-features.md)).
3. Both builds are `release` builds and carry that profile's overflow
   checks: an integer that overflows is a panic in the package too, as in
   every build that ships (ADR
   [0032](../ADRs/0032-overflow-is-a-panic-in-every-build.md)).
4. `#![forbid(unsafe_code)]`; the crate reads no environment and writes to
   no stream; it depends on `nixie-core` and `nixie-solver` only.
5. The TypeScript declarations are generated from the binding
   (`nixie_wasm.d.ts`, `generate_typescript_dts`), and the examples'
   worker bootstrap is generated (`generate_worker_bootstrap_js`), so the
   declarations cannot drift from the exported methods.

## 2. The frozen clock

1. `wasm32-unknown-unknown` is the one target on `nixie-time`'s frozen
   clock: the solver's `(set-option :timeout N)` and
   `Solver::set_timeout_ms` cannot fire, and every duration the solver
   reports reads zero ([`foundations.md`](foundations.md) §1.3).
2. A wall-clock bound therefore belongs to the host: the binding reads
   `performance.now()` through JavaScript reflection for its own
   asynchronous machinery (`with_timeout`, the global timeout, the
   cancellation tokens, `check_sat_async` with a progress callback), and a
   caller terminates a worker to stop a solve. A conflict or decision budget
   (`set_option("max-conflicts", …)`) bounds the search inside the module.
3. Every solve call is synchronous in the module; `_async` variants yield
   to the event loop between solver passes (a preemptible worker), so a
   long solve does not block the page.

## 3. Surface

`WasmSolver` is the entry; `init()` loads the module and `version()` reports
the crate's version.

| Group | Methods |
|---|---|
| declarations | `declare_const`, `declare_fun`, `declare_funs`, `define_fun`, `define_sort`, `set_logic` |
| assertions | `assert_formula`, `assert_formulas`, `assert_formula_safe` (validates and returns an error instead of throwing), `assert_named`, `assert_soft` |
| solving | `check_sat`, `check_sat_assuming`, `check_sat_async`, `execute`/`execute_async` (a whole script), `simplify`, `eliminate_quantifiers` (the `QeLiteSolver` engine), `compute_interpolant` |
| results | `get_model`, `get_model_string`, `get_model_async`, `get_value`, `get_unsat_core`, `get_proof`, `get_assertions`; `start_model_stream`/`next_model_entry` for enumerating models incrementally |
| scopes | `push`, `pop`, `reset`, `reset_assertions` and their `_async` forms |
| options | `set_option`, `get_option`, `get_info`, `get_statistics`/`get_stats`, `apply_preset` (`default`, `fast`, `complete`, `debug`), `set_verbose`, `set_tracing`, `get_diagnostics` |
| optimization | the `optimize` module: `minimize`, `maximize`, `assert_soft`, `optimize` with the result of [`optimization.md`](optimization.md) §2 |
| builders | `mk_and`, `mk_or`, `mk_not`, `mk_eq`, `mk_ite`, `mk_add`, `mk_sub`, `mk_mul`, `mk_div`, `mk_mod`, `mk_lt`…`mk_ge`, `mk_xor`, `mk_implies`, `mk_distinct`, `mk_app`, `mk_neg`, `mk_bvadd`, `mk_bvsub`, `mk_bvmul`, `mk_bvand`, `mk_bvor`, `mk_bvxor`, `mk_bvnot`, `mk_bvneg` – term builders that keep the user out of SMT-LIB string syntax |
| resources | `with_timeout`, `with_priority`, `set_timeout_global`/`clear_timeout_global`, the cancellation API (`attach_cancellation_buffer`, `cancel`, `is_cancelled`, cooperative cancellation), the string and shared-memory pools (`clear_pool`, `pool_stats`, `gc`), memory diagnostics (`memory_usage`, `enable_leak_detection`, `detect_leaks`) |

The table is what `#[wasm_bindgen]` exports and nothing else: a Rust-only
module of the crate is not part of the surface (ADR
[0023](../ADRs/0023-dead-modules-are-deleted.md)).

## 4. Obligations

1. **The verdict contract holds** ([`overview.md`](overview.md) §3): a
   `sat` comes with a validated model, an `unknown` with a reason
   (`get_info("reason-unknown")`), and a `delta-sat` is reported under
   that name.
2. **Errors are values**: a rejected input is a `WasmError` with a `kind`
   and a message (`WasmErrorKind`), thrown as a JavaScript error with the
   same text; the instance stays usable.
3. **One instance, one thread**: a `WasmSolver` is not used from two
   workers; `SharedArrayBuffer`-backed pools are optional
   (`shared_array_buffer_supported`) and never required.
4. **No state leaks across scopes**: no clause or memo of a popped
   assertion survives; a `reset` returns the instance to its built state
   without reloading the module.
5. **Cancellation never yields a verdict**: a cancelled solve returns
   `unknown`.
6. **Determinism** of the solver is preserved: the same script and seed
   give the same verdict on every host; only the host's timers differ.
