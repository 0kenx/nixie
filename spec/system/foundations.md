# Foundations: `nixie-time`, `nixie-math` and `nixie-base`

**Scope.** The three crates at the bottom of the dependency graph: the
clock every crate reads the time through, the exact mathematics every
arithmetic theory and the real-closure and finite-field engines are built
on, and the base every library crate needs – the environment snapshot, the
`no_std` shims, the profiling counters, the error type. None knows a term.

## 1. `nixie-time`

### 1.1 The clock has one door

1. Every crate compiled into the wasm build, and every library crate's own
   tests and examples, and the tooling crates that hold themselves to the
   rule, SHALL read the time only through `nixie_time::{Instant, SystemTime,
   UNIX_EPOCH}` and the `Duration` it re-exports. `just clock-gate` fails on
   a `std::time` read in any of them (ADR [0001](../ADRs/0001-nixie-time.md)).
2. On every target with a clock, `nixie_time::Instant` and
   `SystemTime` SHALL be the `std::time` types themselves, re-exported – a
   compile-time assertion in each native crate proves it. Timing behaviour,
   precision and the public API are those of `std::time`.
3. On `wasm32-unknown-unknown`, and in every build without the `std`
   feature, they SHALL be frozen stand-ins: `Instant::now()` reads `0`,
   `elapsed()` is `Duration::ZERO`, `SystemTime::now()` is `UNIX_EPOCH`.
   Nothing traps and nothing allocates. `nixie_time::IS_FROZEN` tells a
   caller which of the two it has.
4. A new library crate depends on `nixie-time` by convention; the gate, not
   the type system, is the enforcement.

### 1.2 Why: the reason is a trap

`std::time::Instant::now()` aborts the process on `wasm32-unknown-unknown`
because the target has no clock and the standard library's implementation
is a hard `unreachable`. Under the release profile's `panic = "abort"` the
abort is a trap that leaves a `Solver` mid-call borrowed, so every later
call on it fails. Nixie reads the clock on its main `check-sat` path, so a
`std::time` read anywhere on that path makes the wasm instance unusable.

### 1.3 Consequences every page may rely on

- A wall-clock limit (`(set-option :timeout N)`, `Solver::set_timeout_ms`)
  cannot fire on the frozen clock; the search runs to its structural end.
  A caller on that target bounds the search with a conflict or decision
  budget, or terminates the worker.
- Every duration the solver reports reads zero on the frozen clock; a
  wasm caller measures around the call.
- No loop in the workspace uses the clock as its only exit.

### 1.4 `nixie-base`: the base under the term language

1. `nixie-base` holds what every library crate needs of the foundation and
   none of the term language: the environment snapshot (`env`), the
   `no_std` shims (`no_std`), the profiling counters (`profiling`, behind
   the `profiling` feature) and the error type (`error`). It depends on
   `nixie-time` only, builds as `no_std` + `alloc` without its `std`
   feature, and carries the crate-root attributes of the library crates
   (`deny(unsafe_code)`, no stream).
2. `nixie-core` re-exports all four modules at the same paths
   (`nixie_core::env`, `nixie_core::no_std`, `nixie_core::profiling`,
   `nixie_core::error`), so a crate that depends on the term language
   changes nothing; `nixie_core::no_std` adds `F64Ext` from `nixie-math`.
3. A crate that needs only the base – the SAT core, the proof crate –
   depends on `nixie-base` and not on `nixie-core` for it
   ([`architecture.md`](architecture.md) §4.9, ADR
   [0026](../ADRs/0026-the-base-crate.md)). `nixie-sat` keeps its edge on
   `nixie-core` for the tactic framework alone (ADR
   [0002](../ADRs/0002-sat-core-tactics.md)).

## 2. `nixie-math`

### 2.1 Scope

`nixie-math` SHALL provide, in pure Rust and with exact arithmetic wherever
the result feeds a verdict:

| Module family | Provides | Consumers |
|---|---|---|
| `rational`, `fast_rational`, `delta_rational` | arbitrary-precision rationals; the SMT-LIB `div`/`mod` semantics (`div_euclid`, `mod_euclid`, their checked forms) in one place; infinitesimals for strict inequalities | every arithmetic theory, the term builder, the ground folder, the model validator |
| `simplex`, `simplex_solver`, `simplex_parametric`, `lp`, `lp_core`, `interior_point`, `matrix`, `blas`, `blas_ops` | linear programming: revised simplex, the parametric variant, LP with cutting planes, dense and sparse linear algebra | the linear arithmetic theories, the integer branch-and-bound |
| `polynomial`, `rational_function`, `grobner`, `hilbert` | multivariate polynomials with GCD and factorization, Gröbner bases (Buchberger, F4, F5), Hilbert bases of integer cones | nonlinear arithmetic, the finite-field engine's rational counterpart |
| `algebraic`, `realclosure`, `realclosure_advanced` | algebraic numbers, real closure, root isolation | `nixie-nlsat` |
| `interval` | interval arithmetic and bound propagation | nonlinear arithmetic, the transcendental engine |
| `transcendental` | rigorous enclosures of `exp`, `log`, `sin`, `cos`, `atan`, `sqrt`, `asin` over an interval | the transcendental theory (§2.3) |
| `ff` | prime fields in Montgomery form, univariate and multivariate polynomials over them, deterministic root finding, Buchberger with a cofactor tracer, the dimension test | the finite-field theory (§2.4) |
| `bdd` | reduced ordered BDDs, zero-suppressed BDDs, algebraic decision diagrams | preprocessing, the SAT tactics |
| `mpfr`, `simd` | arbitrary-precision floating point; kernels that rely on auto-vectorization | interior point, the large LPs |

### 2.2 Rules

1. **One semantics per operation.** SMT-LIB integer `div` and `mod` are
   Euclidean: `div_euclid`/`mod_euclid` in `nixie_math::rational` are their
   only implementation in the workspace, and every evaluation path – term
   builder, constant folder, model validator, certified mode's evaluator –
   calls them (ADR [0005](../ADRs/0005-core-scope.md)).
2. **Exactness is not optional where a verdict depends on it.** A floating-
   point approximation MAY guide a heuristic or a search order; it SHALL NOT
   decide a conflict, a model value or a bound.
3. **`no_std`.** Without the `std` feature the crate builds as `no_std` +
   `alloc`, with warnings denied. Only the modules that need floating-point
   or operating-system facilities `core` lacks (`blas`, `blas_ops`, `mpfr`,
   the SIMD matrix and simplex kernels, the primality and factorization
   routines that need a random generator) are unavailable there. The `f64`
   methods the remaining code calls come from the `F64Ext` trait, so a call
   site is written once.
4. **Determinism.** No randomized routine that feeds a verdict reads a
   nondeterministic source; where an algorithm needs "random" shifts (root
   finding over a finite field) the sequence is fixed.
5. **The crate reads no environment and writes to no stream.**

### 2.3 The transcendental enclosure

1. Every enclosure SHALL be an outward-rounded interval that contains the
   true range of the function over the queried interval: the argument is an
   exact dyadic rational, the series are summed exactly in rational
   arithmetic with an explicit rigorous tail bound, and only the final
   bracket is rounded outward. No host `libm` is on the proof path.
2. The functions SHALL be total, with the transcendental theory's
   documented totalizations: `log(x)` for `x ≤ 0` is `−∞`, `sqrt(x)` for
   `x < 0` is `0` ([`theories.md`](theories.md) §12).
3. A rational-bracket form (`*_rational`) SHALL exist beside every
   `f64`-bounded enclosure, for the exact publication check of a witness.

### 2.4 The finite-field layer

1. Field elements are prime-field elements over 64-bit limbs in Montgomery
   form; the prime is named by the sort, not fixed by the crate.
2. Root finding SHALL be deterministic; Gröbner basis computation SHALL
   record cofactors so that an ideal-membership certificate can be
   produced and re-verified ([`theories.md`](theories.md) §11).
3. The layer is independent of the rational polynomial machinery by design;
   it is not a specialization of it.
