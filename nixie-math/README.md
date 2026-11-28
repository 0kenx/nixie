# nixie-math

The exact mathematics under the arithmetic theories, the real-closure and
finite-field engines, and the transcendental enclosure: arbitrary-precision
rationals (and SMT-LIB `div`/`mod` semantics in one place), revised and
parametric simplex, linear programming with cutting planes, polynomials
with GCD and factorization, Gröbner bases, algebraic numbers and root
isolation, intervals, rigorous enclosures of `exp`, `log`, `sin`, `cos`,
`atan`, `sqrt`, prime fields with deterministic root finding and a
Gröbner tracer, and decision diagrams.

- Specification: [`spec/system/foundations.md`](../spec/system/foundations.md) §2.

```rust
use nixie_math::polynomial::{Polynomial, Var};

let x: Var = 0;
let p = Polynomial::from_var(x);
let p_squared = p.clone() * p.clone();     // x²
```

Exactness is not optional where a verdict depends on it: a floating-point
approximation may guide a heuristic, never decide a conflict, a model
value or a bound. Without the `std` feature the crate builds as `no_std` +
`alloc`; only the modules that need floating-point or operating-system
facilities `core` lacks are unavailable there.

## Build

`cargo build -p nixie-math`.

## License

Apache-2.0.
