# nixie-time

The clock behind one crate. `nixie_time::Instant` and `SystemTime` are the
`std::time` types themselves on every target with a clock, and frozen
stand-ins on `wasm32-unknown-unknown` and in `no_std` builds (`now()` reads
`0`, `elapsed()` is `Duration::ZERO`, nothing traps). Every library crate
reads the time through this crate, and the `clock-gate` recipe fails on a
`std::time` read in any of them.

- Specification: [`spec/system/foundations.md`](../spec/system/foundations.md) §1,
  ADR [0001](../spec/ADRs/0001-nixie-time.md).

```rust
use nixie_time::Instant;

let start = Instant::now();
let elapsed = start.elapsed();
```

Why: `std::time::Instant::now()` aborts the process on
`wasm32-unknown-unknown`, and the solver reads the clock on its main
`check-sat` path. Consequence: a wall-clock limit cannot fire on the frozen
clock – bound a search there with a conflict or decision budget, or
terminate the worker.

## Build

`cargo build -p nixie-time`; `#![no_std]` at the root, the `std` feature
selects the real clock.

## License

Apache-2.0.
