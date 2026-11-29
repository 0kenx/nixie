# nixie-base

The pieces of the foundation every library crate needs and none of the term
language: the environment snapshot (`env`), the `no_std` shims (`no_std`),
the profiling counters (`profiling`) and the error type (`error`).

`nixie-core` re-exports all four, so a crate that depends on the term
language sees no difference; a crate that needs only these depends on this
crate instead. The specification is
[`spec/system/foundations.md`](../spec/system/foundations.md) §1.4; the
decision is [ADR 0026](../spec/ADRs/0026-the-base-crate.md).

## Build

`cargo build -p nixie-base`; without the `std` feature the crate builds as
`no_std` + `alloc`.

## License

Apache-2.0.
