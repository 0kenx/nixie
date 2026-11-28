# nixie-tla-check

Bounded model checking of TLA+ specifications with Nixie's solver, and the
`nixie-tla` binary: the encoding of kernel terms into the solver (`encode`,
`arena`, `sorts`, `SetEncoding`), `Bmc` with its `Outcome` and `Roles`, the
frame and temporal-property encodings (lasso), fairness, traces and the ITF
counterexample format.

- Specification: [`spec/system/tla.md`](../spec/system/tla.md) §4.
- Guide: [`agent/memory/guides/tla-frontend-design.md`](../agent/memory/guides/tla-frontend-design.md).

```sh
cargo build --release -p nixie-tla-check      # target/release/nixie-tla
nixie-tla check --inv Inv --length 20 --out-dir out Spec.tla
nixie-tla check --config Spec.cfg Spec.tla
nixie-tla simulate --max-run 100 --output-traces Spec.tla
```

Exit status: `0` no counterexample within the bound (not a proof), `12` a
counterexample (`violation<N>.itf.json`), `75` a construct that could not
be evaluated, `120` a type error, `150` a parse error, `255` anything else.
`#![deny(unsafe_code)]`; built on request.

## License

Apache-2.0.
