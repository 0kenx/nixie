# nixie-tla

The TLA+ intermediate representation: the two-level IR whose surface tree
is `nixie_tla_syntax::ast` and whose kernel is the KerA kernel language
(`kera`), the lowering (`lower`) that reduces the surface to the kernel –
desugaring, inlining, constant folding, priming, VC generation – the type
system and inference (`types`), and the evaluator (`eval`, `value`).

- Specification: [`spec/system/tla.md`](../spec/system/tla.md) §3.

```rust
use nixie_tla::Lowerer;
use nixie_tla_syntax::parse_file;

let src = r"
---- MODULE Counter ----
VARIABLE x
Limit == 10
Next == x < Limit /\ x' = x + 1
====
";
let parsed = parse_file(src).expect("parses");
let mut low = Lowerer::new();
low.add_module(&parsed.module);
let next = low.lower_named(&parsed.module, "Next").expect("lowers");
assert!(format!("{next:?}").contains("10"));
```

Only the kernel is ever encoded downstream; a construct the lowering cannot
reduce is an error naming it. `#![deny(unsafe_code)]`. Build:
`cargo build -p nixie-tla` (on request).

## License

Apache-2.0.
