# nixie-tla-syntax

The pure-Rust TLA+ lexer and parser – SANY's replacement, with no JVM and
no FFI: the operator table (fixity, precedence ranges, associativity), a
recursive-descent parser for units and a Pratt parser for expressions with
the junction-list rule decided in the parser, the surface AST with a span on
every node, level checking (constant, state, action, temporal), `EXTENDS`
loading, the `SPECIFICATION` reading of `behavior`, the TLC `.cfg` reader
and the PlusCal translation.

- Specification: [`spec/system/tla.md`](../spec/system/tla.md) §2.

```rust
use nixie_tla_syntax::parse_file;

let src = r"
---- MODULE Counter ----
EXTENDS Naturals
VARIABLE x

Init == x = 0
Next == /\ x < 10
        /\ x' = x + 1
Spec == Init /\ [][Next]_x
====
";
let parsed = parse_file(src).expect("Counter parses");
assert_eq!(parsed.module.name.name, "Counter");
assert_eq!(parsed.module.variables().len(), 1);
```

A parse error carries a span and a kind; nothing is silently skipped.
`#![deny(unsafe_code)]`. Build: `cargo build -p nixie-tla-syntax` (a leaf
crate, built on request).

## License

Apache-2.0.
