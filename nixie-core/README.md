# nixie-core

The term language every other crate speaks: sorts, hash-consed terms and
their interner, the SMT-LIB lexer, parser and printer, the rewrite engine,
the tactic framework, e-matching, model values, arithmetic quantifier
elimination, and the process-wide services (the environment snapshot, the
`no_std` shims). It owns no search.

- Specification: [`spec/system/term-language.md`](../spec/system/term-language.md),
  [`spec/system/smtlib.md`](../spec/system/smtlib.md).

## Terms

```rust
use nixie_core::ast::TermManager;

let mut tm = TermManager::new();
let x = tm.mk_var("x", tm.sorts.int_sort);
let five = tm.mk_int(5);
let gt = tm.mk_gt(x, five);            // arguments first: `mk_*` takes `&mut self`
```

A `TermId` is a handle into the manager that made it; terms are interned,
so two structurally equal terms are the same id. A builder whose result
depends on its operands' sorts checks them and returns `Result`.

## SMT-LIB

```rust
use nixie_core::ast::TermManager;
use nixie_core::smtlib::{self, parse_script};

let mut tm = TermManager::new();
let commands = parse_script("(declare-const x Int) (assert (> x 0)) (check-sat)", &mut tm).expect("parses");
assert_eq!(commands.len(), 3);
let printed = smtlib::Printer::new(&tm).print_term(tm.mk_int(7)); // "7"
assert_eq!(printed, "7");
```

The parser reports what it does not understand (`Command::Unsupported`
for an unknown command, an error for a malformed term) instead of skipping
it. The grammar it accepts, and its departures from SMT-LIB 2.7, are in the
specification.

## Tactics

A tactic implements `nixie_core::tactic::Tactic` (or `ManagedTactic` when it
needs the manager); `tactic::registry::default_registry()` holds the
built-ins under their names and `create`/`create_managed` resolve a name.

## Features

`std` (default) selects the operating system; `scripting` (default)
compiles the Rhai-based custom tactics; `property-tests` (default) the
property suites. Without `std` the crate builds as `no_std` + `alloc`.

## License

Apache-2.0.
