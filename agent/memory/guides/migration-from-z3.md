> **Guide** – describes the tree as it is, not a requirement; see
> [`spec/`](../../../spec/README.md) for those. Observed against `a0997bc6`
> (2026-11-28) with the `nixie` binary built with default features; a
> statement here may be stale by the time you read it – re-run the example.

# Migrating from Z3

Z3's API is a garbage-collected `Context` with operator overloading in
Python; Nixie's is an arena `TermManager` with explicit `mk_*` calls and
no Python binding. The migration is mostly mechanical once the two shapes
are seen side by side. The contracts are in [`spec/system/solver.md`](../../../spec/system/solver.md)
and [`spec/system/smtlib.md`](../../../spec/system/smtlib.md).

## 1. The shapes

| Z3 (Python) | Nixie (Rust) |
|---|---|
| `ctx = Context()`; terms carry it | `let mut tm = TermManager::new()`; terms are `TermId` handles into it |
| `x = Int('x')` | `let x = tm.mk_var("x", tm.sorts.int_sort)` |
| `IntVal(5)`, `RealVal("1.5")` | `tm.mk_int(5)`, `tm.mk_real(...)`/a rational |
| `x + y > 0` | `let s = tm.mk_add([x, y]); let zero = tm.mk_int(0); tm.mk_gt(s, zero)` |
| `s = Solver(); s.add(f); s.check()` | `let mut s = Solver::new(); s.assert(f, &mut tm); s.check(&mut tm)` |
| `s.model()[x]` | `s.model()?.get(x)` – a `TermId` to print with `Printer::new(&tm).print_term(..)` |
| `s.push()`, `s.pop()` | `s.push()`, `s.pop()` |
| `s.assert_and_track(f, p)`, `s.unsat_core()` | `(! f :named p)` in SMT-LIB; in Rust `set_produce_unsat_cores(true)`, `get_unsat_core()` |
| `s.check(p)` (assumptions) | `check_with_assumptions(&[p], &mut tm)` |
| `set_param('timeout', 1000)` | `(set-option :timeout 1000)`, `SolverConfig::with_timeout(ms)` |
| `Optimize()`, `minimize(x)`, `add_soft(..)` | `Optimizer::new()`, `minimize(x)`, soft assertions through the optimizer – from Rust only; there are no SMT-LIB `minimize`/`maximize` commands |
| `Function('f', IntSort(), IntSort())` | `tm.mk_var("f", tm.sorts.array(int, int))`-style, or a declared function in SMT-LIB (`declare-fun`) and an application term through the manager's `mk_app` |
| `Q(name, sorts, body)` with `patterns=` | `forall`/`exists` terms through the manager; `:pattern` does not parse from SMT-LIB today |
| `s.from_file`, Z3's `parse_smt2_string` | `nixie::core::smtlib::parse_script(script, &mut tm)`, `Context::execute_script(script)` |
| `translate`, `simplify`, `tactic` | the tactic registry: `nixie_core::tactic::registry::default_registry()`, `create_managed("simplify")` |

The rules of the road in Rust: one `TermManager` per session; build a
term's arguments before the application (two `&mut tm` at once does not
compile); the model, core and proof are invalidated by the next mutation.

## 2. SMT-LIB scripts

Most Z3 scripts run unchanged. The differences:

- no `minimize`/`maximize`/`assert-soft`/`get-objectives` (reported
  `unsupported`); no `apply`/tactic commands, no `declare-rel`/`rule`;
- datatype declarations wrap every constructor in its own parentheses
  (`(((nil) (cons …)))`); no parametric datatypes;
- `:pattern`/`:no-pattern` do not parse today;
- a declared closed logic is enforced at `assert` (Z3 warns, Nixie
  errors);
- `QF_NRT` answers `delta-sat` for a satisfiable transcendental goal;
- `(get-info :reason-unknown)` spells the reason differently from Z3's
  (`incomplete`, a budget's name).

## 3. What is decided differently

Quantifier-free goals over the arithmetic, bit-vector, array, datatype,
set and finite-field theories behave as you expect; `QF_S`, `QF_FP` and
`QF_NRA` answer `unknown` on goals Z3 decides today
([`theory-guide.md`](theory-guide.md)). Quantifiers are instantiated, not
decided ([`quantifiers.md`](quantifiers.md)). For a verdict you must rely
on, `--certified-mode` accepts an answer only after an independent check
([`certified-mode.md`](certified-mode.md)) – Z3 has no equivalent.

## 4. A worked migration

Z3:

```python
x, y = Ints('x y')
s = Solver()
s.add(x + y == 10, x > 5)
s.push(); s.add(y < 0)
print(s.check())        # unsat
s.pop()
print(s.check(), s.model())   # sat [y = 3, x = 7] (or another model)
```

Nixie:

```rust
use nixie::{Solver, SolverResult, TermManager};
use nixie::core::smtlib::Printer;
use num_bigint::BigInt;

let mut solver = Solver::new();
solver.set_logic("QF_LIA");
let mut tm = TermManager::new();
let x = tm.mk_var("x", tm.sorts.int_sort);
let y = tm.mk_var("y", tm.sorts.int_sort);
let sum = tm.mk_add([x, y]);
let ten = tm.mk_int(BigInt::from(10));
let eq = tm.mk_eq(sum, ten);
let gt = tm.mk_gt(x, tm.mk_int(5));
solver.assert(eq, &mut tm);
solver.assert(gt, &mut tm);

solver.push();
let neg = tm.mk_lt(y, tm.mk_int(0));
solver.assert(neg, &mut tm);
assert_eq!(solver.check(&mut tm), SolverResult::Unsat);
solver.pop();

assert_eq!(solver.check(&mut tm), SolverResult::Sat);
if let Some(model) = solver.model() {
    let printer = Printer::new(&tm);
    println!("x = {}, y = {}",
        printer.print_term(model.get(x).unwrap()),
        printer.print_term(model.get(y).unwrap()));
}
```
