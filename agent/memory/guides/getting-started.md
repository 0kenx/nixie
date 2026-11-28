# Guide: getting started

> **Guide** – describes the tree as it is. Verified against `a0997bc6`
> (2026-11-28): every Rust snippet below compiles against the workspace
> with all features on, and every SMT-LIB example was run through the
> `nixie` binary. The rules the solver follows are in
> [`spec/system/overview.md`](../../../spec/system/overview.md).

## 1. Build and install

```sh
git clone https://github.com/0kenx/nixie && cd nixie
cargo build --release                    # the solver binary: target/release/nixie
cargo build --release -p nixie-tla-check # the TLA+ model checker: target/release/nixie-tla
just wasm                                # the wasm package (wasm-pack)
```

Rust 1.88 or later, edition 2024. `just verify` and `just test` are the
merge gate; there is no CI configuration.

From crates.io, the library is the meta-crate:

```toml
[dependencies]
nixie = "0.3"                        # the library stack: std + nlsat by default
nixie = { version = "0.3", default-features = false }   # no_std + alloc
nixie = { version = "0.3", features = ["optimization", "spacer"] }
```

## 2. The solver from Rust

### 2.1 A first goal

```rust
use nixie::{Solver, SolverResult, TermManager};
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

assert_eq!(solver.check(&mut tm), SolverResult::Sat);
```

Three things to notice:

- **One `TermManager` per solving session.** A `TermId` is a handle into
  the manager that created it; a term from another manager is meaningless
  to this one. The solver takes `&mut TermManager` on every call that
  needs one.
- **Build the arguments before the application.** `mk_*` methods borrow the
  manager mutably, so `tm.mk_gt(x, tm.mk_int(5))` does not compile – two
  mutable borrows at once. Write `let five = tm.mk_int(5); tm.mk_gt(x, five)`.
- **A verdict is `Sat`, `Unsat` or `Unknown`.** `Unknown` means a limit was
  reached or a fragment is outside what the solver decides; it is never a
  guess. `solver.set_logic` is optional but lets the solver check your
  formula against the logic you declared.

### 2.2 Reading the model

```rust
use nixie::core::smtlib::Printer;

if let Some(model) = solver.model() {
    if let Some(value) = model.get(x) {
        // `value` is the term the model assigns to `x`, here the literal 5 or
        // another integer with 5 < x and x + y = 10.
        println!("x = {}", Printer::new(&tm).print_term(value));
    }
}
```

The model belongs to the check that produced it: any `assert`, `push`,
`pop`, `reset` or settings change invalidates it, and reading it afterwards
returns `None`. A model you do get has been checked against every original
assertion.

### 2.3 Scopes: `push` and `pop`

```rust
use nixie::{Solver, SolverResult, TermManager};

let mut solver = Solver::new();
let mut tm = TermManager::new();
let p = tm.mk_var("p", tm.sorts.bool_sort);
solver.assert(p, &mut tm);
assert_eq!(solver.check(&mut tm), SolverResult::Sat);

solver.push();
let q = tm.mk_var("q", tm.sorts.bool_sort);
let not_q = tm.mk_not(q);
let both = tm.mk_and(vec![p, not_q]);
solver.assert(both, &mut tm);
assert_eq!(solver.check(&mut tm), SolverResult::Sat);

solver.pop();                      // `both` is gone; `p` stays
assert_eq!(solver.check(&mut tm), SolverResult::Sat);
```

Learned clauses, theory state and encodings of the surviving assertions are
kept across scopes; repeating `check` on an unchanged goal is a cached
verdict.

### 2.4 An unsat core

Name nothing in Rust – the core is computed over the assertions in force
when you ask for it:

```rust
use nixie::{Solver, SolverResult, TermManager};

let mut solver = Solver::new();
solver.set_produce_unsat_cores(true);
let mut tm = TermManager::new();
let x = tm.mk_var("x", tm.sorts.int_sort);
let one = tm.mk_int(1);
let a = tm.mk_gt(x, one);
let zero = tm.mk_int(0);
let b = tm.mk_lt(x, zero);
let conj = tm.mk_and(vec![a, b]);
solver.assert(conj, &mut tm);
assert_eq!(solver.check(&mut tm), SolverResult::Unsat);
let core = solver.get_unsat_core();
solver.minimize_unsat_core(&mut tm);
```

In SMT-LIB, `:named` assertions are what `(get-unsat-core)` reports
(§4.3).

### 2.5 Assumptions and limits

```rust
use nixie::solver::SolverConfig;
use nixie::{Solver, SolverResult, TermManager};

let config = SolverConfig::default()
    .with_max_conflicts(10_000)
    .with_max_decisions(50_000)
    .with_timeout(60_000);            // milliseconds; a no-op on the wasm clock
let mut solver = Solver::with_config(config);
let mut tm = TermManager::new();
let p = tm.mk_var("p", tm.sorts.bool_sort);
let q = tm.mk_var("q", tm.sorts.bool_sort);
let either = tm.mk_or(vec![p, q]);
solver.assert(either, &mut tm);
let not_q = tm.mk_not(q);
let _ = solver.check_with_assumptions(&[p, not_q], &mut tm);  // scoped to this check
```

Every limit ends a check in `Unknown`; `solver.stats()` and the SMT-LIB
`(get-info :reason-unknown)` say which.

### 2.6 Executing SMT-LIB from Rust

```rust
use nixie::solver::Context;

let mut ctx = Context::new();
let out = ctx
    .execute_script("(set-logic QF_LIA) (declare-const x Int) (assert (> x 0)) (check-sat) (get-model)")
    .expect("the script executes");
assert_eq!(out[0].trim(), "sat");
```

`Context` is also drivable command by command (`declare_const`, `assert`,
`push`, `pop`, `check_sat`, `get_assertions`, `set_option`, `get_option`,
`get_info`); the responses are SMT-LIB strings. To parse a script without
executing it, `nixie::core::smtlib::parse_script(script, &mut tm)` returns
the `Command` list.

### 2.7 The one-liner API

```rust
use nixie::easy::{EasyResult, EasySolver};

let mut s = EasySolver::new();
s.int_var("x").assert_gt("x", 3).assert_lt("x", 7);
assert!(matches!(s.check_sat(), EasyResult::Sat));

let answer = EasySolver::check_sat_str("(check-sat)").unwrap();   // "sat"
```

`EasySolver` is a builder over `Solver` for small integer, real and Boolean
goals; it reports a reference to an undeclared variable as `EasyResult::Error`
instead of solving a formula with a constraint missing.

## 3. The command line

```sh
nixie problem.smt2              # SMT-LIB responses on stdout, diagnostics on stderr
nixie -i                        # a REPL
cat problem.smt2 | nixie        # standard input
nixie --preset thorough problem.smt2
nixie --dimacs problem.cnf      # DIMACS; --maxsat file.wcnf for MaxSAT
nixie --certified-mode problem.smt2
nixie --lsp                     # needs the `lsp` feature
```

The exit status is `0` when the input was processed to its end and `1` when
it could not be processed; an `(error …)` inside a script is a response, not
an exit. `-f json` gives a document per input; `--smtcomp` prints the verdict
lines only. The full contract is [`spec/system/cli.md`](../../../spec/system/cli.md).

## 4. SMT-LIB by example

Each block was run through `nixie` as written.

### 4.1 Integers and a model

```smt2
(set-logic QF_LIA)
(declare-const x Int)
(declare-const p Bool)
(assert (= p (> x 2)))
(assert p)
(check-sat)                    ; sat
(get-value (x (> x 3)))        ; ((x 3) ((> x 3) false))
(get-model)
```

### 4.2 Assumptions

```smt2
(set-logic QF_UF)
(declare-const p Bool)
(assert (not p))
(check-sat-assuming (p))       ; unsat
(get-unsat-assumptions)        ; (p)
```

### 4.3 Named assertions and the core

```smt2
(set-option :produce-unsat-cores true)
(set-logic QF_LIA)
(declare-const x Int)
(assert (! (> x 1) :named a))
(assert (! (< x 0) :named b))
(assert (! (> x 5) :named c))
(check-sat)                    ; unsat
(get-unsat-core)               ; (b c)
```

### 4.4 A declared logic is checked

```smt2
(set-logic QF_LIA)
(declare-const x Int)
(assert (> (sin x) 2))
; (error "unsupported: asserted formula violates the declared logic QF_LIA:
;         nonlinear arithmetic not allowed in this logic")
```

Leave the logic out, or use `ALL`, when the formula mixes theories.

### 4.5 Sets and sequences

```smt2
(set-logic ALL)
(declare-const s (Set Int))
(assert (= (set.card s) 3))
(assert (set.member 4 s))
(assert (set.member 5 s))
(assert (not (set.member 6 s)))
(check-sat)                    ; sat
(get-value (s (set.card s)))   ; ((s (set.union (set.union (set.singleton 4) (set.singleton 5)) (set.singleton 0))) ((set.card s) 3))

(declare-const q (Seq Int))
(assert (= (seq.len q) 2))
(assert (= (seq.nth q 0) 7))
(check-sat)                    ; sat
(get-value (q (seq.nth q 1)))  ; ((q (seq.++ (seq.unit 7) (seq.unit 0))) ((seq.nth q 1) 0))
```

### 4.6 Datatypes

The declaration grammar wraps every constructor, nullary ones included, in
its own parentheses – `(declare-datatypes ((List 0)) (((nil) (cons …))))`:

```smt2
(set-logic QF_DT)
(declare-datatypes ((List 0)) (((nil) (cons (head Int) (tail List)))))
(declare-const l List)
(assert (not (= l nil)))
(assert (= (head l) 7))
(check-sat)                    ; sat
(get-value (l (head l)))       ; ((l (cons 7 nil)) ((head l) 7))
```

### 4.7 Transcendentals

```smt2
(set-logic QF_NRT)
(declare-const x Real)
(assert (> (sin x) 2))
(check-sat)                    ; unsat   (an exact refutation)
```

```smt2
(set-logic QF_NRT)
(declare-const x Real)
(assert (= (+ (* (sin x) (sin x)) (* (cos x) (cos x))) 1))
(assert (> x 0))
(check-sat)                    ; delta-sat (a δ-satisfiability witness, never "sat")
```

The δ is `(set-option :delta 0.001)`. See [`transcendental.md`](transcendental.md).

### 4.8 Finite fields

```smt2
(set-logic QF_FF)
(declare-const x (_ FiniteField 7))
(assert (= (ff.mul x x) #f2m7))
(check-sat)                    ; sat
(get-value (x))                ; ((x #f3m7))
```

## 5. What is decided, what is `unknown`

- **Quantifier-free** logics over the theories of
  [`spec/system/theories.md`](../../../spec/system/theories.md) are decided
  where a decision procedure exists for the fragment; a formula outside a
  fragment answers `unknown` rather than being approximated.
- **Quantifiers** are handled by instantiation (MBQI and e-matching) and are
  not decidable in general: [`quantifiers.md`](quantifiers.md).
- **`unknown` is honest**: the reason is in `(get-info :reason-unknown)`.
- For a verdict you need to rely on, `--certified-mode` /
  `SolverConfig::certified()` accepts an answer only after an independent
  check: [`certified-mode.md`](certified-mode.md).

## 6. Next

- The per-theory guide: [`theory-guide.md`](theory-guide.md).
- Writing a theory or a tactic: [`custom-theory.md`](custom-theory.md).
- Performance and pitfalls: [`performance.md`](performance.md),
  [`pitfalls.md`](pitfalls.md).
- Migrating from Z3: [`migration-from-z3.md`](migration-from-z3.md).
- The web package: [`wasm/`](wasm/).
