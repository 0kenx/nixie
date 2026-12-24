# The SMT-LIB surface

**Scope.** What a script may say to Nixie and what it hears back: the
commands, the options, the logics, the responses and the departures from
the standard. The parser is `nixie-core`'s; the executor is
`nixie_solver::Context`; the CLI, the wasm binding and the tools all go
through the two.

## 1. Standard

1. The surface follows SMT-LIB 2.7 (the language standard, the theories of
   Ints, Reals, FixedSizeBitVectors, Arrays, FloatingPoint, Strings, Sequences,
   Datatypes and the logic catalog). Every departure from it is listed in
   §8 and nowhere else.
2. **Nothing is silently dropped.** A construct the parser does not
   understand is an error; a command it does not recognize is
   `Command::Unsupported(name)`, which the executor reports as
   `unsupported (command name)`. A script that contains a mistake in term
   position never "succeeds" by doing nothing.

## 2. Commands

| Command | Behaviour |
|---|---|
| `set-logic`, `set-option`, `get-option`, `set-info`, `get-info` | §3, §4 |
| `declare-sort`, `define-sort` | uninterpreted sorts and sort aliases; a sort arity is checked at every use |
| `declare-const`, `declare-fun` | declarations; a redeclaration of a name with a different sort is an error |
| `define-fun` | a macro: expanded at use, never an assertion |
| `define-fun-rec`, `define-funs-rec` | recursive definitions, solved under fuel by the recfun driver ([`solver.md`](solver.md) §7.6) |
| `declare-datatype`, `declare-datatypes` | algebraic datatypes (§8.1) |
| `assert` | pushes an assertion onto the stack; `:named` on the top-level term makes it a named assertion for cores |
| `check-sat` | the verdict of the current assertion stack |
| `check-sat-assuming (t…)` | the verdict under the assumption literals, scoped to this check |
| `get-consequences (a…) (t…)` | the literals among `t…` entailed by the assertions together with `a…`; an incomplete consequence finder returns a subset, never a non-consequence |
| `get-model`, `get-value (t…)`, `get-assignment` | the model, the values of terms under it, the polarities of named Booleans; each requires a preceding `sat` |
| `get-unsat-core`, `get-unsat-assumptions` | the named assertions and assumptions of the last refutation ([`solver.md`](solver.md) §8) |
| `get-assertions` | the assertions in force |
| `get-proof` | the proof of the last `unsat` in the enabled format, or an error when none was produced |
| `push`, `pop`, `reset`, `reset-assertions` | scopes ([`solver.md`](solver.md) §4) |
| `echo`, `exit` | `echo` prints its string; `exit` ends the script |
| `simplify` | Z3's extension: prints the simplified term |
| `declare-fsm`, `fsm.initial`, `fsm.accepting`, `fsm.transition`, `fsm.accepts` | Nixie's extension: guarded finite automata (§5) |

Rules:

1. A command that needs a precondition the script has not established (a
   `get-model` after `unsat`, a `get-unsat-core` after `sat`,
   `get-unsat-assumptions` after anything but an `unsat`
   `check-sat-assuming`) is an error that names the precondition; it is
   not an empty answer. The `produce-*` options tell the solver what to be
   ready to produce; they do not make available a result it does not have.
2. A response is printed on the standard output, one SMT-LIB datum per
   command, in order. Diagnostics never share that stream.
3. Every command is accepted in a script and on the interactive prompt
   alike; the REPL executes command by command.

## 3. Options

1. **Enforced options** – each changes the solver's behaviour:
   `:produce-unsat-cores`, `:produce-proofs`, `:print-success`,
   `:certified-mode`,
   `:timeout` (milliseconds), `:max-conflicts`, `:max-decisions`,
   `:mbqi-max-rounds`, `:max-bv-embedded-checks`, `:theory-mode` (`lazy` or
   `eager`), `:simplify`, `:random-seed` (a non-negative integer),
   `:delta`, `:trans-max-branches`, `:trans-max-propagations`.
2. **Recorded options** – every other `set-option` is recorded so that
   `get-option` returns what the user set, and has no effect; the
   documentation of the registry ([`configuration.md`](configuration.md) §4)
   lists which are which. An option that would be recorded with an invalid
   value for an enforced option (a non-numeric `:timeout`) is recorded and
   not enforced.
3. `get-option` returns `false` for a `produce-*` option that was never
   set (`:produce-models` and `:produce-assignments` are recorded: models
   and assignments are produced on request), and the default for `:delta`,
   `:trans-max-branches` and `:trans-max-propagations`.
4. `:certified-mode` set by the input cannot turn off a mode the embedding
   required with `Context::require_certified_mode`.

## 4. Infos

`get-info` answers `:name` (`nixie`), `:version`, `:authors`,
`:error-behavior` (`continued-execution`), `:reason-unknown` after an
`unknown` (the budget or gap that ended the check, or the certification
failure), and `:all-statistics`. Another keyword is an error.

## 5. Extension: guarded finite automata

The finite-state-machine constraints of
[`extension-points.md`](extension-points.md) §5 have an SMT-LIB command
surface, by the precedent of Z3's `declare-rel`/`rule`:

- `(declare-fsm name states alphabet)` declares an automaton with states
  `0..states-1` and symbols `0..alphabet-1`;
- `(fsm.initial name state)`, `(fsm.accepting name state)` (repeatable);
- `(fsm.transition name from to label guard)` adds a transition that
  exists exactly when the Boolean `guard` is true; `label` is a symbol or
  `eps`;
- `(fsm.accepts name (word…))` binds a Boolean constant that is true
  exactly when the automaton accepts the word.

The acceptance constraint is lowered to the explained graph propagator
and explained by cuts; it is not a new theory sort.

## 6. Not part of the surface

`minimize`, `maximize`, `assert-soft`, `get-objectives`, `apply`,
`declare-tactic`, `declare-rel`, `rule`, `eval`, `declare-map` and every
other non-standard command of other solvers are reported as unsupported
commands. (`assert-partition A/B` is read by the CLI's interpolation mode
before the script reaches the parser; it is a mode directive, not a
command of the language, and an error elsewhere.) Optimization over SMT formulas is a library, server and wasm API
([`solver.md`](solver.md) §11); MaxSAT is the WCNF path
([`optimization.md`](optimization.md) §1).

## 7. Logics

1. A logic name is one of the SMT-LIB 2.7 catalog or one of Nixie's:
   `QF_FF` (prime finite fields), `QF_UFFF` (with uninterpreted functions),
   `QF_NRT` (transcendentals), `QF_LIRA` (mixed integer and real linear
   arithmetic), `QF_SLIA`, `QF_SNIA`, `QF_BVFPLRA`, `QF_BVFP`, `QF_FPBV`,
   `QF_FPLRA`, `QF_UFBVFP`, `QF_UFBVDT`, `QF_UFBVDTLIA`, `QF_UFBVDTNIA`,
   `QF_UFBVDTNIRA`, `QF_UFDT`, `QF_UFDTLIA`, `QF_UFDTLIRA`, `QF_UFDTNIA`,
   `QF_UFFP`, `QF_UFFPDTNIRA`, `UFBV`, `UFBVFP`, `UFBVDT`, `UFBVDTLIA`,
   `UFBVDTNIA`, `UFBVDTNIRA`, `UFDT`, `UFDTLIA`, `UFDTLIRA`, `UFDTNIA`,
   `UFDTNIRA`, `UFFPDTNIRA`, `UFNIA`, `UFNIRA`, `UFIDL`; or `ALL`.
2. A name outside the catalog is rejected: `(error "unsupported:
   set-logic: unknown logic '…'")`.
3. A declared closed logic is a contract over the input language
   ([`solver.md`](solver.md) §2): an assertion outside it is rejected at
   `assert` time with the offending construct and the logic named.

## 8. Departures from the standard

### 8.1 Datatype declarations

`declare-datatypes` follows the standard's shape
`(declare-datatypes ((S arity) …) (group …))` with one difference: every
constructor of a group is written in its own parentheses, a nullary one
included –

```smt2
(declare-datatypes ((List 0)) (((nil) (cons (head Int) (tail List)))))
(declare-datatypes ((Tree 0)) (((leaf) (node (left Tree) (right Tree)))))
```

The standard's bare nullary constructor (`(nil (cons …))`) is not
accepted. Parametric datatypes (`par`) are not accepted.

### 8.2 `delta-sat`

A satisfiable `QF_NRT` goal is answered `delta-sat`, not `sat`
([`theories.md`](theories.md) §12).

### 8.3 Finite fields

`(_ FiniteField p)`, `(_ BinaryField k)`, `ff.add`, `ff.mul`, `ff.neg`,
`ff.bitsum` and the literal `#f<v>m<p>` follow CVC5's surface
([`theories.md`](theories.md) §11).

### 8.4 Responses outside the standard

`unsupported (command name)` for an unrecognized command (Z3's observable
behaviour), and `; stats:` comment lines before the verdict when
statistics are enabled on the command line. Among them a `; bv-stats:` line
carries the embedded bit-vector engine's conflicts, decisions, propagations
and restarts: a second solver's counters, which `; stats:` does not include,
since on the lazy route and the eager dispatch that engine alone searches a
bit-vector goal.

## 9. Concrete syntax Nixie reads

- Numerals and decimals of arbitrary precision; hexadecimal `#x`, binary
  `#b`; bit-vector literals of matching width; string literals with
  escapes; `(_ bv n w)`; `(_ FloatingPoint eb sb)` and `fp`, `(_ NaN eb sb)`,
  `(_ +oo eb sb)`, `(_ -oo eb sb)`, `(_ +zero eb sb)`, `(_ -zero eb sb)`;
  `RoundingMode` literals; field literals (§8.3); quotations and
  annotations `(! t :attr …)`; `let`, `forall`, `exists`, `ite`;
  `define-fun` expansions.
- Sort checking is at parse time for every operator with a fixed signature
  and at build time for the parametric ones; an ill-sorted application is
  an error naming the operator and the two sorts.
