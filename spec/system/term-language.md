# The term language: `nixie-core`

**Scope.** Sorts, terms and their interner; the SMT-LIB lexer, parser and
printer; the rewrite engine; the tactic framework; e-matching; model
values; arithmetic quantifier elimination; the environment snapshot and the
`no_std` shims. The crate is the term language every other crate speaks
and owns no search.

## 1. Scope rule

A public module of `nixie-core` SHALL have a caller in another crate or a
stated reason to exist in its module documentation; the crate's scope
paragraph in `lib.rs` SHALL be kept true by deletion (ADR
[0005](../ADRs/0005-core-scope.md)). The modules below are the scope.

## 2. Sorts

1. `SortManager` owns the sorts; a `TermManager` owns one as its `sorts`
   field. `SortKind` covers `Bool`, `Int`, `Real`, `String`, `BitVec`,
   `FloatingPoint`, `Set`, `Bag`, `Array`, `RoundingMode`, `Seq`, the
   finite-field sorts, datatypes and uninterpreted sorts, with the
   parametric ones interned on their parameters.
2. `Bool`, `Int` and `Real` SHALL be pre-allocated; every other sort is
   interned on demand, so two sorts with the same structure are the same
   `SortId`.
3. A sort's well-formedness SHALL be checked where it is built; a
   parametric sort with an ill-formed parameter (a finite-field sort whose
   order is not a prime or a prime power, a datatype with no constructor)
   is an error, never a value.

## 3. Terms

1. **Hash consing.** `TermManager::mk_*` interns every term: two terms with
   the same kind, sort and children are the same `TermId`. The interning
   key and hash SHALL be structural (kind, sort, children), so a term
   survives the rebuild of the manager's tables unchanged.
2. **Immutability.** A `TermId` denotes one term for the life of its
   manager; nothing mutates a term.
3. **Well-typedness.** A builder whose result's sort depends on its
   operands' sorts (arithmetic, bit-vector width, `select`, `seq.nth`,
   sequence concatenation, field arithmetic) SHALL check every operand and
   return `Result`; an ill-typed application is an error, never a term of a
   guessed sort. Mixed-width bit-vector operands are rejected where SMT-LIB
   requires equal widths.
4. **Iterative walks.** Every traversal that recurses on term structure in
   production code – parser, printer, substitution, evaluation, the `Drop`
   and `Clone` and equality impls of the public enums – SHALL run on an
   explicit heap stack, so that term depth is bounded by memory, not by the
   call stack.
5. **SMT-LIB semantics live in the builders.** `div`, `mod`, `divisible`,
   the total order on integers and rationals are the standard's; the
   integer division semantics are `nixie_math::rational::{div_euclid,
   mod_euclid}` ([`foundations.md`](foundations.md) §2.2).
6. **Sequences are native terms.** `SortKind::Seq(element)` and
   `TermKind::Sequence` are sorted AST nodes, not strings, uninterpreted
   applications or datatypes ([`theories.md`](theories.md) §10).
7. **Bit-vector values are arbitrary precision.** A bit-vector value
   (`ModelValue`) carries an arbitrary-precision unsigned bit pattern with
   its width; widths beyond a machine word are exact.

## 4. The SMT-LIB front end

1. **The lexer** is hand-written; a character that can neither start nor
   continue a token is consumed with an error, never yielding a zero-width
   token.
2. **The parser** is a recursive-descent parser over the command grammar
   and an iterative one over term structure. It produces the `Command`
   enumeration of [`smtlib.md`](smtlib.md) or an error. It SHALL NOT skip a
   construct it does not understand: an unrecognized top-level command is
   `Command::Unsupported(name)`, which the consumer reports, and a command
   in term position is an error.
3. **Recursive definitions** (`define-fun-rec`, `define-funs-rec`) parse
   to one variant, `DefineFunsRec`. The parser registers each defined name
   as an ordinary declared function and never expands the body. A consumer
   that cannot solve recursive definitions SHALL answer `unknown` or
   error; dropping the defining equations is a weaker problem and a
   wrong `sat`.
4. **Annotations** are carried, not discarded: `:named` on an assertion
   yields `Command::AssertNamed` so the name reaches unsat-core tracking;
   `:pattern` and `:no-pattern` reach the quantifier instantiation engine.
5. **The printer** writes terms back in SMT-LIB concrete syntax that the
   parser reads again as the same term, with user symbols preserved.
6. **Extension commands** are registered in the parser and in the
   `Command` enumeration: the finite-state-machine surface of
   [`smtlib.md`](smtlib.md) §5 is the precedent.

## 5. The rewrite engine

1. Rewriting is equisatisfiable: a rewrite SHALL preserve the theory
   semantics of the term it replaces, in every model.
2. Constant folding SHALL be exact: arithmetic on integers and rationals in
   arbitrary precision, bit-vectors modulo their width with arbitrary-
   precision intermediates, floating-point constants through the exact
   rational-to-FP rounding of the theory ([`theories.md`](theories.md) §8).
3. Rewriting is terminating and confluent on the ground fragment by
   construction of the rule set; a rule that may loop carries an explicit
   budget and leaves the term unchanged when the budget is spent.
4. The rewriters are `nixie_core::rewrite`'s: ground arithmetic, Boolean,
   bit-vector, array, string and sequence simplification.

## 6. Tactics

1. A tactic implements `nixie_core::tactic::Tactic`: `name`, `apply(&Goal)
   -> Result<TacticResult>`, `description`. `TacticResult` is
   `Solved(verdict)`, `SubGoals(goals)`, `NotApplicable` or `Failed(reason)`.
   A tactic SHALL NOT mutate the goal it is given.
2. A tactic that needs the term manager implements `ManagedTactic`, whose
   `apply_mut` takes `&mut TermManager`; the registry keeps both kinds.
3. The combinators `ThenTactic`, `OrElseTactic` and `RepeatTactic` compose
   tactics; a registry (`nixie_core::tactic::registry::TacticRegistry`,
   empty when built, populated with the built-ins by `default_registry()`)
   resolves a name to a tactic (`create`, `create_managed`) and lists the
   names it holds (`names`, `managed_names`).
4. The registry's names are `simplify`, `aggressive-simplify`,
   `propagate-values`, `ctx-solver-simplify`, `solve-eqs`, `elim-uncnstr`,
   `tseitin-cnf`, `nnf`, `ackermannize`, `bit-blast`, `lia2card`, `nla2bv`,
   `pb2bv`, `bvarray2uf`, `arith-bounds`, `factor`, `fm`, `split` and
   `skip`. The quantifier tactics (Skolemization, instantiation, universal
   elimination) and model-based projection are tactic types of the module
   without a registry name; the orchestrator reaches them directly. A
   tactic SHALL return `NotApplicable` when it does not apply; it SHALL NOT
   return a sub-goal equivalent to its input and claim progress.
5. `ast::normal_forms::to_cnf_tseitin` is the one Tseitin encoder of the
   term language: equisatisfiable, linear in the DAG, with a definition per
   shared sub-term. The SAT-side encoder of the orchestrator
   ([`solver.md`](solver.md) §4) is its own, scope-aware implementation;
   the two agree on the clauses of a ground Boolean term.

## 7. E-matching and quantifier elimination

1. `nixie_core::ematching` compiles `:pattern` annotations and inferred
   triggers into code trees and matches them against the current
   assignment's E-graph; it is the engine the solver's quantifier
   instantiation drives ([`solver.md`](solver.md) §7).
2. Trigger inference SHALL consider only heads that are uninterpreted
   function applications or theory functions with a documented trigger
   rule; a loop-producing inferred trigger is not a trigger.
3. `nixie_core::qe::QeLiteSolver` is the engine behind the wasm
   `quantifier_elimination` API. It eliminates by equivalence-preserving
   rewrites only – an unused variable is dropped, a definitional equality
   is substituted (`∃x.(x = t ∧ φ) ≡ φ[x := t]`), `x`-free operands are
   distributed out – and decides no arithmetic fragment. A variable no rule
   removes is returned uneliminated, never guessed.

## 8. Models and values

1. `nixie_core::model::Value` and `ast::ModelValue` are the value types:
   Boolean, integer, rational, bit-vector (arbitrary precision, §3.7),
   algebraic real, string, finite-field element, datatype value, sequence,
   set, bag, and an "other" for sorts the value language does not model.
2. Evaluation of a ground term under a value assignment is exact and
   iterative; evaluation of a term containing an operator the evaluator
   does not know returns `None`, never a default.
3. The solver's model interface is `TermId`-based and lives in
   `nixie-solver` ([`solver.md`](solver.md) §6); the core's value API is its
   value language.

## 9. Process-wide services

1. **The environment snapshot.** `nixie_core::env::{get, get_os, is_set}`
   – `nixie_base::env`, re-exported ([`foundations.md`](foundations.md)
   §1.4) – read a snapshot of the whole environment captured on the first
   lookup. No other site in a library crate reads the environment; `just
   env-gate` fails on one (ADR [0007](../ADRs/0007-env-snapshot-tracing.md)).
   Without an operating system every lookup answers *unset*.
2. **`no_std` shims.** `nixie_core::no_std` provides `OnceLock`, `Mutex`
   and the atomics the library crates use in a build without `std`, with
   the `std` types' semantics (`nixie_base::no_std`), and `F64Ext`
   (`nixie-math`); a library crate uses them instead of the `std` types so
   that it compiles in both configurations.
3. **Streams.** The crate writes to no stream: `#![deny(clippy::print_stdout,
   clippy::print_stderr)]` at its root, diagnostics as `tracing` events.
4. **`unsafe`.** `#![deny(unsafe_code)]` at the crate root.
5. **Features.** `std` (default) selects the operating system; `scripting`
   (default) compiles the Rhai-based custom tactics; `property-tests`
   (default) compiles the property-based suites. A consumer that only
   encodes goals builds with `default-features = false, features = ["std"]`
   and keeps the scripting runtime's licence out of its graph.
