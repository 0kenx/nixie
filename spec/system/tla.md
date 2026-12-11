# The TLA+ front end: `nixie-tla-syntax`, `nixie-tla`, `nixie-tla-check`

**Scope.** A pure-Rust TLA+ toolchain on the solver: the surface syntax,
the KerA kernel and the lowering to it, and bounded model checking with
the `nixie-tla` binary. No JVM, no `tla2tools.jar`, no FFI: the same rule
as the solver core. The acceptance bar of the front end is *parity*: every
specification Apalache accepts, Nixie accepts, with the same verdict.

## 1. The three crates

| Crate | Shall own | Depends on |
|---|---|---|
| `nixie-tla-syntax` | the lexer, the operator table (fixity, precedence ranges, associativity), the recursive-descent/Pratt parser with spans on every node, the surface AST, level checking (constant, state, action, temporal), `EXTENDS` loading, the `SPECIFICATION` reading of `behavior`, and the TLC `.cfg` reader | nothing in the workspace |
| `nixie-tla` | the two-level IR: the KerA kernel (`kera`: a closed enum of kernel constructs, `Temporal`, names and references), the lowering (`lower`) of the surface tree to it, the type system and inference (`types`: the Snowcat-style inference), the evaluator (`eval`) and the value language | `nixie-tla-syntax` |
| `nixie-tla-check` | the encoding of kernel terms into the solver (`encode`, `arena`, `sorts`, `SetEncoding`), bounded model checking (`bmc`: `Bmc`, `Outcome`, `Roles`), frames, temporal properties (`temporal`: lasso encoding), fairness (`fairness`), the unbounded proofs (`prove`: the explicit state graph; `progress`: the ranking function), traces and the ITF counterexample format (`trace`, `itf`) | the two above, `nixie-core`, `nixie-solver`, `nixie-spacer`, `nixie-time` |

Only the kernel is ever encoded; everything downstream matches on the
closed kernel enum, so a construct that is not lowered breaks compilation
rather than slipping through a catch-all.

## 2. The parser

1. **Hand-written.** No parser generator; a recursive-descent parser for
   units and a Pratt parser for expressions, with the junction-list rule
   (the one layout-sensitive part of TLA+) decided in the parser.
2. **Operator precedence is a range, not a level**: the table gives each
   operator a minimum and a maximum precedence and its associativity, and
   the parser resolves each use by its context, as TLA+'s grammar requires.
3. **Every error carries a span** (`Span`, `Pos`) and a kind (`ErrorKind`);
   a parse error is never a silent recovery that drops a conjunct.
4. **Levels** are checked: a constant-level expression where a state-level
   one is required is an error at the node, and so on upward
   (`LevelReport`).
5. **Modules**: `EXTENDS` is followed transitively (`Loader`,
   `LoadedSpec`), with the standard modules available to the loader.
6. **PlusCal** is translated to TLA+ before parsing of the kernel
   (`pcal`).

## 3. The kernel and the lowering

1. The lowering reduces the surface tree to KerA: desugaring, inlining of
   definitions, constant folding, the reduction to the kernel's constructs
   (Keramelizer's role in Apalache), priming, and the generation of the
   verification conditions. A construct the lowering cannot reduce is an
   error naming it, never an unchecked placeholder.
2. The type system infers a type for every kernel expression (`Inference`,
   `Ty`); an ill-typed specification is rejected with the expression and
   the two types named. Types drive the encoding: integers to the integer
   theory, enumerations to finite sorts, sets to the set encoding, functions
   and sequences to arrays and the native sequence terms.
3. The evaluator interprets kernel expressions on concrete values
   (`Evaluator`, `Value`) for constant expressions and for the initial
   state.

## 4. Bounded model checking

1. **A run** (`nixie-tla <check|simulate> … SPEC.tla`) reads the module,
   an optional `.cfg` (`--config`; read only when named, as Apalache's
   default since 0.25.0), the roles (`--init`, `--next`, `--inv`,
   `--cinit`, `--temporal`), the bound (`--length`), and checks invariants
   and deadlocks in one pass, then one pass per temporal property. A
   command-line option overrides the file's value with a warning.
2. **The verdicts**: `0` – no counterexample within the bound; `12` – a
   counterexample found, written as `violation<N>.itf.json` under
   `--out-dir`; `75` – a construct that could not be evaluated, named;
   `120` – a type error; `150` – a parse error; `255` – anything else.
   "No counterexample within the bound" is not a proof of safety.
3. **A counterexample is a trace**: a finite sequence of states, each a
   mapping of the variables to values, that satisfies `Init`, every
   `Next` step and the violated invariant at its last state. The trace
   SHALL be checked against the specification's kernel before it is
   written; a trace that does not decode to a behaviour is a defect.
4. **The SMT oracle's `unknown` is the checker's**: a per-query budget
   (`--max-conflicts`) or an undecided query makes the run end with the
   exit code of "could not be evaluated" naming the query, never with a
   verdict the oracle did not give.
   The checker reads no solver environment: a solver knob reaches it only
   through its own typed configuration, as `--sat-relevancy=N` carries the
   SAT core's relevancy search (`0` the plain search, the default; `2` a
   partial assignment the theories and the model builder read – a study
   arm, whose refusals are `unknown`, never a wrong verdict).
5. **Temporal properties** (`--temporal`) are checked with a lasso
   encoding over the specification's transition relation `[Next]_v = Next
   \/ UNCHANGED v` – the stuttering step included, as TLA+'s behaviours
   may stutter forever in any state; the counterexample line says when the
   loop stutters. `--no-stutter` builds the lasso over `Next` alone, as
   Apalache does, and every answer it gives names that semantics. A
   counterexample is a lasso (a finite prefix and a cycle); no lasso within
   the bound is not a proof. Fairness conjuncts (`WF`, `SF`, per-process)
   in `SPECIFICATION` are assumed for a temporal property and a lasso is
   reported only when it is a behaviour of the full specification: a
   stuttering loop where the action is enabled is unfair; a fairness clause
   that cannot be assumed faithfully is declined by name. Invariants and
   deadlocks are checked on the safety fragment.
6. **The state invariants are proved by k-induction when they can be**
   (Sheeran, Singh, Stålmarck, FMCAD 2000): the bounded sweep is the base
   case, and at each depth `k` it has checked, the inductive step asks
   whether `k` transitions out of *any* state satisfying the invariants
   and the state constraints, over pairwise distinct states, end in a
   violating one. `Unsat` is the proof that no counterexample of any
   length exists; the sweep stops there and the run says which `k` proved
   it, beside the bound's own line. A refuted or undecided step changes
   nothing: the sweep goes on to the bound as before, under a step budget
   of its own. The step is asked for state invariants only (not action or
   trace invariants, not a lasso), on the first query of a run, and with
   every assumption encoded; the deadlock search and the length question
   run to the bound regardless.
7. **The invariant sweep searches the cone of the state invariants**
   (issue #157; Clarke, Grumberg, Peled, *Model Checking*, the cone of
   influence). A variable the invariants do not read, and that nothing in
   their cone reads in `Init` or `Next`, cannot change their verdict, and
   is left out of both: an atom is kept when it reads a name of the cone,
   a conjunct that reads none is left out, and a disjunct that reads none
   takes the whole disjunction with it (taken, it says nothing about the
   cone). Every behaviour of the specification, read on the cone, is a
   behaviour of the slice, so an `Unsat` of the sweep is the
   specification's own. A `Sat` is a candidate: before anything is
   reported, the specification is asked about it, with the cone's values
   pinned. Anything but `Sat` there – the candidate was the slice's
   freedom (a disjunct the cone never sees, which the specification can
   take only so often), or the query could not be settled – and the slice
   is dropped for the run and the sweep starts over on the specification,
   with every depth's query in the incrementally learned context it always
   had. The same happens when a query over the slice comes back undecided.
   The slice is searched for state invariants only, on the first query of a
   run, and never by the deadlock search, the length question or the
   replay; a counterexample carries every variable at every step. The run
   says on stderr how many state variables were left out.
8. **Deadlocks**: looked for by default, not under `--temporal` unless
   `--deadlock` is given. A step is a deadlock when *no* reachable state
   at it has a successor (Apalache's reading, its own issue 712). Before
   any query over the unrolling, the checker **walks** the specification
   (issue #157): from the state it stands in – its values, and the
   constants of its first model, pinned – it asks for a successor, a
   disjunct of `Next` drawn by `--seed` first and the whole action when
   that one is not enabled, and steps into one. `--length` steps make a
   behaviour of the full length, every state on it but the last with a
   successor: no step before the bound is a deadlock. The walk is believed
   only when the evaluator replays it (`Init`, `Next`, the assumptions and
   the constraints), and is abandoned when it dead-ends, cannot settle a
   step within its budget or does not replay – a dead end on one path says
   nothing about the others. Then, as before, a satisfiable prefix of the
   full length precedes the per-step scan; the scan runs only when no
   behaviour is established, and locates the first step nothing continues
   from. When the walk established none, the deadlock queries are exactly
   the ones that ran before it existed.
9. **Simulation** (`simulate`) runs `--max-run` random runs of `--seed`,
   writing `example<k>.itf.json` with `--output-traces`.
10. **Determinism**: the same module, options and seed produce the same
   verdicts and the same counterexamples, and the same walk; the clock is
   read through `nixie-time`.
11. **The unbounded question** (`--prove`, with a temporal property): the
   reachable states are enumerated through the solver and exhaustively
   searched for a fair cycle violating the property. The outcome `PROVED`
   (exit `0`, its own outcome line, the state count stated) means the
   property holds of **every** behaviour; it rests on the state space being
   finite and completely enumerated within `--max-states`, on every
   `Unsat` the enumeration proved, on each frame's containment asked of
   every concrete state, and on the fairness facts being agreed by the
   solver and the evaluator. A fair violating lasso found is a counterexample
   (exit `12`), verified like any other. Anything the proof cannot establish
   – a state space past the budget, a value that cannot be pinned, a
   disagreement, an undecided query – is `Unknown`, never a proof.
12. **The unbounded question by a ranking function** (`--prove=ranking`,
    with a temporal property of the form `[](p => <> q)` – `p ~> q` as
    TLA+ writes it, `[]<>q` or `<>q` – and a `WF`/`SF` clause in force):
    the progress rule for the property under that fairness shall hold by a
    ranking function. Each condition of the rule – bounded below wherever
    the property is pending, descending on every step of the fairness
    action, never rising on any other step, the pending condition kept
    unless `q` is reached, the action enabled wherever the property is
    pending – is a safety property of `Init /\ [][Next]_v` and shall be
    proved by `nixie-spacer` (PDR over the clause system whose predicate is
    the invariant; a step condition of a system whose state is a step); no
    invariant shall be supplied or assumed. The function is searched over
    the linear combinations of the model's integer variables, integer
    constants and set cardinalities. Every frame's containment is itself a
    condition of every reachable state. The outcome `PROVED` (exit `0`,
    its own outcome line) names the function and the fairness it rests
    on; a property outside the shape, a fairness clause whose guard the
    assumptions do not imply, a refuted or undecided condition is
    `Unknown` with the condition named – never a proof. No counterexample
    is searched for: a property that does not hold is, to this proof,
    `Unknown`, and the bounded `--temporal` search or `--prove` finds its
    counterexample.

13. **The server** (`nixie-tla server [--port=N] [--address=A]`, built with
    the crate's `server` feature): Apalache's command executor,
    `shai.cmdExecutor.CmdExecutor` over gRPC, on port 8822 by default, with
    the gRPC reflection service a client discovers it by (Quint's does).
    `run(CmdRequest { cmd, config })` takes a JSON configuration whose
    source is **in memory** (`input.source = { type: "string", format,
    content }`); a configuration that names a file is refused with
    `INVALID_ARGUMENT`, as Apalache refuses it. `PARSE`, `TYPECHECK`, `TLA`
    and `CHECK` act on **TLA+ text**: `CHECK` is a bounded check of the
    configuration's `checker` roles with the CLI's outcomes, and a
    violation is a `PASS_FAILURE` whose data is `{ pass_name:
    "BoundedChecker", error_data: { checking_result, counterexamples,
    nerrors } }` with the ITF traces – replayed, as every trace is. `TLA`
    returns the text that parsed. Quint source (`format: "qnt"`) is
    refused by name: the Quint front end is a separate piece of work, and
    a translation this server does not have shall not be guessed at. A
    command that cannot decide reports `Unknown` in the failure's data,
    never a verdict.

## 5. The encoding

1. Sets, functions, sequences, tuples, records, the standard operators and
   the temporal operators of the kernel each have one encoding into the
   solver's terms, selected by type (`sorts::sort_of`); the encoder owns an
   arena (`arena`) of members, set cells and values.
2. The encoding is exact: a satisfying assignment of an unrolling step
   decodes to a state that satisfies the kernel's transition relation,
   which the trace check of §4.3 establishes before a counterexample is
   reported.
3. Native `Seq T` values and the front end's own datatype representation
   of sequences are distinct representations with no implicit cast; an
   adapter between them is explicit ([`theories.md`](theories.md) §10).
6. **Frames** (`frames`): a set-valued state variable's candidate
   universe shall include every member of every value the variable may
   take at any step. `Init`'s assignments and the transition's are read
   together, to a fixpoint; a variable read through another's assignment
   contributes that variable's universe; a variable assigned by
   `v \in S` whose members are sets takes the members of `S`'s members,
   and one assigned by `v \in SUBSET T` the members of `T`. An
   assignment or a member the analysis cannot read leaves the variable
   unframed – it declines as before, never with a partial universe. A
   candidate is offered to a quantifier guarded by membership in the
   variable's own term, so an over-approximate universe adds candidates
   and never removes a behaviour.
