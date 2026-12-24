# The TLA+ front end: `nixie-tla-syntax`, `nixie-tla`, `nixie-tla-explicit`, `nixie-tla-check`

**Scope.** A pure-Rust TLA+ toolchain on the solver: the surface syntax,
the KerA kernel and the lowering to it, and bounded model checking with
the `nixie-tla` binary. No JVM, no `tla2tools.jar`, no FFI: the same rule
as the solver core. The acceptance bar of the front end is *parity*: every
specification Apalache accepts, Nixie accepts, with the same verdict.

## 1. The four crates

| Crate | Shall own | Depends on |
|---|---|---|
| `nixie-tla-syntax` | the lexer, the operator table (fixity, precedence ranges, associativity), the recursive-descent/Pratt parser with spans on every node, the surface AST, level checking (constant, state, action, temporal), `EXTENDS` loading, the `SPECIFICATION` reading of `behavior`, and the TLC `.cfg` reader | nothing in the workspace |
| `nixie-tla` | the two-level IR: the KerA kernel (`kera`: a closed enum of kernel constructs, `Temporal`, names and references), the lowering (`lower`) of the surface tree to it, the type system and inference (`types`: the Snowcat-style inference), the evaluator (`eval`) and the value language | `nixie-tla-syntax` |
| `nixie-tla-explicit` | explicit-state checking (TLC's breadth-first search), the state graph and whoever is told it (`graph`), the search of a finite graph for a fair lasso (`lasso`), what the definitions of a check are for (`roles`), frames, the instances of fairness and a cycle held to them (`fairness`), the counterexample (`trace`), the embedded TLA+ library. It asks no solver, and a caller hands it the solver's answer (17) as a function | the two above, `nixie-base`, `nixie-time` |
| `nixie-tla-check` | the encoding of kernel terms into the solver (`encode`, `arena`, `sorts`, `SetEncoding`), bounded model checking (`bmc`: `Bmc`, `Outcome`, `Roles`), temporal properties (`temporal`: lasso encoding), fairness as the encoder has it (`fairness`), the unbounded proofs (`prove`: the state graph the solver enumerates; `progress`: the ranking function; `inductive`: the invariants a state search need not check), a model read back as a trace and the ITF counterexample format (`trace`, `itf`) | the three above, `nixie-core`, `nixie-solver`, `nixie-spacer`, `nixie-time` |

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
   state. Membership in a set constructor – `[S -> T]`, `SUBSET S`,
   `[a : S]`, `S \X T`, `Seq(S)`, a set operation or comprehension – is
   decided structurally, as TLC decides it, never by building the set.
4. A `RECURSIVE` operator (or one whose body names itself) has no finite
   inlining. For an evaluating consumer (`Lowerer::with_recursive_calls`)
   a call of one is kept as a call, `Kera::RecCall`, its body lowered once
   with its parameters free, and the evaluator runs it; elsewhere the
   inlining limit refuses it by name. A `LET RECURSIVE` operator is lowered
   once per entry of its `LET`, in the `LET`'s lexical environment, and
   reads the names bound around it where it is called; its value is never
   kept by its arguments alone. For the same consumers a `LET` of plain
   definitions is kept as bindings (`Kera::Let`,
   `Lowerer::with_let_bindings`), each value forced on its first use, as
   TLC's are, rather than inlined at every use. `ENABLED A` is likewise a kernel node,
   `Kera::Enabled`, for a consumer that answers it by enumerating `A`'s
   successors (`Lowerer::with_enabled`); a `LET` around it that `A` names
   SHALL be read there as it is defined, so that `p'` is `p`'s definition in
   `A`'s successor and not the value `p` has. The SMT encoder declines both by
   name. The call is kept through a module that extends the operator's own
   as well: a definition of an extended module is lowered in that module's
   scope (`Lowerer::lower_extended`), an instance with no substitution,
   and there a recursive operator is called as at the root, its body
   lowered once under the scope of the module that defines it. Under an
   instance's substitution (`WITH`) it is called too: the body is lowered
   once under the instance contexts the call was made in, as the call found
   them (`Lowerer::recursive_definitions`), under a key of its own per
   context (`Lowerer::rec_key`) – the call inside the body, met through the
   same contexts, is that definition's own. Inlined there, the operator
   expanded into itself until the inlining limit refused it: mitos's `Rows`
   instances `Capabilities`, whose `RECURSIVE Under` its `Revoke` reads, and
   its `Next` could not be lowered at all.
5. A temporal property's structure (`Temporal`) is read as TLC reads it:
   `F ~> G` is `[](F => <>G)`, and a bounded quantifier around a temporal
   formula, over a set the constants decide, is the conjunction
   (disjunction) of its instances. A quantifier over a set that depends on
   the state is refused by name. A bounded quantifier, or a `LET`, around a
   temporal formula is temporal by its body wherever it stands – as a
   conjunct of the property as at its top – and is expanded there: read as
   state-level, a conjunction holding one was lowered whole as a state
   formula, and met the `<>`.
6. A `SPECIFICATION` conjunct guarded by the configuration's constants –
   `Fair => WF_v(A)`, `IF Fair THEN … ELSE …` – is settled before it is
   classified (`safety_form_under`): the conjunct a true guard leaves, or
   nothing. A constant of a module read through an instance is what the
   instance puts in its place, the `WITH` or the same name where the
   `INSTANCE` is written; only the root's constants are the
   configuration's. Inside a quantified fairness clause a condition on the bound
   values (`IF p \in Leaders THEN WF_v(A(p)) ELSE WF_v(B(p))`) is decided
   per instance; one that reads the state is refused. A guard written as a
   disjunction with a formula of the constants – `~On \/ (WF … /\ SF …)`,
   `Flaky \/ WF_v(A)` – is the same clause (`c \/ F` is `~c => F`), its
   condition decided per instance; a left side with a fairness operator in
   it, or one that reads the state, is refused by name. Fairness reached
   through a named instance of no parameters – `K!Fairness`, where `K ==
   INSTANCE Kernel WITH th <- k_th, …` and `Kernel`'s `Fairness` is
   nothing but `WF`/`SF` – is a fairness conjunct of the formula, reported
   as the node `K!Fairness` itself: the checker that assumes it lowers each
   of its nodes through the instance, under the substitution
   (`nixie_tla_check::fairness`). A temporal member that is anything else –
   `Spec == Y!Spec`, a composition that behaves as the model it instances –
   is the behaviour formula itself, read through the instance: its
   conjuncts are classified in the instanced module, and the roles, the
   subscript and the fairness are lowered through `Y` (`RoleSource::through`,
   `FairnessClause::through`), through each of a chain where `Y!Spec` is a
   member of another. An **unnamed** `INSTANCE M WITH …` is a step of the
   same path (`unnamed_instance`): a `Spec`, or a property, that is `M`'s is
   read under the substitution, and is visible in a module that extends the
   one the instance is written in (`visible_definition`), unless the
   instance is `LOCAL`. Its steps are `UnnamedAction`, as TLC has them. A
   state-level member written in the formula (`I!Init /\ [][I!Next]_v`) is
   an initial predicate, and the steps are `I!Next`. A
   parameterised instance's member (`IM(y)!Spec`) is declined. A named
   instance is its module's own (`Lowerer::instance`): two modules may each
   name one `K`. So is every name read inside an instance: a definition, a
   function, an infix symbol or an unnamed instance's member of the
   instanced module or of one it extends comes before anything the root, or
   a binder or a `LET` around the use, calls the same
   (`Lowerer::ctx_resolve`, `INSTANCE_BOUNDARY`), and an operator given for
   a declared one (`WITH Good <- Mine`) is read where it is written
   (`OpSubst`). A property may assume
   fairness in its antecedent – mitos's `RemoteSends` claims
   `(~Cut /\ ~Mortal /\ Delivers) => …` of a transport that delivers in
   the end – and that fairness is assumed of the property's own search on
   the graph, beside the specification's: a behaviour that violates the
   property is one that satisfies the antecedent and not the claim, and
   satisfying the antecedent is satisfying its fairness conditions
   (`explicit::property_parts`).
7. A configuration's `CONSTANT name <- with` replaces a definition
   wherever it is read, as TLC's does: at the root, and in the table of
   the module that defines the name as the root resolves it, so that the
   model's own `Next` calls the replacement (`Lowerer::replace_definition`).
   A model's checks are written that way – `<Model>Checks.tla` extends the
   model and a `.mutant.cfg` puts a rule written wrongly in place of the
   rule – and a rebinding of the root's name space alone had the model
   checking itself unmutated. The inlining depth limit is 1,024 and the
   step budget a million (`lower.rs`): the guards against a definition
   that inlines itself, which reach both in a fraction of a second, and
   room for a model's definitions, which nest past a hundred and lower
   past a hundred thousand steps.
8. A name in the kernel (`Name`) is an index into the process's table of
   names, with the hash of its text: equal names are one entry, a clone
   copies the index, and a lookup hashes by the hash taken once at
   interning. A counted pointer cost an atomic change of a cache line
   every thread of a search held, once per clone, and the search clones a
   name with every assignment; at eight threads a third of the search's
   cycles were spent counting names and values. The table is kept in chunks
   set once and never moved, so reading a name's text takes no lock and
   writes nothing. A string literal is interned when it is lowered
   (`Kera::Str`), not each time it is evaluated. A value's identity for a
   memo key (`Ident`) is its name's index for a string and its allocation
   for a set, a tuple, a record or a function. Once the explicit engine's
   specification is prepared, the names interned so far are ranked by their
   text (`nixie_tla::freeze_order`), and two of them are ordered by rank
   and not by text: the order is the same, so nothing sorted under the one
   is unsorted under the other, and a name interned later is ordered by
   its text with every name. Under `--compat=tlc` the order set for the
   run stands (`order_names`), and nothing is ranked.
9. A term read again and again from one state has its heavy subterms that
   read the current state alone memoised, wherever they stand
   (`memo::plan_state`), each keyed by the identities of the values of the
   names it reads. A fairness step is read on every edge out of a state and
   in the probe of its enabledness, and its LET-bound sums and
   comprehensions are a function of the state alone. A recursive call is
   among them, keyed by the names its arguments show **and** those its
   definition's body reads beyond its parameters, transitively through the
   operators it calls – to a fixed point, two operators being able to call
   one another. Inside loops alone (`memo::plan`) a call is left alone, as
   before. Nothing is memoised under a `'` or `ENABLED`, nor the set
   operand of a membership test.
10. A record that an `EXCEPT` changes while another holder keeps it is
    overlaid, not copied (`value::Fields`): the base shared, the fields
    changed since kept apart from it, flattened when they grow to the
    base's size or two overlays deep; a record of three fields or fewer is
    copied at once. One reference count, where a copy paid one per field,
    each a change to a cache line every thread of a search holds – the
    fields of a state's record being what all of its successors share.
    Read, ordered, compared and hashed as its fields, whichever its shape:
    an overlay equals the flat record it stands for, and hashes as it does.
    A flat record keeps the place of one field per bucket of its name's
    hash, and finds a field by it before a scan. Two overlays of one base
    are equal as their changes make them so – a change of one alone holds
    what the base does – and an overlay against its own base, which is
    `x' = x` after an `EXCEPT` on `x`, by whether each change wrote what was
    there; nothing of a record is gathered for either. A function
    (`value::Pairs`) is still copied: its keys compare by value, and reading
    through its changes cost more than the copies saved; a function of
    strings or of integers is read by a key's name or number as a scan of
    its pairs' keys and not as a value (`Pairs::get_str`, `Pairs::get_int`).
11. An operator's argument is bound as a `LET` when the bindings are kept
    (`Frame::WrapLets`) and the body reads it, its evaluation allocates,
    branches or iterates (`is_a_read`), and it is a value for certain or
    mentions no `'` (`is_a_value`); otherwise it is spliced into the body at
    every read of the parameter, as it always is without the bindings (the
    encoder declines a `LET`). Inlined by re-lowering the body with the
    argument substituted, an operator taking `[s EXCEPT …]` and reading
    its parameter ten times evaluated the `EXCEPT` at each read; TLC
    evaluates an argument once. A read, or arithmetic over reads, is spliced in: a handful of
    steps wherever it stands, less than a binding costs. An argument the
    body never reads is not bound: the binding would never be forced, and
    its entry would be paid. A formula that mentions `'` is an action, and
    is spliced in: the successor enumeration walks an action's conjuncts by
    their shape to find what assigns what, and a bound one would be read as
    one guard before the variables it assigns are assigned. The binding is
    lazy otherwise: an argument the body never reaches is never evaluated,
    as before. `@` in a later update of an `EXCEPT` is the function after
    the updates before it, and is bound to that accumulator by name
    (`build_except_lets`) where any update reads `@`: as a term, the
    updates replayed, it was evaluated again at each read of an `@`. A
    `LET` evaluated as a value is kept whatever it reads – its scope is one
    evaluation, in which the successor is fixed – where one the successor
    enumeration walks under is kept or not by its own rule (`bind_lazy`).
    Without the bindings every argument is spliced in and every `@`
    replayed, as before.
12. **An instance context is kept by its content** (`Lowerer::context`): a
    context is entered for every use of an instance's member, and two uses
    whose substitutions come to the same lowered values – the names the same,
    the nodes the same – enter one context, not two of one meaning. What is
    kept under a context is then kept for every use of that content: the
    nullary members' lowered forms (`InstanceCtx::lowered`), and the key a
    recursive operator's body is lowered under (`Lowerer::rec_key`), so that
    a body is lowered once per content and not once per use. A context that
    substitutes an operator is its use's own, as every context was; the most
    kept is 16,384, and past it each is its use's own. A key by a context's
    address is a key by its content, since a context is held while any key
    names it.
13. **An application is lowered once under one set of values**
    (`Lowerer::app_key`, with shared terms alone: an encoder types a node by
    where it stands): what an inlined body comes to is a function of the body
    and of the lowered values its names are bound to – its arguments, the
    `LET` values of its lexical environment, the substitutions of the
    contexts in force – and an application whose key (the body, the contexts
    by identity, each name in scope bound to a value with the node it is
    bound to) was met before is taken as that one came to. A hash of a name
    is a hash: a hit is confirmed by the names. What cannot be keyed is
    lowered as before: a context substituting an operator, a name in scope
    bound to an operator, an argument bound as a `LET` (its body's binder
    names are the first application's), and a body whose lowering has not
    been seen to take more than a few frames, its key costing what its
    lowering does. A taken application is **a node of its own**: its body's
    root is made again over the same children, carrying the mark the root
    had before the application's own, so that each application is marked as
    the application it is (the names of steps, 14). The frames its lowering
    took are charged to the budget as if it were lowered again: the budget
    bounds the work, and the nodes it stands for are kept. The most kept is
    131,072 applications; what is kept is gone with the lowerer.
14. A recursive operator that goes through a sequence from its head,
    `F(s, q) == IF q = <<>> THEN base ELSE F(e, Tail(q))` with `q` read in
    `e` as `Head(q)` alone, is run as a left fold (`folds::shape`): a loop
    over the elements, from the longest prefix of the sequence whose
    outcome the thread has kept. An operator whose body, or that of one it
    calls, reads a state variable, `'` or `ENABLED`, or that is not
    `closed`, SHALL NOT be: what is kept outlives the state, and SHALL be
    a function of the parameters at first, the prefix's elements and the
    values of the other names in the body, which it is kept by. The table
    (`folds::Prefixes`) has a fixed number of places per evaluator, holds
    the values its keys' addresses are of, and is used where the
    evaluator's owner asked for calls to be kept (`set_call_memo`) and
    the sequence has four elements or more.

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

14. **Explicit-state checking** (`--engine=explicit`): every state
    reachable from `Init` by `Next` is enumerated breadth first, the
    successors as TLC computes them – an action read left to right over a
    partial successor, `x' = e` and `x' \in S` assigning, `\/`, `\E` and
    an `IF` on what is not yet assigned branching, a formula with no `'` a
    short-circuit guard. The leading conjuncts of a `\E`'s body that read
    none of the quantifiers it sits under are the quantifier's own guards,
    decided once rather than once per member – on a cell of 539,453 states
    with `\E` over a product of three sets, 70 % of the search's
    instructions; an empty domain decides nothing – and each state is
    checked against the invariants,
    each step against the action invariants, a state with no successor is a
    deadlock when deadlocks are checked; `CONSTRAINT` and
    `ACTION_CONSTRAINT` bound the model. A guard that reads a successor
    variable before the action assigns it is refused by name, as TLC
    refuses it. A temporal property's safety conjuncts – `[]P`, `[][A]_v`
    – are implied invariants and implied actions, as TLC reads them
    (`SpecProcessor.processConfigProps`), and are checked on every state
    and step as the search goes, whatever fairness the specification
    states, a failure reported as the path to it (`Verdict::Safety`) as
    TLC's `doNextCheckImplied` reports it. Decided with the rest of the
    property under fairness – exact, as the failing step may lie on no fair
    behaviour – they were never decided on a graph without end: a mutant of
    mitos's `Boxes` was `Unknown` after fifty million states where TLC
    reports the violation at depth 4. One that never fails is proved. The
    rest is decided on the full
    state graph by the search of (11), its fairness facts exact – a step
    enabled in a state by enumerating its successors from the state, taken
    on an edge when the edge's target is one of them, and on an edge past
    the enumeration (a step with more successors than its state has edges)
    by evaluating the step on it, as every edge was before – and a lasso
    it finds is verified on its own before it is reported. The product of
    the graph with the property evaluates each edge's leaves with the two
    states' environments lent to the evaluator and brought back as they
    were, the last few states' kept (`lasso::Pair`); the components are
    walked in buffers kept from one restriction to the next and told apart
    by an epoch (`lasso::Scratch`), and a restriction's allowed states are
    read off each state's mask of the strong-fairness instances it enables.
    A property that
    is a conjunction is searched for one conjunct at a time: a conjunction
    is violated where one of its conjuncts is, and the product graph of a
    conjunct is the smaller for it – a property of conjoined leads-to, each
    instance two temporal nodes, is within the ten the search is built for
    where their product was not. The step of a
    fairness clause with a tuple subscript is read as `~(v' = v)`, one
    guard: a disjunction of the components' changes is a branch to the
    enumeration, and the same successor came out once per component
    changed. The states are kept collapsed (each
    variable's distinct values once, a state the row of their indices),
    and the index from states to their rows is exact: no fingerprint.
    A memoised subterm's values are a cache of bounded size
    (`nixie_tla::memo`): what it forgets is evaluated again, and no answer
    rests on what it holds. The outcome `NoError` is a proof for the
    configuration: the reachable states were exhausted. It rests on the
    evaluator and this enumeration, not on the solver; `--length` is not
    used, and a state space past `--max-states` (default 50,000,000) is
    `Unknown`, never a verdict. The budget bounds the work, not only the
    answer: a layer's states are taken in order, and once those taken offer
    more new states than there is room for, the rest of the layer is left –
    what the search says is what it would have said with the layer whole. The
    counterexample to an invariant is a shortest one. A search that goes on
    says how far it is on stderr every minute (`--progress=SECONDS`; 0,
    never); with `--compat=tlc` it says nothing.

    `--dump=FILE` writes the state graph as TLC's `-dump dot,actionlabels`
    does, in its format: every state reached with its variables, every step
    generated – to a state seen before as well as a new one – under the
    name of the action that took it. The name is TLC's, by the walk of
    `Next` as written that splits it into actions before any state exists
    (`Tool.getActionsAppl`): a definition is entered, and its body split
    further, when every argument has the constant level (a bound variable
    has it, whatever set it ranges over); a conjunction, a `P => Q`, an
    `IF` or an application whose argument reads the state is one action,
    under the name in force or the definition's; a disjunct written bare is
    `Next`. A role read in a module that extends the model – every
    `<Model>Checks.tla` – is entered and split the same way, SANY wrapping
    none of an `EXTENDS`' definitions in a substitution node; it was one
    action, `Next`, every step of it. A definition the configuration
    replaces (`Pop <- Mut_Pop`) is entered under the name of the one put in
    its place. An `\E` whose bound reads a binder is split or whole as TLC
    can enumerate the bound with no state under that binding. A model value
    is written by its bare name (`Value::as_tlc`), where a trace and the ITF
    file show the string it is kept as, `"ModelValue_o"`. The lowerer
    leaves the marks the engine reads (`nixie-tla/src/lower/actions.rs`),
    each holding its node until the term's marks are taken – an address
    alone is another node's once the first is dropped – and they follow
    their nodes through the folding passes by identity. A
    `CHOOSE` is TLC's: the least satisfying member in TLC's order of values
    (`Value.compareTo`: by size first for sets, tuples, records and
    functions), which `nixie_tla::Value` is ordered by, so that a choice
    that is not a singleton is the same state here as there. A record and
    a function on the same strings are one value, equal and hashed alike
    whichever way they are written, as they are one to TLC: a mapping
    written `[p1 |-> …, c1 |-> …]` is a member of `[Threads -> States]`.
    The file is
    the whole graph, so `--dump` is refused with `--reduce` and `--induct`.

    A program that links the crate is told the same graph as the search
    finds it, with no file and no text (`graph::GraphSink`; the writer of
    the file is one, so the two are told the same states and steps in one
    order). `graph::state_graph` reads a model's two files, checks it, and
    is an error wherever the graph told is not the whole one.

    `--coverage` reports, per action of that same split, the distinct states
    it was the first to reach and the successors it generated – what TLC's
    `-coverage` heads each action with, and its numbers on one worker. A
    disjunct that is no definition of its own is told from its siblings by
    where it is written. Every action as written is listed, one that took no
    step as *never taken*: the list is read before the folding, which
    removes an action a constant turns off. The counts are those of the
    one-threaded search on every N; of a search a violation ends, those up
    to there. Counts per expression are not given: a term is lowered with
    its definitions inlined, shared and memoised, and how often a part of it
    is evaluated says nothing of the specification. Refused with `--reduce`,
    whose search leaves steps out.

    The lowerer's work budget is a hundred times the encoder's
    (`explicit::LOWERING_BUDGET`, 10,000,000 steps per role): the encoder
    meets inlining that doubles at every level on a term it encodes once,
    and fails fast; this engine lowers `Next` whole where TLC's laziness
    never would, and a model of thirty actions over shared helpers with its
    fairness lowered per task is ordinary at 3 million steps (1.2 s).

15. **Ample-set reduction** (`--reduce[=audit]`, with `--engine=explicit`):
    `Next` is split into its actions – each top-level disjunct, under every
    binder around the action instantiated once per member of its bound set –
    and each action's **footprint** is read off the shapes the enumeration
    assigns: the cells of the state it writes and those it reads (an
    application and a membership read one cell; a shape the analysis does
    not recognise is the whole variable; an operator it cannot see into is
    the whole state). A read of a successor cell (`rcvd'[self] # {}`) reads
    that cell when the action assigns the variable and the whole variable
    when nothing does, a successor nothing assigns being free; and an
    assignment determines the successor only where the action asserts it –
    its own conjunction, an existential's body – never under a negation,
    where `~(x' = x)` is a whole write. A membership of an element the
    analysis cannot name, standing in direct positive position (`m
    \subseteq sent`, which is `\A v \in m : v \in sent` inside an
    existential), is a **monotone read**: it conflicts with no addition
    (`x' = x \cup S`, cell by cell) and with every removal or whole write.
    Under a negation, in the condition of an `IF`, kept as a value, or
    ranging over the set (`\A v \in sent : …`) it is a read of the whole
    variable. A binder over a set-valued state variable is
    instantiated over the variable's frame (§5.6) with the membership kept
    as a guard, and the search SHALL refuse (`Unknown`) at any state whose
    value of the variable its frame does not hold. Two actions are
    **independent** when neither writes a cell the other reads or writes;
    an action is **invisible** when it writes no variable a checked state
    predicate reads. At a state, the enabled actions of one process, or one
    of them, are an ample set when each is invisible and independent of
    every other enabled action and one of them has a successor; the state is
    expanded through them alone, and otherwise whole. An action whose every
    successor is the state itself leaves the ample set when each action that
    stays is independent of it, and stays when one is not: a self-loop is a
    cycle with no state expanded whole on it, and a process that can re-read
    what it has read has one in every state. The search runs on that
    condition alone; the finished graph is then read, and every cycle of it
    SHALL hold a state expanded whole – until it does, the states that
    close a cycle are expanded whole in a replay, and past a budget of
    replays the search is the unreduced one and the run says so; and when
    the replay has undone every ample set, the run says that nothing was
    reduced rather than reporting a reduction. Under those conditions every
    invariant violation and every deadlock of the full graph is one of the
    reduced graph. What the conditions cannot do is reduce a space that
    every interleaving reaches: where every dependence is enabling and
    nothing is disabled but the actor's own steps (a broadcast that lets
    the others receive), the ample orderings reach every state. A counterexample is a shortest
    path of the reduced graph, which need not be a shortest path of the
    specification. What is checked decides what the reduction may change: an
    action invariant, a `[][A]_v` conjunct, a property the graph decides,
    or no action both invisible and independent of another (an invariant
    that reads what every action writes – a type invariant – is the usual
    cause) turns the reduction off, and the run says why. `audit` checks at
    every state that the actions' successors are `Next`'s and at every
    reduced state that the actions taken commute with the ones postponed and
    disable none of them; a failed check is `Unknown` naming the actions,
    never a verdict. `NoError` under reduction means what it says of the
    configuration.

16. **The memo of the state invariants**: an invariant's truth on a state
    depends on the variables it reads alone, and it SHALL be evaluated once
    per distinct projection of a fresh state onto them and kept from that
    evaluation otherwise. An invariant whose read set the analysis cannot
    name is asked of every fresh state. The run says how many were asked and
    how many kept; one asked may still be known by what an earlier
    evaluation read (21).

17. **The solver's 1-induction, asked once the search shows itself long**
    (`--induct`, with `--engine=explicit`; not implied by `--reduce`, since
    an invariant's evaluations cost less than its proof once the evaluator
    is fast): when the search has found 50,000 states and still
    goes on, each state invariant is asked of the solver alone and then all
    together – whether one transition out of any state that satisfies it
    and the constraints ends in one that does not. The base case is not
    asked of the solver: the search has enumerated the initial states and
    found them sound, by the evaluation it checks with. The query is the
    bounded checker's own inductive step at `k = 1`, under a budget of
    4,000 conflicts and five seconds, and asked only where that step is
    eligible. An `Unsat` is a proof that the invariant holds of every
    reachable state – the search walks the states reachable under the same
    `Init`, `Next` and constraints – and from the next state on the search
    does not check it: what it read stops keeping an action visible to the
    reduction, and a reduction that could not apply before is replayed
    from the first state, as a cycle condition replays it. A refutation, a
    query the budget ends, an encoding the solver declines or cannot take
    leave every invariant where it was, and the verdict is the search's
    own; after a query the budget ends no other is asked, the step being
    the same `Next` for all of them. The search is asked once a run,
    whatever the replays, and a search that ends before the gate – a
    verdict, a budget, the last state – pays nothing. An invariant proved
    only with the others as hypotheses is said to be. The proof rests on
    the bounded checker's encoder, as its own unbounded results do.
18. **The threads of the search** (`--workers=N`, with `--engine=explicit`):
    a layer of the breadth-first search – the states at one depth – is a
    frontier of states expanded independently of one another, so it is
    given to N threads, the calling thread among them, and **merged** once
    they are all done; a layer of fewer than 32 states is the calling
    thread's own, a wake-up costing more than its expansion. The calling
    thread lowers the specification once, each distinct node made once
    (`Lowerer::with_shared_terms`; not for the SMT encoder, which types a
    node by where it stands) and its binders named by height, so that the
    copies inlining made are one (as each node is made, and by
    `lower::Canonical` for what must wait for the whole), and every
    thread reads those terms. What their memo nodes were evaluated to is in one table of a fixed size for
    all of them, behind a small one of each thread's; each thread
    keeps its own enumerator and evaluators, and reads the search's tables
    without a lock, nothing writing them meanwhile: a successor whose row
    the index holds is known at once, and any other is a candidate, its
    values in the thread's own tables until the merge. A state that
    several threads of the layer reach is offered once: the layer keeps
    what its threads have offered, by the state's values under a hash that
    every thread's row of it gives – of the numbers the search's tables have,
    and of the values they lack – and a thread
    that finds a successor among them takes its edge to the offer rather
    than read its constraints and invariants again and offer a second
    candidate. Two threads that both looked before either offered make two
    candidates of one state, and the first offer stands, so that no thread
    takes edges to both. A state's fairness facts are laid out by its
    successors as its thread recorded them, and the merge SHALL keep that
    record as it is. The generation it found the state at is kept, and the state
    takes the earliest of its generations in the layer. The merge takes the
    candidates in order of frontier position, then successor position –
    the order the one-threaded search would have reached them in – and
    gives each its index, its parent and its place in the next frontier as
    that search would have. The states found, the depth, the states
    generated, the edges and the trace a violation prints SHALL therefore be
    those of the one-threaded search on every N, and the invariants'
    evaluations and hits are counted as that search counted them. A
    violation or an error found in a layer is the least by that order: a
    thread that finds one publishes its state's position, the states before
    it are still expanded in full and the ones after it are left. The
    fairness facts the graph's search reads (14) are read by the threads as
    they expand the states – assumed and enabled per state, taken per edge,
    and nothing on a stuttering step, a clause's step being `<A>_v`; a fact
    that cannot be read is reported once the search is complete, as a pass
    over the graph would have reported it. The reduction (15) runs on one
    thread whatever N is. The default is one thread.
    `NIXIE_TLA_DEBUG_FACTS=1` reads the facts by a pass over the finished
    graph as well and refuses (`Unknown`) where the two differ.
19. **The memo of the properties' step conjuncts**: an `[A]_v` conjunct of
    a temporal property is read on every step as the search goes (14), and
    its truth on a step depends on the two states' values of the variables
    it reads alone; it SHALL be evaluated once per distinct pair of the
    projections of a layer's steps onto them and kept from that evaluation
    otherwise: the states of a layer share their values, and most steps
    settle as one before them. A conjunct whose read set the analysis
    cannot name, or that is every variable, is evaluated on every step.
    The table is the layer's own and the thread's own, and nothing of it
    is reported: which thread sees which step is not a thing a run says.
20. **The memory limit and the disk** (`--max-memory=SIZE`, with
    `--engine=explicit`; `--disk=DIR` with it or with
    `--disk-after-states=N`): the states are kept exact, so a search holds
    every one it found; a limit is the most the process may hold for it,
    in bytes or in `K`, `M`, `G`, `T` (powers of 1024), off by default. It
    SHALL be read as the process's resident size, and past it the search
    is `Unknown`, with the states found and the reason, never a verdict –
    between layers, once the layer's work is gone; within a layer, at
    every chunk of states a thread takes; after the preparation, so that a
    specification that does not fit before its first state is refused
    there; and in the search over the state graph, once its product is
    built. Within a layer the search also reads its own share of the
    memory – what its tables hold past what they held when it began – and
    a layer whose work outgrows the limit is left. With `--disk=DIR`, past
    the limit the search moves the states it found earliest to `DIR`
    instead of ending: the earliest whole chunks of rows, the frontier's
    rows staying in memory, until its share is under half the limit, and
    the seen-state index and the invariants' memo are rebuilt over what
    stays. What the memo forgets is evaluated again, and no answer rests
    on what it holds. On the disk the states are two files: their rows and
    parents by number, for a trace, and their rows sorted into runs, one
    per spill. A successor whose state has moved to the disk is a
    candidate of its layer like any other, and at the merge the layer's
    candidates SHALL be asked of the disk once, sorted by row and merged
    against every run in one pass of sequential reads: never a read per
    state. Past sixteen runs they are merged into one. Two things keep a
    layer's work to its new states. A filter of the disk's rows, in memory
    (ten bits a state), says of a row that the disk does not hold it –
    certain – or that it may: a thread checks a successor at once where the
    filter says the disk does not hold it, and otherwise offers it
    unchecked, and the merge checks the state itself, in the search's
    order, where the disk turns out not to hold it; no answer rests on the
    filter. And the states a merge finds again on the disk are kept in
    memory, by their rows and numbers, for the layers that follow, to a
    quarter of a million of them, when the table starts over: a step back
    to a state on the disk is resolved in memory from the second time on,
    and what the
    filter and the table hold is counted with the search's tables. `--disk-after-states`
    moves states by count alone – once more than `N` are held in memory
    besides the frontier – for a repeatable run. The verdicts, the states
    found, the states generated, the depth and the traces of a search on
    the disk SHALL be those of the search in memory on every number of
    threads; the invariants' evaluations are its own, a forgotten memo's
    being made again. With the options off nothing SHALL be read or
    counted. A layer's own work stays in memory: a layer
    that does not fit the limit is `Unknown` with its count. The disk is
    for invariants, action invariants and the safety conjuncts of the
    properties: a property decided on the full state graph, the reduction
    (15) and the dump each need every state at random or the search from
    its first state, and a run with one of those is refused by name. The
    run's files are under `DIR`, in a directory of its own, and are removed
    when the run ends; a write that fails ends the search as `Unknown`
    naming the disk full when it is.
21. **The checks kept by what they read** (`nixie_tla::reads`): the names a
    predicate mentions (16, 19) overstate what its truth rests on – an
    invariant reads the few cells its guards lead it to, and the `v` of
    `[A]_v` names every variable. An evaluation of a state invariant, an
    action invariant, or a property's `P` or `[A]_v` (14) is therefore
    recorded as it is made: each read of a state variable, as the variable,
    the indices applied to it, and what of the value there was used – the
    value, whether a set has a member, a function's domain, or, for
    `x' = x`, whether the step leaves `x` as it was. One that held SHALL
    be kept by those reads and their answers, and a state or a step that
    answers them alike is not evaluated. An evaluation being
    deterministic, a check's evaluations are the paths of one decision
    tree, which the threads share and only grow; a memoised value and a
    recursive call's kept value carry the reads of the evaluation that made
    them, `ENABLED A` reads every variable `A` names, and an index that is not there is
    a read of the variable. A path is sound whatever the order of its
    reads. A thread SHALL take a state's answer to a read once, and a step's
    where the read is of its second state or of whether it leaves a variable
    as it was, whatever number of trees ask it; an answer SHALL NOT outlive
    the state or the step it is of. The hash of a shared answer is kept by
    its address (a value is no other's while it is held), and a scalar's –
    a Boolean, an integer, a string – by its identity: once compared as a
    value, its number is known from then on to every read that answers it,
    where each state's scalar answers were read twice, once for the hash
    and once for the comparison. The trees hold each distinct answer once; with those of (23) they
    are bounded (an eighth of `--max-memory`, 1 GB without one; 256 reads a
    check) and counted in the search's share of the memory (20), and what
    they do not hold is evaluated. A check that is not found MAY be judged by
    its parts: down its connectives, `LET`s and quantifiers in the
    evaluator's order, each part kept, true or false, by what it alone read,
    under the values of the binders it mentions. A `LET` SHALL be gone into
    only where nothing in its body is primed but variables of the state (`u'`
    is `u`'s definition in the next state), and a check SHALL be evaluated
    whole where a part of it has no value. Whether a check or a part is looked up at all, and gone into, is judged on
    each thread by a trial of it – the evaluations saved against the
    lookups and the recording – and tried again after a rest where it did
    not pay. No verdict, trace or count rests on what is kept: the counts
    of (16) are of the distinct projections. `NIXIE_TLA_DEBUG_READS=1`
    evaluates what is kept as well, and refuses (`Unknown`) where it does
    not hold.
22. **A run as TLC's** (`--compat=tlc`; `--compat=apalache`, the default,
    is the command line of the rest of this section): `check` SHALL read
    its input as TLC 2.19 does – the configuration is `SPEC.cfg` unless
    `--config` names another, and says all there is to check – search with
    the explicit-state engine, and write TLC's report on the standard
    output, line by line, and end with TLC's exit code. `--workers`,
    `--coverage`, `--dump` and `--no-deadlock` stand for TLC's `-workers`,
    `-coverage`, `-dump dot,actionlabels` and `-deadlock`, `NIXIE_TLA_LIB`
    for its library path; any other option but `--max-states` is refused by
    name. The orders a report shows are TLC's: the variables of a state
    come in the order of the hash table its parser keeps them in; strings,
    record fields and model values sort by when TLC first read each, which
    also decides what `CHOOSE` picks among them
    (`nixie_tla::order_names`, set once per process, before anything is
    evaluated); a value past eighty columns is broken as `tlc2.pprint`
    breaks it. The coverage is what TLC counts, the evaluations it makes
    again to print a trace included.

    **The variables' values, asked before the first state** (with
    `--engine=explicit`; `--no-values` turns it off, and `--compat=tlc` never
    asks): the values each variable can take are read
    off `Init` and `Next` – a few listed, past that the shape: a record's
    fields, a function's domain and values, a set's members, or anything –
    to a fixed point, the variables apart from one another, and a state
    invariant that is `TRUE` of them all holds of every reachable state and
    leaves the search. What the analysis does not model SHALL be anything:
    it costs a proof and never makes one. An invariant whose evaluation
    might fail on the way SHALL NOT be proved, the search being what
    reports the failure; neither is one when the walk's budget or the
    stack's ends it. With nothing left to check – no other invariant, no
    property, `--no-deadlock` – no state is searched, and the outcome says
    so: an evaluation of `Next` that would fail is then not met, and
    `--no-values` is the run that meets it.

    `tests/tlc_io` holds saved outputs of TLC that a run SHALL reproduce.
    What it does not: the times (written in UTC), the seed, the fingerprint
    function and the memory figures; the wording of an error inside the
    specification – a parse error, an evaluation that fails – with TLC's
    list of nested positions, which stand in TLC's frame and under its exit
    code in this checker's words; the coverage inside an action; the counts
    TLC adds where a property leaves the graph several ways to violate it,
    and where it prints the trace of an invariant that failed to evaluate;
    which of several fair behaviours that violate a property is shown; an
    empty function, `<<>>` for TLC's `<< >>`; an action that is `FALSE` by
    a definition of its own, which the coverage leaves out; and the warning
    about a subscript read through two instances. A run of TLC on several
    workers repeats neither its counts nor its counterexample, and a run
    here is TLC's on one.

23. **The steps kept by what the action read** (`nixie_tla_explicit`,
    `steps`): `Next` is walked down its disjunctions and quantifiers to its
    actions, and what an action allows under its binders' values – its
    successors in order, each with its step's name (16), or none – is a
    function of what its walk read of the state. A walk SHALL be kept by
    those reads and their answers as in (21), and a state that answers them
    alike takes the same steps without the walk. `x' = x`, however it is
    written, is no read of `x`: the successor is kept as having `x` as it
    was. `x'` read after that is a read of `x`; an `x'` assigned otherwise
    is a function of what was read already. Nor is an update a read of what
    it leaves: of `[f EXCEPT ![i] = e]` the walk has read whether `i` is in
    the domain of `f`, what `e` read, and what is read through the value
    made, at the place in the state it comes from; any other use of such a
    value – a comparison, a member of a set, an operand – reads it whole.
    Where `x'` is made of `x` by such updates the successor is kept as what
    they change of `x`, and is that change of the `x` of the state that
    takes the step. Where a value came from SHALL NOT be told from the value:
    two places may hold one allocation. An answer kept by a term's address
    SHALL hold the term. A walk that ended in an error,
    or was stopped before its last successor, is not kept. The set a
    quantifier above the actions chooses from is a function of its reads
    too, and SHALL be kept by them, under the values of the binders around
    it that it mentions. The bound and the
    judgement of whether an action is looked up at all are those of (21).
    The states found and generated, their order, the traces and the actions'
    names SHALL be those of a search that keeps nothing; the enumeration
    that counts the evaluations of a coverage keeps nothing.
    `NIXIE_TLA_DEBUG_READS=1` makes every walk as well, and refuses
    (`Unknown`) where it finds other steps, or another set.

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
