# The state graph `nixie-tla --dump` writes, and the name of a step

> **Guide** – describes the tree as it is: `nixie-tla-check/src/explicit/names.rs`,
> `nixie-tla/src/lower/actions.rs`, `nixie-tla-check/tests/dump.rs`, `spec/system/tla.md` §14.
> Verified 2026-12-20 against TLC 2.19 (tlaplus 1.7.4, `Tool.getActionsAppl`,
> `DotStateWriter`, `TLCStateMut.toString`, `Value.compareTo` in tla2tools).

A project that holds a Rust state machine to a TLA+ model (mitos,
`just test fsm-model`) does it through the graph TLC dumps
(`tlc -dump dot,actionlabels FILE`): every state with its variables, every
step under the name of the action that took it; the kept digests of the
machine's tests are of that graph. `nixie-tla check --engine=explicit
--dump=FILE` writes the same file, so the recipe can move off the JVM. What
"the same" took:

## The file

`strict digraph DiskGraph {` / `nodesep=0.35;` / `subgraph cluster_graph {` /
`color="white";`; an initial state `<id> [label="…",style = filled]`; an edge
`<from> -> <to> [label="<action>",color="black",fontcolor="black"];` written for
every generated successor, seen before or new; a new successor's label right
after its edge; at the end one `{rank = same; <id>;…}` per depth (initial = 1)
and `}` `}`. A label is `TLCStateMut.toString()` with `\` → `\\`, `"` → `\"`,
line ends → `\n`: `/\ x = v` per variable (`x = v` for one variable). Node
identifiers are TLC's fingerprints; any unique key serves, and nixie uses the
search's numbers. The consumer (mitos `crates/l1-kernel/fsm/tests/support`)
reads each state into a map, so the order of variables and of set members does
not matter; sequences and record fields do.

## The name of a step

TLC splits `Next` into actions **before any state exists** and names each step
after the action. Walking `Next` as written, under a name in force:

- an application of a definition whose arguments are **all of the constant
  level** is *entered*: the walk goes on inside under the definition's name.
  SANY never raises a parameter's level, so a bound variable is constant-level
  whatever it ranges over: `\E t \in Tasks : Send(t)` names its steps `Send`.
  An argument that reads a variable (`Whole(x)`) is not entered: one action
  named `Whole`, its inner definitions left alone – even a disjunction inside.
- a **conjunction** is one action (the name in force): `CloseR == P /\ Gone(..)`
  names its step `CloseR`; `Stops(t) == pc[t] = "run" /\ A(t)` is `Stops`, not `A`.
- a **disjunction as written** is split: `Two(t) == A(t) \/ B(t)` names its
  steps `A` and `B`. `P => Q` is `~P \/ Q` but one action to TLC (`Implies`),
  and `IF` likewise; `CASE` too.
- a **conjunct written bare** in `Next` is `Next`: `(rd # "open" /\ wr = {} /\
  UNCHANGED vars)` – the 9 steps of Boxes named `Next`.
- an `\E` whose bound **reads the state** (`\E n \in 0..x : …`) is one action
  named after the enclosing definition (`Dependent`), because TLC enumerates
  the bound with no state and fails. One whose bound reads a *binder*
  (`\E U \in SUBSET S : Call(t, S, U, …)` under `\E t, S \in …`) is enumerated
  with no state under each binding: split or whole per binding.
- a definition **replaced** by the configuration (`Pop <- Mut_Pop`) names its
  steps after the replacement, `Mut_Pop`.
- `SPECIFICATION Spec == Init /\ [][Next]_vars` takes `Next`'s body with no
  name; the steps are `Next` or the inner names. An action written inline
  (`[][x' = x + 1]_x`) is `UnnamedAction`.

Lowering inlines every definition, which erases "the last definition
entered". So `Lowerer::with_action_names()` marks the lowered body of every
definition it inlines and every `\/` as written, keyed by node identity; the
marks follow their nodes through `Folder` (`Folder::rewritten`) and
`memo::plan` (`plan_mapped` → `Rewrites`); `names::Actions::build` resolves
them into one role per node the enumeration walks through, deciding "entered"
by `nixie_tla_syntax::ExprLevels` (SANY's levels of the arguments as written,
the binders in scope bound as constant). `successors::Gen` carries the name in
force on each pending conjunct, so a shared body reached below a leaf keeps
the leaf's name.

## CHOOSE is TLC's

TLC 2.19 **normalizes** the set before a bounded `CHOOSE` (the Bug 279 fix)
and takes the first member the predicate holds for in `Ordering.NORMALIZED`:
the least in `Value.compareTo` – by **size first** for sets, tuples, records
and functions, then member by member. `{<<1>>, <<0, 2>>}` gives `<<1>>`;
`{{3}, {1, 2}}` gives `{3}`; `{[a |-> 1, b |-> 2], [a |-> 1]}` gives `[a |-> 1]`.
`nixie_tla::Value`'s `Ord` is that order (it was lexicographic), so the
explicit engine's "least satisfying member" is TLC's choice, and a choice that
is not a singleton (`(CHOOSE e \in Entry(r) : TRUE).out` of Keys) is the same
state in both graphs. The order across kinds is TLC-refused and arbitrary here.

## The budget

`nixie-tla` refused Syscall out of hand: "`Next` could not be lowered:
lowering exceeded its budget of 100000 steps". Not an exponential blow-up –
the default budget is the SMT encoder's, set to fail fast on inlining that
doubles at every level. `SPECIFICATION Spec` lowers `Next` and then each
fairness conjunct per task, each a copy of the actions: 3 million steps,
1.2 s. The explicit engine lowers with `explicit::LOWERING_BUDGET`, a hundred
times the encoder's. (A first reading of the same runs took minutes for the
lowering; they were the *search* on the full model, 2 million generated
states.) A recipe that hits the encoder's budget under `--engine=explicit`
on an older build sees this.

## Coverage

`--coverage` counts the steps by the same names (2026-12-23), as TLC's
`-coverage 1` heads each action: `<Start>: 4:12` is 4 distinct states first
reached and 12 steps generated, and `0:0 – never taken` is an action that is
vacuous in this configuration. It works with `--workers=N`, and its numbers are
TLC's on one worker (TLC's own vary with more). An action a constant turns off
is listed too. There are no counts per expression.

## Comparing two dumps

`scripts/tla_graph_diff.py tlc.dot nixie.dot` compares two graphs as that
reader parses them – states by their variables, steps by their two states and
their name, a self-step dropped, a step written twice kept once – streaming,
for graphs of millions of steps (Kernel, 1.6 GB a file, in about seven
minutes). The recipe for a configuration:

    tlc -dump dot,actionlabels tlc.dot -config M.cfg M.tla
    nixie-tla check --engine=explicit --config=M.cfg --dump=nixie.dot M.tla
    scripts/tla_graph_diff.py tlc.dot nixie.dot

## What was held

`tests/dump/NameRules.tla` states one action per rule; `tests/dump/NameRules.dot`
is TLC's dump of it (96 states, 936 steps), read by the tests as mitos reads
it. And every configuration mitos's `just test fsm-model` dumps – 47 of them,
Kernel (1,166,912 states, 9,366,847 named steps), Mutexes (63,745) and
Sleeps.events.check (166,284) among them – was dumped by TLC and by
`nixie-tla --dump` on the same machine and compared as that reader parses:
the same states, the same steps under the same names.

## Not done

The search is one thread and keeps states as value trees in memory; `--dump`
is refused with `--reduce` and `--induct` (the graph written is the whole
one). A `LET` binding kept for an evaluating consumer reads as constant-level
in the entered rule, which is exact unless its value reads the state.

## The graph without the file

*Written 2026-12-23, against the commit that adds it.*

A program that links `nixie-tla-check` takes the graph as the search finds it:
`explicit::graph::state_graph(&Model::new("M.tla", "M.cfg"), &mut sink)`, where
the sink is a `GraphSink` with a method for a state and one for a step. The dot
file is written by a sink as well (`names::Dot`), so both are told the same
states and steps, in one order. The environment is not read: `NIXIE_TLA_LIB` is
`Model::library`. The crate `tla-connect` uses it with its feature `nixie`.
