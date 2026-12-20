---- MODULE NameRules ----
(***************************************************************************)
(* The rules by which TLC names a step of a dumped state graph, one action *)
(* each. `nixie-tla-check/tests/dump.rs` holds this graph to TLC's dump of *)
(* it, `NameRules.dot` beside.                                          *)
(***************************************************************************)
EXTENDS Naturals
CONSTANTS Tasks
VARIABLES x, y, pc, q
vars == <<x, y, pc, q>>

Init == x = 0 /\ y = 0 /\ pc = [t \in Tasks |-> "run"] /\ q = <<>>

A(t) == y < 3 /\ y' = y + 1 /\ UNCHANGED <<x, pc, q>>
B(t) == y < 3 /\ y' = y + 2 /\ UNCHANGED <<x, pc, q>>
\* Entered: a bound variable is constant-level, whatever it ranges over.
Step(t) == pc[t] = "run" /\ x < 3 /\ x' = x + 1 /\ UNCHANGED <<y, pc, q>>
\* Entered, and the body is a disjunction as written: split, under `A` and `B`.
Two(t) == A(t) \/ B(t)
\* Not entered: the argument reads the state. One action named `Whole`,
\* whatever it is built of.
W1(v) == v < 3 /\ x' = x + 1 /\ UNCHANGED <<y, pc, q>>
W2(v) == y < 3 /\ y' = y + 3 /\ UNCHANGED <<x, pc, q>>
Whole(v) == W1(v) \/ W2(v)
\* A conjunction stops the walk: one action, `Stops`, though `A` is applied inside.
Stops(t) == pc[t] = "run" /\ A(t)
\* `=>` is one action to TLC: `Implies`, not `A`.
Implies(t) == pc[t] = "run" => A(t)
\* An `IF` likewise.
If(t) == IF x = 0 THEN A(t) ELSE B(t)
\* A disjunct written bare: `Next`.
Bare == x < 3 /\ x' = x + 10 /\ UNCHANGED <<y, pc, q>>
\* An `\E` whose bound reads the state: one action, `Dependent`.
Dependent(t) == \E n \in 0..x : x < 3 /\ x' = x + n /\ UNCHANGED <<y, pc, q>>
\* A `CHOOSE` that is not a singleton: TLC's least member, by size first.
Pick ==
    /\ q' = <<CHOOSE s \in {{3}, {1, 2}} : TRUE, CHOOSE r \in {[a |-> 1, b |-> 2], [a |-> 1]} : TRUE>>
    /\ UNCHANGED <<x, y, pc>>

Next ==
    \/ \E t \in Tasks : Step(t) \/ Two(t) \/ Whole(x) \/ Stops(t) \/ Implies(t) \/ If(t)
    \/ Bare \/ Dependent("t1")
    \/ (x >= 12 /\ UNCHANGED vars)
    \/ Pick

Spec == Init /\ [][Next]_vars

Inv == x \in 0..100
====
