# 0017 – A declared logic is a contract, and engines route from capabilities

**Date:** 2026-11-28 · **Status:** accepted

## Context

`set-logic` was treated as a routing hint: engines were selected through
substring tests on the logic name, and the asserted formula was not checked
against the declared logic. A wrong or unknown header could therefore
suppress a complete backend and turn a solvable input into `unknown`, an
invented name containing a theory's letters could install that theory's
backend, and a formula outside its declared logic was solved in a wider
language than the standard permits.

## Decision

1. Three concerns stay separate: the declared logic (a name of the SMT-LIB
   catalog, `ALL`, none, or an unsupported name), the capabilities the
   asserted formulas require, collected structurally from the parsed DAG,
   and engine routing, derived from the capabilities and refined – never
   widened – by the declared logic.
2. The logic registry is a table of specs; semantics are decoded from the
   entry, never from substrings of the name.
3. A declared closed logic is a contract over the input language: a
   formula outside it is rejected with an error naming the construct and
   the logic; an unsupported logic name is rejected likewise.

## Consequences

- A benchmark's header can no longer hide a capability: the formula itself
  decides which engines may run.
- A user who declares a logic gets the standard's guarantee that a formula
  outside it is an error, not a surprise.
- An engine selected for a goal may decline it; the decline hands the goal
  to the general path or answers `unknown`.
