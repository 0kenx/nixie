# 0025 – A solver's functional state is the solver's own, never the thread's

**Date:** 2026-11-29 · **Status:** accepted

## Context

Most of the library crates' thread-locals were diagnostic counters,
recursion-depth guards and memo tables of pure functions. Two were not.
The arithmetic row-propagation arm cached `reason term → atom variable` in
a thread-local keyed by the parsed-atom table's length: two solvers on one
thread with tables of the same length read each other's map (a propagation
built for another atom, with an explanation valid for that one), and a
`pop` followed by assertions back to the same length kept a stale map,
because a length is not an identity. The model certificate passed a
correctness flag – whether a conjunct's evaluation had read the live
tableau – through the thread, with a `no_std` fallback that said "the one
thread there is shares it" in a stronger form. Neither was shown to give a
wrong verdict; both made a `Solver`'s independence of every other one a
matter of convention, invisible in the struct.

## Decision

1. **Functional state lives on the solver.** A map, flag or cache that a
   verdict depends on is a field of the `Solver` or of a state object a
   check constructs from it; it is never a `thread_local!` or an
   interior-mutable `static`.
2. **A cache keyed by a length is rebuilt on retraction.** Where a table is
   retracted (`pop`, `reset`), the cache over it is marked dirty at the
   retraction site, so a table that returns to a former length is still
   seen as changed.
3. **What may live on the thread says why.** A `thread_local!` or an
   interior-mutable `static` in a library crate is a diagnostic counter, a
   recursion-depth guard or the memo of a pure function, and its
   declaration carries a `// stateless:` reason naming which;
   `scripts/thread_state.py` (`just state-gate`) lists them all and fails
   on one without the reason. An `Atomic*` counter and an `OnceLock` memo
   are recognised by type and listed.
4. **A flag is returned, not threaded.** A fact one evaluation produces and
   its caller decides on travels through the return value or a parameter
   the caller owns.

## Consequences

- Two solvers on one thread share the process's configuration and nothing
  else: a portfolio, a pool, a server's sessions and two solvers in one
  test are independent by construction.
- A new thread-local in a library crate is a reviewed decision: it states
  its kind, or the gate names the page.
- A `no_std` build no longer carries a "the one thread there is" fallback
  for a flag: the solver's field is the same code in both configurations.
