# 0014 – Documentation is a normative specification plus agent memory

**Date:** 2026-11-28 · **Status:** accepted

## Context

The documentation mixed three kinds of writing in one tree: statements of
what the system should do, reports of what the tree currently was (test
counts, line counts, parity numbers, "as of" notes), and the working
memory of long sessions (handoffs, studies with their measurements). A
reader could not tell a requirement from an observation without reading
past the first sentence, and every landing made a status sentence false:
crate READMEs carried version and test counts that drifted at the next
commit, decision records cited line counts and issue numbers, and the
architecture page opened with a date. A rewrite of a status-bearing page
was needed at every change, so pages were neither maintained nor trusted.

## Decision

The documentation is split by kind, not by topic.

1. **`spec/` is normative.** `spec/system/` states what the solver, its
   libraries and its tools shall do and how a contribution shall be made;
   `spec/ADRs/` records why a requirement is the way it is. A page under
   `spec/` carries no implementation status: no counts, measurements,
   issue numbers, commit hashes, dates of the tree, or words of status
   ("implemented", "open", "currently"). Where a page needs a fact the tree
   can generate – the crate table, the environment registry – a script
   writes it between markers and a gate fails when it is stale.
2. **`agent/memory/` records transient state.** `guides/` describe the tree
   as it is and how to use it, dated by what they were verified against;
   `handoffs/` carry the state of a piece of work between sessions;
   `studies/` carry measurements, negative results and the evidence behind
   a decision. A page there may say "as of" and is expected to go stale.
3. **A README beside the thing it describes states its role and points to
   its specification and its guide.** It carries no status.
4. **The code is evidence, not the specification.** Where a page and the
   code disagree, one of them is wrong: a requirement was broken, or the
   requirement should change – and the second is recorded as an ADR.

## Consequences

- A specification page changes when a requirement changes, which is rare;
  it does not change when a count or a measurement changes, which is
  constant. A reader of `spec/` can trust every sentence to be a rule.
- Anything that would have been a status sentence has a home where going
  stale is allowed, so it is written down instead of being left to drift
  in a README.
- A decision record no longer needs an issue number or a line count to be
  found: it is found by its number and its title.
- Guides are dated and are expected to be re-verified; a guide that was
  not is marked so.
