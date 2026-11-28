# Nixie specifications

`spec/` holds the normative half of the Nixie documentation: it states what
the system **shall** be. Its two directories answer two different questions.

| Directory | Question it answers | Changes when |
|---|---|---|
| [`system/`](system/README.md) | What shall the solver, its libraries and its tools do, and how shall they be built? | a requirement changes |
| [`ADRs/`](ADRs/README.md) | Why is a requirement the way it is – what forced the decision, and what does it cost? | a decision is taken, amended or superseded |

Everything that describes the tree as it currently is – status, counts,
measurements, plans, open questions – lives in the other half, under
[`agent/memory/`](../agent/README.md). A page under `spec/` never reports a
measurement, a test count or a state of completion.

## Reading rules

- **"Shall" and "must"** state a requirement on every contribution: on the
  tree, on a change to it and on any reimplementation. **"Should"** states a
  rule a contribution may depart from only with a reason recorded in the
  commit or the pull request. **"May"** states a permission.
- **Present tense is normative.** "The solver answers `unknown`" means it is
  a requirement that it does; whether a particular build meets it is not the
  page's concern.
- **The code is evidence, not the specification.** Where a page and the code
  disagree, one of them is wrong: a requirement was broken, or the
  requirement should change. The second is a decision and is recorded as an
  ADR that supersedes or amends the first; the first is a defect.

## Writing rules

A page under `spec/`:

1. states requirements, never status: no "implemented", "planned", "open",
   "TODO", "as of", "currently";
2. carries no measurements and no counts of the tree: no test, line, file or
   item numbers, no benchmark results, no ratios against other solvers;
3. names no transient identifier: no issue numbers, commit hashes, branch or
   reviewer names – a decision is identified by its ADR, a study by nothing
   at all;
4. is dated only where the date is part of the rule (an ADR's decision date);
5. verifies against the tree by construction where the tree can generate it:
   a section between `<!-- name:begin -->` and `<!-- name:end -->` markers is
   written by a script, and the verification gate fails when it is stale;
6. uses the repository's typographic conventions: en dashes (`–`) in prose,
   no em dashes; one sentence per line's worth of meaning; code identifiers
   in backticks with their crate (`nixie_solver::Solver::check`).

## Conformance

A build **conforms** to a system page when every shall-statement in it holds
for that build. The verification bar in [`system/verification.md`](system/verification.md)
is how conformance to most pages is checked; pages whose requirements cannot
be checked mechanically say so and name the evidence they accept.

## Changing a specification

- A change to a requirement is committed with the prefix `spec:`.
- A change that reverses or narrows a recorded decision is not made by
  editing the decision: a new ADR names the one it supersedes, and the
  system page is updated to cite both.
- A change to a generated section is made through its script, never by
  editing the section.
