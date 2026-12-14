# A false `unsat` behind Spacer's "no progress" exits

> **Study** – dated 2026-12-13; inputs: `aeval-benchmarks/multi-phase/s_split_18`
> and `vmt-chc-benchmarks/conc/fib_bench_safe_v1` (the two tasks that leave
> through the "no progress" guard of
> `2026-12-12-fifteen-unknowns.md` §3), `main` at `c192bb6d`, z3 4.16.0.
> Nothing behavioural landed from it: the defect is in the LIA solver, and
> what landed is an `#[ignore]`d test that specifies the right answer.
>
> **Resolved the same day** – the cause, the fix and the paired measurement
> are in `2026-12-13-unsat-core-sign-split.md`; the test is active now, and
> the "next steps" below are history.  Of step 2: the depth-2 disjunction of
> `audit_solver_p3c` passes on `main` with or without the fix, so it was not
> a second instance of this bug.

## Question

`block_at_depth` ends the whole solve with `unknown` when a child POB comes
back without a lemma learned or a state reached.  On both tasks that happens
at the first child, in under two seconds.  Is the search stuck, or is
something reporting wrongly?

## Finding: the arithmetic solver refutes a satisfiable instance

Unwrapped from the outside in:

1. **The child is "already blocked".**  It returns at step 1 of
   `block_at_depth` – blocked by its frame – so no lemma is added and the
   guard fires.  Yet the rule probe had just answered `Sat` with a model in
   that cube.
2. **The cube is in the frame.**  A fresh `SmtSolver` on
   `effective_frame_at(pred, 3) ∧ cube` answers `Sat`; so does z3
   (`a = 4`, `b = 8` on `s_split_18`).
3. **A brand-new frame solver answers `Unsat`.**  Through `FrameSolver`
   (each logged lemma gated under an activation literal, solved under
   assumptions) the same frame and cube come back `Unsat`, the `mod`
   literal alone in the core – with a solver built for the occasion.
4. **The plain conjunction is wrong too.**  The frame's 16 lemmas and the
   cube answer `sat` when asserted together.  Add the three logged lemmas
   the frames have since deactivated (`b >= 0` at coefficients 8, 4, 2):
   nixie answers `unsat`, z3 `sat`.
5. **Fourteen assertions, two variables.**  A greedy reduction of that
   conjunction keeps the frame's cube and six of its lemmas
   (`nixie-solver/tests/false_unsat_lia_divmod.rs`): nixie `unsat`, z3
   `sat`, `x = 4`, `y = 8`.
6. **One invalid conflict.**  Of the 221 theory conflicts the run dumps
   (`NIXIE_THEORY_CONFLICT_DUMP`, each antecedent set re-checked by z3),
   exactly one is satisfiable:

   ```
   2a + 8 = 16·div(2a+8, 16) + mod(2a+8, 16)
   mod(a, 16) = 4
   a     = 16·div(a, 16)     + mod(a, 16)
   mod(2a+8, 16) = 0
   8a >= 17        2a < 17
   ```

   `a = 4` satisfies every line.  Every antecedent is a `div`/`mod`
   definition or a `mod` equality.

**The trigger is the shape of the system, not a constraint.**  Through
`FrameSolver` (27 log entries, levels `>= 3`):

| lemma log | answer |
|---|---|
| the frame's 16 lemmas | `Sat` |
| + `8b + 1 > 0` | `Unsat` |
| + `4b + 1 > 0` | `Unsat` |
| + `2b + 1 > 0` | `Unsat` |
| + all three | `Sat` |
| all 19 under one activation literal | `Sat` |

and through the plain conjunction the pattern inverts: any one of the three
keeps `sat`, all three give `unsat`.  A lemma about `b` refutes a formula
about `a`, and a third lemma restores it.

## What was ruled out

- **Stale state in a persistent solver.**  A cached frame solver does carry
  the wrong answer across levels (a concrete state is "blocked" at levels 2,
  3 and 4 alike while `F ∧ true` stays satisfiable) – but a brand-new
  `FrameSolver` answers wrong on its first query, and so does the one-shot
  CLI on a file.  The state is not the cause.
- **The frame's view of its lemmas.**  The logged set is the canonical frame
  plus the three inactive `b >= 0` lemmas, which exclude nothing.
- **`set_polarity_aware`.**  All three persistent solvers set it to `false`
  as the assumption check's contract asks, and the one-shot path (which does
  not) is wrong as well.
- **Gating and assumptions.**  The same frame gated under one activation
  literal and solved under assumptions is `Sat` in all four combinations of
  polarity mode and form (`nixie-solver/examples/repro_gated.rs`, not kept).
- **Model-based projection.**  The cubes contain the probe's model.

## Consequence

In Spacer the false conflict reads as a child "already blocked", and the
search ends `unknown` at its first such child: `s_split_18` in 1.8 s,
`fib_bench_safe_v1` in 0.6 s.  That is the least of it.  The instance is a
standalone `QF_LIA` file answered `unsat` where the answer is `sat`: no model
gate can catch that class, and the corpus's record of 0 contradictions says
only that it did not land on a task's final verdict.  A Spacer-side
mitigation was built and dropped – ask a fresh frame solver before giving up,
and re-run the child – sound, and on `fib_bench_safe_v1` it carried the
search to the deadline; it hides a wrong answer rather than fixing it.

## Next steps

1. The conflict's explanation: six literals, all `div`/`mod` definitions and
   `mod` equalities, reported as a conflict by the LIA search
   (`ArithSolver::check` → `lia_cuts_then_bnb`, the core of
   `bnb_unsat_core`).  A cut or a bound over the `div`/`mod` auxiliaries is
   either invalid or explained without all of its premises.
2. `nixie-solver/tests/audit_solver_p3c.rs` records a spurious `unsat`
   without `div`/`mod` (`lia_depth2_disjunction_is_sat`) and attributes it to
   theory-conflict learning in `nixie-sat`.  Two instances, one root is the
   thing to establish first – fix either and re-run the other's test.
3. `NIXIE_THEORY_CONFLICT_DUMP` printed each antecedent set with a name its
   own declaration line did not use, and `(mod x 16)` as `(modx 16)` – z3
   rejected the files as they stood.  Fixed 2026-12-14: the printer's
   `mod` token and one spelling for names
   (`2026-12-14-split-core-measurement.md`).

## Reproduction

```sh
cargo nextest run -p nixie-solver --all-features --run-ignored only \
    -E 'test(two_divmod)'          # left: [Unsat], right: [Sat]
RUST_LOG=nixie_spacer::pdr=trace target/release/nixie -v trace -t 5 \
    chc-comp/aeval-benchmarks/multi-phase/s_split_18_000.smt2
```
