# Is either side of a sign split a refutation on its own?

> **Study** – dated 2026-12-14; the measurement the two sign-split studies
> left open.  It closes the precision lead by numbers: nothing behavioural
> landed from it.  What landed is the repair of the conflict dump it needed.

## Question

`2026-12-13-unsat-core-sign-split.md` made the conflict core of a sign
split the union of its two sides and measured its price at one task.  Two
sound ways to shrink it were named.  The second, handing the split to CDCL,
was tried and reverted the next day
(`2026-12-14-sign-split-handoff.md`).  The first – at the exit of a refuted
split, replay each side's atoms alone and export them when they are a
refutation by themselves – is worth building only if a side's atoms often
are one.  Unmeasured.  And behind it a plainer question: the unfixed search
exported the last side's atoms alone and seemed the faster for it – how
often was that clause even valid?

## Method

- A probe, not landed: at each refuted split the arithmetic solver keeps,
   per side, the atoms its own search collected and whether the nested
   search ran; when the solver exports a conflict that is that split's
   union, it writes three `QF_LIA` checks – the union, the first side's own
   atoms, the last side's own atoms – with every antecedent in its current
   polarity.
- z3 4.16.0 is the oracle, independent of the solver under test.
- Five tasks at 10 s: the three the sound core costs, `s_split_18` (a
   gain), `s_split_13` for volume.  `DRAGON_3_e1` and three ordinary tasks
   (`s_split_04`, `s_split_12`, `bouncy_symmetry`) exported no split
   conflict at all in 10 s.
- The probe was wrong twice before it was right, both times about nesting:
   splits nest up to a dozen levels deep on these tasks, and counters kept
   in shared fields read as "73 atoms collected before the split" where the
   outermost split had started from none; and an offline merge of two files
   whose `vv0` named different variables called 71 valid sets `sat`.  The
   table below is from per-invocation counters and a fourth file written by
   the probe itself.

## Result

212 split conflicts exported:

| task | conflicts | union refutes | first side alone | last side alone | first ∪ last | literals: union / first / last |
|---|---|---|---|---|---|---|
| `aeval-unsafe/s_split_21` | 73 | 73 | 70 | 0 | 73 | 35.4 / 33.6 / 1.8 |
| `multi-phase/s_split_13` | 95 | 95 | 58 | 5 | 95 | 48.9 / 34.6 / 14.3 |
| `extra-small-lia/s_multipl_17` | 19 | 19 | 15 | 1 | 19 | 27.9 / 25.4 / 2.5 |
| `multi-phase/s_split_18` | 24 | 24 | 19 | 0 | 24 | 13.2 / 11.9 / 1.3 |
| `lustre/metros_4_e2_968_e1_956` | 1 | 1 | 1 | 0 | 1 | 37.0 / 37.0 / 0.0 |
| all | 212 | **212** | 163 | **6** | 212 | |

1. **The union is a refutation** – 212 of 212, by an oracle, on real
   conflicts.  The argument of the fix, now checked.
2. **The old clause was invalid almost always.**  The last side's atoms
   alone refute in 6 of 212.  In 170 of 212 that side's nested search never
   ran: it died at its first LP solve after the split bound was set, and
   the atoms it cited do not refute anything without that bound.
3. **The union is exactly its two sides.**  Every traced export begins its
   outermost split from an empty collection; nothing else enters the core.
4. **The first side alone usually refutes – and is nearly the union's
   size.**  Its own search is the bulk of the clause: 33.6 of 35.4 literals
   on `s_split_21`, 34.6 of 48.9 on `s_split_13`.  Trimming to it saves two
   literals on average, fourteen at most.
5. **Split conflicts are rare.**  None in four of nine tasks sampled, one in
   `metros_4`, 19–95 per 10 s in the `s_split` family.

## Conclusion

- The per-side replay is not worth building: it would shorten clauses by
  about two literals.
- The three tasks the sound core costs were solved by a search guided by
  clauses that were almost never implied by the theory.
- If split-heavy tasks ever matter, the lever is the size of the first
  side's own union – the leaves of the branch-and-bound under it – not the
  split.

## The dump, repaired

The built-in oracle could not have run this.  `NIXIE_THEORY_CONFLICT_DUMP`
prints each antecedent set through `nixie-core`'s `ast::pp`, which wrote
`(modB 16)` for `(mod B 16)` – the one operator token without the trailing
space the others carry – and declared variables by their raw name
(`__sp_c#1#0`) above formulas that spelled them `__sp_c_1_0`.  z3 rejected
the files at their first assert.  Both are fixed in `ast::pp`: the token,
and one spelling of a name for the printer and for the declarations.  Two
tests pin them; each fails on the old printer.  The existing
`every_head_is_separated_from_its_arguments` enumerates every two-place
head but `mod`, which is how the first defect survived it.

With the fix, the dump's files are checked by z3 as they stand:

| input | conflicts dumped | parsed | antecedents `unsat` | with a `mod` atom |
|---|---|---|---|---|
| the fourteen-assertion instance | 207 | 207 | 207 | 206 |
| `s_split_18`, 5 s | 15 563 | 15 563 | 15 563 | 15 019 |
| `s_split_21`, 5 s | 16 466 | 16 466 | 16 466 | 15 246 |

Which is also the widest soundness check of the fixed search so far: 32
236 real theory conflicts, none invalid.

```sh
rm -rf /tmp/theory_conflicts
NIXIE_THEORY_CONFLICT_DUMP=100000 target/release/nixie -t 5 "$task"
for f in /tmp/theory_conflicts/*.smt2; do z3 "$f"; done | sort | uniq -c
```
