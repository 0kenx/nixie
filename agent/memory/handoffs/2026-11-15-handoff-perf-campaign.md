# Handoff: performance-optimization campaign (2026-11-15, HEAD `59e10174`)

Supersedes `agent/memory/handoffs/2026-11-14-handoff-perf-campaign.md` at the same HEAD lineage.  Read
`AGENTS.md` first – it is canonical.  New state this session added:

## Landed this session

* **`2382fdec` – soundness fix (false `unsat`)**: `flatten_bitwise`'s And
  arm folded chain constants with `c₁·c₂ mod 2ʷ` instead of `c₁ ∧ c₂`.
  Reachable by any *second* rewrite of a mask chain (pass-1 `bvor 0`
  elimination creates the adjacent-`bvand` nesting); reproducible as a
  standalone false `unsat` on the landed baseline (z3: `sat`).  Full bar:
  12 803 tests, parity 171/0/6, perf gate PASS.  **Bonus: the QF_BV
  170-sample went 143 → 145 solved, zero wrong verdicts.**  Study:
  `agent/memory/studies/2026-11-15-bv-andfold-soundness-and-termrules.md`.
* `59e10174` – that study (the decomposition below, the reverted port, and
  the re-arm recipe).

## Item #1 (BBB-32 / QF_BV class gap) – DIAGNOSIS REWRITTEN

The old reading ("blast/SAT over an uncollapsed miter, AIG hashing is the
fix") was two stale layers deep.  Measured decomposition (see study §1):

* **Our SAT core solves z3's own full-pipeline CNF for BBB-32 in 0.045 s**
  (kissat 0.028).  SAT core, BVE, and inprocessing are exonerated.
* The entire gap is the **blast encoding**: ours 185–220k vars /
  491–615k clauses vs z3's 59k/99k, and z3's post-blast
  `simplify + solve-eqs + aig` sharing passes we have no analog of.
* The z3 term rules the miter needs (`isolate_term`, `bv_le2extract`)
  were ported, fuzz-verified sound, and measured a **wash** (145=145 on
  the sample; worse with IR mode on BBB-32) – because our blast has no
  consumer for their output shapes.  Reverted; the exact re-arm recipe
  (including the no-re-entry rule: memo values are not keys) is in the
  study §4.

**New ranked precondition for the class:**
1. ~~re-screen `NIXIE_BV_IR=1`~~ – **DONE, decisively negative**
   (study addendum): 120/170 vs 143/170, `uclid` 16→2.  Default stays
   off; do not re-screen globally without a *per-class* gate, and the
   2026-09 gate study already found no blast-time separator – the
   family split suggests any separator lives at parse/cascade time
   (meganode-skip counters), not IR activity stats.
2. ~~blast sharing~~ – **two slices LANDED**: gate structural
   hashing (`254d79bf`: 145→149 sample, 88→91 miter) and the
   miter/const strength reductions (`73e9c641`: BBB-32 blast −38 %
   vars, 10 s→6.5 s, miter 89→91 – study §third addendum).  The
   instrument that drives further work: `NIXIE_BV_BLAST_STATS=trace`.
   **Architectural lesson recorded:** the unified route blasts at
   assert time and the parity pass asserts cascade rewrites
   *alongside* – term-level z3-parity rules cannot reach the unified
   blast; strength reductions must live in the encoders.  The
   follow-ups are all measured and recorded (study addenda 4–6):
   const-side comparison splits target the wrong atoms (BBB-32's
   remaining comparisons are var-vs-var); `NIXIE_BV_DEFER_BLAST=1`
   gives BBB-32 5× (2.2→0.44 s) but nets −6 over both screens
   (three sat→unknown model-path degradations included) – opt-in
   only, gated on a per-class gate if ever armed; blast-time
   monomial cancellation is a measured −2 (the pointer-chain idiom
   lives in the cascade output, not the originals).  The item's
   remaining moves: a defer-behind-gate, or accept the class gap and
   move to item #2 (DL/asp recognition – z3's simplify removes every
   bvsub there and our SAT core solves its CNF in 0.03 s).
3. The isolate/le2extract port is a confirmed wash even on miter
   families (88=88, zero flips on a 150-instance miter screen) – only
   re-arm it if a blast-sharing consumer lands (recipe in study §4).
4. **lean-BV v3 LANDED (`0ef7d9c7`)**: the `Constraint::BoolApp`
   truth-node gate – the third lean-BV installment (asp-class profile
   had 35–42 % of the solve in EUF congruence over comparison atoms).
   Full asp family strongly positive, zero wrong verdicts (study
   §seventh addendum).  The remaining asp-class gap vs z3 per the
   post-v3 profile is ordinary SAT search + the encoding (DL-as-BV
   recognition remains item #2's convergent target).
5. **Sydr ingestion wall, first fixes LANDED (`d1b0632b`)**: fragment-
   check memoization + hashed sweep dedup (counter-identical, serial
   Sydr 383 → 391; z3 419 – the remaining gap clusters in
   symbolic_memory/minigzip + hdp; yices is hard for both).
   **Next entry point (corrected attribution in study §eighth
   addendum):** one expensive check-side cascade pass (solve_equations
   over meganodes, the budgeted 2026-09 area) plus ~8 distinct
   per-assert DAG walkers – **the epoch marker LANDED (`e2bee28d`,
   serial Sydr 391→395), then the dense-slab `term_to_bv` memo
   (`2698d1f4`, killing the 6 %-of-run HashMap probes; 170-sample
   146→148, **ahead of z3's 146**) and the pop-gated on_backtrack
   eviction (`7a87764d`)** – see study §tenth addendum for the
   re-ranked walls: next tiers are genuine gate construction
   (assert-side) and the SAT-core propagate/scan kernel (check-side).
   **Campaign scoreboard: 148 vs z3's 146 on the stratified sample,
   zero wrong.**  Measurement lesson:
   parallel family scans undercount under 8× contention – matched-
   parallelism A/Bs are valid, absolute counts are not; record serial
   scans.

**Process traps hit this session (both corrected in-repo):** (a) the
A/B base arm ran a stale rules build – always dump-probe the binary's
rewrite signature before trusting an arm (one atom, one dump line);
(b) the `precompile/<sha>` cache entry was briefly poisoned the same
way – the fix protocol is: rebuild at HEAD, md5-match, dump-probe.

## Everything else from the 2026-11-14 handoff stands

Item #2 (theory_i_arith-class general arith, weeks-scale), item #3 (SAT
core on structured CNF – heuristic-class, pre-register).  Discipline,
profiling how-to (pprof sync harness, FP builds), corpora, verification
bar, precompile protocol – unchanged; see that handoff.

## Session-start checklist

1. `git log --oneline -15`, `git status` (expect clean at `59e10174` or
   descendants), `git worktree list`.
2. The 170-sample is regenerable: seed 20261115, 17/family over the 10
   families listed in the study §"Session data"; z3 verdicts cached at
   `/tmp/qfbv165.z3` are gone with the session – recompute once (~3 min,
   8-way parallel) and reuse for both arms.
3. When fuzzing via `NIXIE_BV_DUMP_PRE`: delete the dump file before
   every run – nixie skips the write on some decision paths and a stale
   dump silently re-checks the previous instance (two false alarms this
   session before the guard).


## Machine policy (2026-11-16, user directive)

All nixie instances were killed and benchmarks/tests are capped at 8
cores: `~/.cargo/config.toml` (`[build] jobs = 8`) for builds, and
`taskset -c 0-7` (or `--jobs 8` / `RAYON_NUM_THREADS=8`) for every
test/gate/benchmark run – see the new section in AGENTS.md.  This is
also the fix for the wall-clock test flakes under load 30+.

- **Blastable-memo hardening LANDED (`915c5828`)**: solver-owned memo
  (thread-local TermId collision across managers – nixie-py two-Context
  shape; unit regression fails on the old code), spacer DEEP_STACK
  128 KiB → 1 MiB with the margin-razor incident documented (study
  §eleventh addendum).  Counter-identical on all four probe cells vs
  2698d1f4.  NOTE: `precompile/7a87764d` was deleted by a cleanup pass –
  2698d1f4 is the pre-memo-fix arm now.

- **Per-assert feature-walk gates LANDED (`d9b5ae92`)**: memoized
  negatives (contains_quantifier per-node skips; new set/bag + ite
  manager memos; solver-owned array_free_memo; the next_skolem_id==0
  no-skolems gate).  170-sample **150 vs z3's 146**; counter-identical;
  full bar green.  Next assert-side tiers per study §twelfth addendum:
  gate construction itself, elim_uncnstr, the check-side cascade.

- **Two more memoized detection walks LANDED (`cf0d3919`)**: array-scan
  + nonlinear-Mul (study §thirteenth addendum; NIA can't be flag-gated
  – Mul hides in unencoded quantifier bodies).  Counter-identical;
  matched A/B 148=148 (zero flips – profile-only win today).

- **Sydr family re-measured at `eb704996`: 395/535 (z3 419)** –
  count stable since the epoch landing; remaining gap is search-side
  (minigzip 31 TOs + hdp 8; master/yices ≈ 90 are mutual).  See study
  §fifteenth addendum for the honest next-lever list.

- **solve_equations mentions memo LANDED (`c1815406`)**: per-call
  (term, var) pair memo – the 4×-per-pair mentions walks collapse to
  1× (study §sixteenth addendum).  Counter-identical incl. the uclid
  define-chain class; matched A/B 147=147.

- **ASP re-truthed + incremental constraint sweep LANDED (`0160249d`)**:
  the historical asp z3-gap was a filename-`=` artifact (z3 errors on
  such paths) – true picture z3 4/17, nixie 3/17, gap = one cell +
  constant factor.  The sweep-cursor landing: duthen-50 14.5→12.4 s,
  duthen-57 8.8→7.2 s.  Measurement lesson: quote z3 through a clean
  temp filename whenever the corpus name contains `=` (study §17).

- **on_backtrack scan wall fixed (`d5f9c998`)**: watermark + parallel
  levels array + boundary-started removal loop (no sortedness
  assumption needed – the fourteenth addendum's concern is moot for
  this design).  duthen-50 19–29 s → 13.1–13.6 s matched-load;
  budget_bitblast hardened to a counter budget.  duthen-50 still
  exceeds the 10 s family cap (~13 s unbounded) – the residue is SAT
  kernel.  Gate-load lesson recorded (study §eighteenth addendum).

- **SAT kernel item 1 LANDED (`71fc681d`)**: BIG overflow presence
  bitset – extra_list 23.8%→0.0% of duthen-50, −9.7% total samples,
  counter-identical incl. a DIMACS gate cell.  Identity checks now
  assert non-empty verdicts (the exec-127 empty-vs-empty lesson).
  Next kernel tiers (study §nineteenth addendum): deletion/restart
  scheduling (22.8 %, matched-null apparatus required), scan_list/
  live_clause (algorithm-inherent or corpus-negative CSR territory;
  the inline blocker is already present).

- **Session-cumulative Sydr: 410/535 (z3 419)** – +15 cells this
  session's landings; minigzip timeouts 31→21 (study §twenty-second
  addendum).  on_backtrack residual parked (three refuted cost
  models, §21).  Remaining gap: minigzip+hdp, search-side.

- **SAT kernel item 2 LANDED (`f0d90b3e`)**: mid-search BIG fold –
  the 81 %-nonempty overflow case (minigzip class) folds into the CSR
  at a doubling trigger; extra_list 20.5%→0, counter-identical, gate
  PASS.  Targets exactly the 21-timeout minigzip cluster.

- **hdp class opened + model-eval pass memo LANDED (`55560115`)**:
  hdp/3128 −25 % (one shared memo per certification pass);
  counter-identical; family 6=6 matched (no cap crossing – hdp's cap
  cells sit far out).  hdp profile: inprocessing ≈ 42 % – the top
  remaining matched-null target (study §twenty-fourth addendum).

- **SCC single-borrow micro-fix LANDED (`cba90f2e`)**: −6 % hdp/3128,
  counter-identical, bar green.  Inprocessing schedule remains the
  matched-null session target.

- **Theory-callback bookkeeping examined, load-bearing (§26)**:
  assigned_level's clears are the liveness authority – kept.  duthen-50
  arithmetic: −23 % needed to cross its cap; micro-vein closed – the
  crossing path is the deletion/restart matched-null session (24.9 %
  of that cell) and propagation.  live_clause 14→2.5 % (fold benefit).

- **Inprocessing interval 2000 LANDED (`ad7e845b`)**: SMT-path default
  re-measured (monotone deterministic response, treatment/null 0.78×,
  141/170 cells bit-identical, 27→28 affected cells) – duthen-50
  crosses to 7.1 s, **asp sample 4 = z3's 4 (family gap closed)**.
  Study §27 carries the evidence chain + the stderr/process notes.


## New-targets survey (2026-11-19, post-interval-landing)

Definitive Sydr census (535 cells, matched interleaved, load-caveated):
**nixie 388 vs z3 419 – gap 49, ahead 18, 0 disagreements.**  Gap
clusters: minigzip block 33 (predicate_562..704), hdp 10, misc 9
(cjpeg/1199, readelf/7707+2966, bst/cjpeg/744, bst/yices/2921,
bzip2recover/2763, yices/1420, yodl/4996, libxml/14352).  We AHEAD:
pk2bm x10, faad x5, yices x2, jasper – z3 fails whole subfamilies we
solve.

Ranked targets (profiles on record):
1. **subtree_bool_atoms' hash storm (hdp class)** – 37.1 % of
   hdp/3365 (assert side 69 %, assert_fold 39 %), 35.1 % inside
   `HashSet::insert`: per-node per-assert Boolean-atom sets built by
   element-wise hashed unions.  Fix shapes: sorted-SmallVec sets
   (hash-free merge unions), or a manager-level per-term memo (the
   sets are immutable term properties).  Counter-identical by
   construction; ceiling ~-30 % of the class – the 10 hdp gap cells
   sit at 11-14 s, crossing needs ~-25 %.
2. **minigzip watch-scan block (33 cells)** – the pure SAT-kernel
   shape: propagate 36.5 % with scan_list 15.7 % + WatchCursor::next
   15.3 %; prefetch_watch_payload was 13.6 % on duthen-50 (3 prefetch
   issues per binary assignment – over-issue audit is the untried,
   counter-safe entry; the CSR flip stays corpus-negative).
3. **Misc 9 singles** – one profiling pass to test for a shared
   shape; individually low ROI.
