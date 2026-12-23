# The explicit search on the disk: what it holds, and what it finds

**Date:** 2026-12-22
**Branch:** `feat/tla-explicit-disk`, on `main` at `6de163a2`
**Engine:** `--engine=explicit` (`nixie-tla`, `nixie-tla-check`), release
profile, no LTO change; the binaries of `main` at `6de163a2` and of the
branch, both built in the same pool.

## The question

The explicit search kept every state in memory: a model that did not fit
swapped or was killed. `--max-memory=SIZE` stops it with `Unknown` past a
limit; `--disk=DIR` moves the earliest states to the disk instead. Three
things were wanted of the disk, and measured here:

1. the same verdicts, state counts and traces as the search in memory, on
   every number of threads;
2. no measurable cost with the options off;
3. that the disk **saves** memory – that a run on the disk holds less than
   one in memory, which is the point of it.

## The cells

The 72 configurations of mitos's corpus under `spec/formal` without a
`PROPERTY` (a property decided on the full graph is refused with the disk),
each at `--max-states=3000000`. The machine was loaded throughout (load
average 100 to 140 on 20 cores, other sessions building): wall times move
by a factor of two between runs, instruction counts do not.

## What was found on the way

The first disk held the same and cost more. On `paper/BuiltRuntime`
(166,012 states, 425,104 generated, depth 39) the search in memory peaked
at 32 to 45 MB of resident size; with every layer's states moved to the
disk, 64 to 120 MB, and twice the time. Three causes, each found with a
reading of the resident size between layers (`/proc/self/status`) and each
fixed:

1. **Every successor of a state on the disk was a candidate of every
   layer** – offered, keyed by its values, its invariants evaluated again –
   so a layer's work grew with its edges into the disk, not with its new
   states. The states a layer steps back to are, past the first time, the
   ones the layer before stepped back to: the **echo** (`compact::Echo`)
   keeps the rows and numbers of the states a merge finds again on the
   disk, for the threads of the layers after. A state is a candidate once.
   The echo must carry its entries forward: rebuilt from each merge's new
   hits alone, a state resolved through it was no candidate and so was not
   recorded, and every other layer offered the same states again.
2. **A first-time candidate was still checked** – its constraints, its
   invariants, their allocations – before the merge could learn the disk
   held it. A **Bloom filter** of the disk's rows (`disk::Bloom`, ten bits
   a state) says of a row that the disk does not hold it, which is certain,
   or that it may, which is not: a thread checks a successor at once where
   the filter says the disk does not hold it, and otherwise offers it
   unchecked; the merge checks the state itself, in the search's order,
   where the disk turns out not to hold it. On BuiltRuntime 23,044
   candidates were offered unchecked against 22,663 echo entries: nearly
   every deferral a true first hit, the false ones under a hundredth as
   sized.
3. **The compaction read sixteen runs at once**, each reader holding a
   block of 16,384 records and its bytes: on BuiltRuntime's row width some
   45 MB of transients at each compaction – more than the whole search
   held in memory. A reader's block is now sized in bytes (256 KB), and
   the writers' buffers too (128 KB); the spill no longer copies the rows.

## The numbers

**Parity.** The corpus's cells, each four ways: `main` in memory, the
branch in memory, the branch with every layer's states moved to the disk
(`--disk-after-states=0`) and past a thousand (`--disk-after-states=1000`):
exit code, states, generated and depth identical on every cell run – the
first 17, the larger among them (Trees 793,800 states, Chains 215,171,
BuiltRuntime 166,012, Addresses 48,459). Trees moved 792,832 states to the
disk and found what memory found. The wall times are the machine's: from
0.5× to 1.5× of the in-memory run's, with three runs of the corpus at
once on it.

**The options off.** `perf stat` instructions, `main` against the branch,
eight cells: 46.65 G against 45.75 G, a ratio of 0.98 (by cell 0.886 to
1.004, the low one a hybrid core's count). Nothing is read or counted
without `--max-memory`: the search's tables are summed only when a limit
is set, and the disk is made only with `--disk`.

**BuiltRuntime, one thread.** In memory 45 MB at the most; with the disk
at every layer 53 MB, past a thousand 48 MB; 5.1 s against 9.2 s and 6.9 s
on a tmpfs (`/dev/shm`), on a loaded machine. On the disk in `/tmp` the
same run took 20 to 30 s: the page cache's faults on a busy filesystem,
30,792 against 6,871, with the CPU time the same (5.9 s against 5.5 s).

**Under a limit.** BuiltRuntime at `--max-memory=40M`: in memory
`NoError` at 166,012 states, 38.7 MB at the most; with the disk 125,116
states, `Unknown` within the layer at depth 23, 41.8 MB, the search's
share 37.6 MB. At 32M without the disk: `Unknown` at 29,783 states. A
layer's own work is what ends a run under a tight limit, with or without
the disk, and on a model whose states are a few bytes each the disk has
little to give back: 166,012 rows are 7 MB of the 45.

## Verdict

- The disk finds what memory finds, at every thread count the tests ran
  (1, 2, 3, 8), and costs nothing when off.
- It saves what the rows and the index hold, no more: a model is worth
  moving to the disk when its states are more than some tens of
  megabytes, and the run's unaccounted part – the lowered terms, the
  values' trees, the evaluator's tables, the allocator's retention – is
  the same on both.
- A layer's work stays in memory: a layer whose candidates and offers
  do not fit the limit is `Unknown` with its count, with the disk or
  without. The next step is a thread spilling its candidates as it goes.

## Not measured

The corpus on eight threads against `main`; the LTO profile's memory; a
quiet machine's wall times; a state space past ten million states.
