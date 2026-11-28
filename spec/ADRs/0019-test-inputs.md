# 0019 – Test inputs come through one loader; a missing input fails loudly

**Date:** 2026-11-28 · **Status:** accepted

## Context

Tests read benchmark instances from several trees with ad-hoc path logic:
some resolved against the current directory, some against a hard-coded
machine path, some skipped silently when a file was absent. A soundness
regression test that silently skipped was a green run that had tested
nothing, and a fresh clone could not tell which tests needed which corpus.
Large fixtures could not be tracked at all under the repository's size
ceiling.

## Decision

1. Every test obtains its input through `nixie-testcorpus`, which resolves
   the path against the workspace root; there is no other way.
2. A test that needs an external corpus and finds it absent fails loudly
   with a diagnosis naming the file and the fix. `NIXIE_CORPUS_MISSING=skip`
   turns that into a visible skip for a run that deliberately goes without;
   it is never the default.
3. A fixture whose plain form exceeds the size ceiling is tracked
   xz-compressed and decompressed by the loader, so a soundness pin whose
   input is in no corpus runs in a fresh clone.
4. No tracked file exceeds the ceiling; a study's raw data stays under
   agent memory in pieces below it.
5. The corpora are fetched out of band and are never committed; one guide
   page says how.

## Consequences

- A green run means every soundness pin ran or said that it did not.
- A fresh clone runs every tracked-fixture test with no corpus at all, and
  the rest after one documented fetch.
- A test that reads a file by any other path is a gate failure waiting to
  be written, and a review finding until then.
