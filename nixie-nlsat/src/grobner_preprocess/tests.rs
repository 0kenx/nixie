//! `tests`: tests for `grobner_preprocess`, kept in a file of their own so the
//! production module holds no test code (issue #64).

// Regression test for the thread-leak item: `compute_grobner_with_timeout`
// must refuse to spawn another background worker once
// `MAX_OUTSTANDING_GROBNER_THREADS` are already in flight, honestly
// reporting "skip" (`None`) instead of piling on an unbounded number of
// threads that can never be reclaimed.

// A completed computation must release its slot rather than leaking it
// forever, so the process doesn't permanently ratchet down towards the
// cap under ordinary (non-timing-out) usage.
