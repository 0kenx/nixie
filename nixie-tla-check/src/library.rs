//! The library `nixie-tla` carries in its binary: Apalache's own texts for
//! the community modules, so that `EXTENDS SequencesExt` resolves without
//! an installed library – as it does in Apalache, which finds them in its
//! jar.
//!
//! These are the `__rewire_*_in_apalache.tla` files of Apalache 0.63.0's
//! `src/tla` (Apache-2.0, the Apalache authors), renamed to the module
//! names they stand in for: plain TLA+ over `__ApalacheFoldSet` and
//! `__ApalacheFoldSeq`, which the lowerer reads as the folds they are in
//! Apalache, never as their dummy bodies. `Option.tla` is carried as it
//! stands. `Bags`, `TLC` and `Sequences` are
//! SANY's own modules and are lowered by their operators; `Apalache` and
//! `Variants` likewise. See `library/README.md`.

/// The carried library: `(module name, text)`.
pub fn apalache() -> impl IntoIterator<Item = (&'static str, &'static str)> {
    [
        ("SequencesExt", include_str!("../library/SequencesExt.tla")),
        ("Functions", include_str!("../library/Functions.tla")),
        (
            "FiniteSetsExt",
            include_str!("../library/FiniteSetsExt.tla"),
        ),
        ("Folds", include_str!("../library/Folds.tla")),
        ("BagsExt", include_str!("../library/BagsExt.tla")),
        // Apalache's `Option.tla` as it stands: plain TLA+ over `Variants`.
        ("Option", include_str!("../library/Option.tla")),
        (
            "__apalache_folds",
            include_str!("../library/__apalache_folds.tla"),
        ),
        (
            "__apalache_internal",
            include_str!("../library/__apalache_internal.tla"),
        ),
    ]
}
