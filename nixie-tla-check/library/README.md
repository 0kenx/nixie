# The carried library

Apalache's own texts for the community modules, which `nixie-tla` carries in
its binary so that `EXTENDS SequencesExt`, `Functions`, `FiniteSetsExt`,
`Folds` or `BagsExt` resolves without an installed library – as it does in
Apalache, which finds them in its jar.

They are the `__rewire_*_in_apalache.tla` files of Apalache 0.63.0's
`src/tla` (Apache-2.0, by the Apalache authors), copied verbatim except for
the module line and renamed to the module names they stand in for: plain
TLA+ over `__ApalacheFoldSet` and `__ApalacheFoldSeq`, whose *text* here is
the dummy Apalache documents (`__v`), and which the lowerer reads as the
folds they are in Apalache – never as their dummy bodies.

`Bags`, `TLC` and `Sequences` are SANY's own modules and are lowered by their
operators, as are `Apalache` and `Variants`; `NIXIE_TLA_LIB` still adds
directories, searched after the carried texts.
