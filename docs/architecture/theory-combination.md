# Theory Combination in Nixie

> **Status (2026-11-28):** a design document, not a description of the
> code. The `NelsonOppenCombiner`, the coordinator and the convexity and
> partition-refinement machinery this page describes were never called by
> the solver and were removed in issue #60. The combination the solver
> performs is the equality sharing written in
> `nixie-solver/src/solver/theory_manager.rs` over a registry of
> `nixie_theories::Theory` slots; `docs/ARCHITECTURE.md` §5 "Adding a New
> Theory" is the recipe that compiles, and decision
> [0006](decisions/0006-theory-seam.md) records why this page's design was
> not wired in. It is kept as the record of the alternative.

## Overview
