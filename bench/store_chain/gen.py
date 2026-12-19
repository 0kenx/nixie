#!/usr/bin/env python3
"""Store-chain cells for the array lemma discipline (#158).

usage: gen.py N KIND TWIN [--sorts int|uf] [--seed S]

Two chains of N stores over one base array, read at one point ``sk(L, R)``
and asserted different.

KIND
  base   indices 1..N pairwise distinct; L writes 1..N-1 and then index 1
         again with e1, so index N is never written on the left; R is a
         shuffle of 1..N.
  rep    as base, but L's last write puts a *different* value (eN) on
         index 1: a repeated write whose order matters.
  alias  as rep, and index N is declared equal to index 1 (every other
         pair distinct), so R's eN write lands on L's e1 index.

TWIN
  sat    R is the shuffle above; the chains differ where the construction
         leaves them different (for `alias` the verdict then depends on the
         seed: ask a reference solver, see README).
  unsat  R receives every write of L, index 1's second write still after its
         first, so both chains have the same final content.

--sorts int (default) declares QF_AUFLIA with Int indices and elements;
--sorts uf declares QF_AUF with two uninterpreted sorts, which takes
arithmetic out of the picture while keeping every assertion.
"""
import argparse, random

p = argparse.ArgumentParser()
p.add_argument("N", type=int); p.add_argument("kind", choices=["base", "rep", "alias"]); p.add_argument("twin", choices=["sat", "unsat"])
p.add_argument("--sorts", choices=["int", "uf"], default="int"); p.add_argument("--seed", type=int, default=1)
a = p.parse_args()
N, kind, twin, seed, sorts = a.N, a.kind, a.twin, a.seed, a.sorts
random.seed(seed)
if sorts == "int":
    out = ["(set-logic QF_AUFLIA)", "(declare-fun a1 () (Array Int Int))"]; I, E = "Int", "Int"
else:
    out = ["(set-logic QF_AUF)", "(declare-sort I 0)", "(declare-sort E 0)", "(declare-fun a1 () (Array I E))"]; I, E = "I", "E"
for k in range(1, N + 1):
    out.append(f"(declare-fun e{k} () {E})"); out.append(f"(declare-fun i{k} () {I})")
for x in range(1, N + 1):
    for y in range(x + 1, N + 1):
        if kind == "alias" and {x, y} == {1, N}: continue
        out.append(f"(assert (not (= i{x} i{y})))")
if kind == "alias": out.append(f"(assert (= i1 i{N}))")
again = f"e{N}" if kind in ("rep", "alias") else "e1"
L_order = [(k, f"e{k}") for k in range(1, N)] + [(1, again)]
if twin == "unsat":
    first = [(k, f"e{k}") for k in range(2, N)]; random.shuffle(first)
    pos = random.randrange(len(first) + 1)
    R_order = first[:pos] + [(1, "e1")] + first[pos:] + [(1, again)]
else:
    R_order = [(k, f"e{k}") for k in range(1, N + 1)]; random.shuffle(R_order)
def chain(order):
    t = "a1"
    for k, v in order: t = f"(store {t} i{k} {v})"
    return t
L, R = chain(L_order), chain(R_order)
out.append(f"(declare-fun sk ((Array {I} {E}) (Array {I} {E})) {I})")
out.append(f"(assert (let ((v0 {L}) (v1 {R})) (let ((v2 (sk v0 v1))) (not (= (select v0 v2) (select v1 v2))))))")
out.append("(check-sat)")
print("\n".join(out))
