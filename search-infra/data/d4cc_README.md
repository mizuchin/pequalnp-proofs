# Direction-4 (graph, m, circuit) database

Extracted 2026-11-29 from `upstream/main` (commit 807c06785) with
`search-infra/extract_db.py` and `search-infra/extract_cc.py`.

## d4db.jsonl — (graph, m) ground truth, 134 rows (131 trusted)

From merged floor lemmas (`graphGoal` / `Impossible` / `HasCircuitSize`
shapes). Each row: `{lemma, n, edges, floor, m, bounds_seen, suspect}`.
`m` is the graph's monotone minimum: circuits of size `floor` are
kernel-proven impossible even with one NOT gate. Three rows are flagged
`"suspect": true` (L_meta_2040, L_meta_3819, L_meta_5120): a verified
construction computes their graph in fewer than `m` gates, so those
lemmas must be a different shape (e.g. a two-circuit split) — do not use
them as ground truth.

Construction gap on the trusted rows (fastm.py grouping/factorisation):
exact 28, +1: 8, +2: 11, +3: 82 (mode), +4: 2, +8: 6. Constructions
usually sit ~3 gates above the true m.

## d4cc.jsonl — (graph, m, CC circuit), 887 rows, all verified

From merged transformation proofs that define `def CC : List Gate`
and split with `by_cases size : m <= gates.length`. Each row:
`{lemma, n, edges, m, cc: [[op, a, b], ...], out}`. Every CC was
re-simulated against its graph on all 2^n rows: 887/887 match.
m distribution: 15: 712, 16: 109, 14: 57, 13: 8, 12: 1.

## Shape of real CC circuits (887 rows)

- First gate is an OR in 878/887 (99%); the first third of gates is
  98.9% OR. ANDs concentrate in the middle and last thirds.
- Most common first gates: `or[6,7]` (196), `or[5,6]` (111),
  `or[5,7]` (110), `or[0,1]` (110).
- fastm.py's `layered_build` mirrors this: all neighbourhood ORs
  first, then the ANDs, then the final OR tree. Its gate count is
  usually within +1..+3 of m (exact on only 7/887), but its
  depth-ordered prefix is structurally close to real CCs, so fastm.py
  tries its K=3,5 prefixes alongside the mixed grouping's.

## Use

- fastm answer key: run fastm.py on a row's edges at s=m and compare
  time-to-circuit against the known m.
- Prefix material: first-K gates of real CCs (this file) and of
  `layered_build` outputs (fastm.py).
- Track 2 test bed: a generated file for a lemma in this DB must split
  at the recorded m and produce an m-gate circuit.
