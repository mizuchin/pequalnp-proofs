#!/usr/bin/env python3
"""Extract (graph, m) ground truth from merged Direction-4 floor lemmas.

Target shape (e.g. L_meta_3887): the file embeds a search engine and ends
with `theorem PEqualNP.Outside.L_meta_XXXX : ... x3.size <= (k : N) ...
[edge pairs].any ...`, plus `Impossible true (graphGoal <mask>) k` and
`signedImpossible (hk : k <= k)`. The graph's monotone minimum is then
m = k + 1 (floor k is kernel-proven impossible, even with one NOT).

Usage: extract_db.py [git-ref] [out.jsonl]
Iterates files under lean/PEqualNP/Outside/ at the ref that mention
graphGoal, parses each, writes one JSON object per lemma:
{lemma, n, edges, floor, m, bounds_seen}
"""
import json, re, subprocess, sys
from collections import Counter

REF = sys.argv[1] if len(sys.argv) > 1 else "upstream/main"
OUT = sys.argv[2] if len(sys.argv) > 2 else "work/find/d4db.jsonl"
REPO = subprocess.run(["git", "rev-parse", "--show-toplevel"],
                      capture_output=True, text=True).stdout.strip()

PAIR = re.compile(r"\(\((\d+) : Fin \(\d+ : ℕ\)\), \((\d+) : Fin \(\d+ : ℕ\)\)\)")
IMP = re.compile(r"Impossible true \(graphGoal \d+\) (\d+)")
HK = re.compile(r"signedImpossible \{[^}]*\} \(hk : k ≤ (\d+)\)")
SIZE = re.compile(r"\.size ≤ \((\d+) : ℕ\)")
FINAL = re.compile(r"^theorem PEqualNP\.Outside\.(L_\w+) ", re.M)
# Shape B: pure lower bound. `... HasCircuitSize N (fun x => (x a && x b)
# || ...) t -> M <= t` in the final theorem: m = M directly.
SHAPE_B = re.compile(
    r"HasCircuitSize (\d+) \(fun x : Fin \d+ → Bool => (.*?)\) t → (\d+) ≤ t",
    re.S)
EDGE_B = re.compile(r"\(x (\d+) && x (\d+)\)")
# Shape A2 (e.g. L_meta_3277): the graph is the trailing disjunction
# `x6 (a : Fin (n : N)) && x6 (b : Fin (n : N)) || ...` in the statement;
# the bracketed pair list there is the candidate extra edge, NOT the graph.
DISJ = re.compile(r"x\d+ \((\d+) : Fin \(\d+ : ℕ\)\) && x\d+ \((\d+) : Fin \(\d+ : ℕ\)\)")


def show(path):
    r = subprocess.run(["git", "show", f"{REF}:{path}"],
                       capture_output=True, text=True, cwd=REPO)
    return r.stdout if r.returncode == 0 else ""


def main():
    lst = subprocess.run(["git", "grep", "-l", "graphGoal", REF, "--",
                          "lean/PEqualNP/Outside/"],
                         capture_output=True, text=True, cwd=REPO).stdout
    paths = [ln.split(":", 1)[1] for ln in lst.splitlines() if ":" in ln]
    print(f"{len(paths)} candidate files at {REF}", file=sys.stderr)
    ok = bad = 0
    with open(OUT, "w") as f:
        for path in paths:
            text = show(path)
            if not text:
                bad += 1
                continue
            finals = list(FINAL.finditer(text))
            if not finals:
                bad += 1
                continue
            stmt = text[finals[-1].start():]
            stmt = stmt.split(":= by", 1)[0]
            if re.search(r"\.size \+ \S+\.size ≤", stmt):
                # two-circuit split lemma: the bound is on a sum of two
                # circuit sizes, not this graph's monotone minimum
                bad += 1
                continue
            # Shape A2/A: graph inside the final statement itself.
            a_edges = None
            if "].any fun" in stmt:
                a_edges = sorted({tuple(sorted((int(a), int(b))))
                                  for a, b in PAIR.findall(stmt)})
            else:
                dj = DISJ.findall(stmt)
                if len(dj) >= 3:
                    a_edges = sorted({tuple(sorted((int(a), int(b))))
                                      for a, b in dj})
            if a_edges:
                # The statement's own bound is authoritative; internal
                # engine bounds (Impossible / signedImpossible) can be
                # for restricted input sets and may differ.
                stmt_bounds = SIZE.findall(stmt)
                if stmt_bounds:
                    floor = int(stmt_bounds[0])
                    seen = {"stmt": floor}
                else:
                    bounds = Counter()
                    for rx in (IMP, HK):
                        for v in rx.findall(text):
                            bounds[int(v)] += 1
                    if not bounds:
                        a_edges = None
                    else:
                        floor = bounds.most_common(1)[0][0]
                        seen = dict(bounds)
                if a_edges:
                    rec = {"lemma": finals[-1].group(1),
                           "n": max(max(e) for e in a_edges) + 1,
                           "edges": [list(e) for e in a_edges],
                           "floor": floor, "m": floor + 1,
                           "bounds_seen": seen}
                    f.write(json.dumps(rec) + "\n")
                    ok += 1
                    continue
            mb = SHAPE_B.search(stmt)
            if mb and "Fin (" not in mb.group(2) and len(EDGE_B.findall(mb.group(2))) >= 3:
                edges = sorted({tuple(sorted((int(a), int(b))))
                                for a, b in EDGE_B.findall(mb.group(2))})
                if edges:
                    n = int(mb.group(1))
                    rec = {"lemma": finals[-1].group(1), "n": n,
                           "edges": [list(e) for e in edges],
                           "floor": int(mb.group(3)) - 1,
                           "m": int(mb.group(3)),
                           "bounds_seen": {"shapeB": 1}}
                    f.write(json.dumps(rec) + "\n")
                    ok += 1
                    continue
            edges = sorted({tuple(sorted((int(a), int(b))))
                            for a, b in PAIR.findall(stmt)})
            bounds = Counter()
            for rx in (IMP, HK, SIZE):
                for v in rx.findall(text if rx is not SIZE else stmt):
                    bounds[int(v)] += 1
            if not edges or not bounds:
                bad += 1
                continue
            floor = bounds.most_common(1)[0][0]
            n = max(max(e) for e in edges) + 1
            rec = {"lemma": finals[-1].group(1), "n": n,
                   "edges": [list(e) for e in edges],
                   "floor": floor, "m": floor + 1,
                   "bounds_seen": dict(bounds)}
            f.write(json.dumps(rec) + "\n")
            ok += 1
    print(f"extracted {ok}, skipped {bad} -> {OUT}", file=sys.stderr)


if __name__ == "__main__":
    main()
