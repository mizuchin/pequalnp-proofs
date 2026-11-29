#!/usr/bin/env python3
"""Extract (graph, m, CC circuit) from merged Direction-4 transformation
proofs (e.g. L_meta_36164): the file defines `def CC : List Gate := [...]`
(a monotone circuit) and its final theorem splits with
`by_cases size : m <= gates.length`, returning CC on the >= m branch.

Usage: extract_cc.py [git-ref] [out.jsonl]
Each row: {lemma, n, edges, m, cc: [[op, a, b], ...], out}
Rows whose CC does not reproduce the graph's edge function on all rows
are written with "verified": false and must be quarantined downstream.
"""
import json, re, subprocess, sys

REF = sys.argv[1] if len(sys.argv) > 1 else "upstream/main"
OUT = sys.argv[2] if len(sys.argv) > 2 else "work/find/d4cc.jsonl"
REPO = subprocess.run(["git", "rev-parse", "--show-toplevel"],
                      capture_output=True, text=True).stdout.strip()

CC_DEF = re.compile(r"def CC : List.*?Gate := \[(.*?)\]\n", re.S)
GATE = re.compile(r"⟨\.(or|and|not), \[(\d+), (\d+)\]⟩")
SPLIT = re.compile(r"by_cases size : (\d+) ≤ gates\.length")
OUTW = re.compile(r"⟨CC, (\d+),")
FLAT = re.compile(r"\[(\d+(?:, \d+)*)\] : List ℕ")
FIN_N = re.compile(r"\(x : Fin (\d+) → Bool")


def show(path):
    r = subprocess.run(["git", "show", f"{REF}:{path}"],
                       capture_output=True, text=True, cwd=REPO)
    return r.stdout if r.returncode == 0 else ""


def verify(n, gates, out, edges):
    for r in range(1 << n):
        w = [(r >> i) & 1 for i in range(n)]
        for op, a, b in gates:
            w.append(w[a] & w[b] if op == "and" else w[a] | w[b])
        want = 1 if any(w[u] and w[v] for u, v in edges) else 0
        if w[out] != want:
            return False
    return True


def main():
    lst = subprocess.run(["git", "grep", "-l", "def CC : List", REF, "--",
                          "lean/PEqualNP/Outside/"],
                         capture_output=True, text=True, cwd=REPO).stdout
    paths = [ln.split(":", 1)[1] for ln in lst.splitlines() if ":" in ln]
    print(f"{len(paths)} CC files at {REF}", file=sys.stderr)
    ok = bad = 0
    with open(OUT, "w") as f:
        for path in paths:
            text = show(path)
            m_cc = CC_DEF.search(text)
            m_split = SPLIT.search(text)
            m_out = OUTW.search(text)
            if not (m_cc and m_split and m_out):
                bad += 1
                continue
            gates = [(op, int(a), int(b)) for op, a, b in GATE.findall(m_cc.group(1))]
            if not gates or any(op == "not" for op, _, _ in gates):
                bad += 1
                continue
            # graph: longest flat Nat list in the final theorem statement
            final = text.rfind("theorem PEqualNP.Outside.")
            stmt = text[final:] if final >= 0 else text
            flats = FLAT.findall(stmt)
            if not flats:
                bad += 1
                continue
            nums = [int(x) for x in max(flats, key=len).split(",")]
            if len(nums) % 2:
                bad += 1
                continue
            edges = sorted({tuple(sorted((nums[i], nums[i + 1])))
                            for i in range(0, len(nums), 2)})
            m_n = FIN_N.search(stmt)
            n = int(m_n.group(1)) if m_n else max(max(e) for e in edges) + 1
            m = int(m_split.group(1))
            out = int(m_out.group(1))
            ok_verify = verify(n, gates, out, edges)
            rec = {"lemma": path.split("/")[-1][:-5], "n": n,
                   "edges": [list(e) for e in edges], "m": m,
                   "cc": [[op, a, b] for op, a, b in gates], "out": out,
                   "verified": ok_verify}
            f.write(json.dumps(rec) + "\n")
            ok += 1
            if not ok_verify:
                print(f"UNVERIFIED: {rec['lemma']}", file=sys.stderr)
    print(f"extracted {ok}, skipped {bad} -> {OUT}", file=sys.stderr)


if __name__ == "__main__":
    main()
