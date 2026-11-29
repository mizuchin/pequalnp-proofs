#!/usr/bin/env python3
"""Fast m for Direction-4 positive steps (edge-predicate, AND/OR gates).

Given n and an edge list, produce a monotone circuit with <= s gates
(s = 15 by default, the family mode) as fast as possible:

  0. isomorphism lookup (isoindex.py over the d4cc ground-truth DB):
     if the graph is isomorphic to a solved one, transport its CC along
     the isomorphism, verify on all rows, and finish with no search.
  1. constructions (all verified against the truth table):
     - grouping by a key set (greedy vertex cover / first endpoints /
       second endpoints): each edge assigned to one key endpoint u,
       term_u = u AND (OR of its assigned neighbours), shared OR pairs;
     - universal-vertex factorisation: if u is adjacent to (nearly) all
       others, f = B OR (x_u AND T), B = circuit for G-u, T = OR of the
       rest, sharing sub-ORs with B.
     If any construction has <= s gates, done without SAT.
  2. prefix portfolio: for the best constructions, fix the first K
     gates (depth order) in the CNF (genfind.py --fix, no --lex) for
     K in (3, 5, 8, 11) with a short budget each. A wrong prefix tends
     to die UNSAT in seconds; a right one cracks the instance.
  3. plain run (with --lex) on whatever budget remains.
  4. decode + verify on all rows; write the circuit file.

Usage: fastm.py N EDGES LEMMA_ID [S] [BUDGET_SEC]
EDGES like "04,14,24". Outputs: work/find/fastm_<LEMMA_ID>/.
"""
import os, subprocess, sys, time
from collections import defaultdict

try:
    import isoindex
except Exception:
    isoindex = None

HERE = os.path.dirname(os.path.abspath(__file__))
CADICAL = os.path.expanduser("~/workspace/pequalnp-muse/bin/cadical")
OPN = {"and": 0, "or": 1}


class Builder:
    def __init__(self, n):
        self.n = n
        self.gates = []
        self.memo = {}

    def add(self, op, a, b):
        if a > b:
            a, b = b, a
        key = (op, a, b)
        if key in self.memo:
            return self.memo[key]
        w = self.n + len(self.gates)
        self.gates.append(key)
        self.memo[key] = w
        return w

    def or_set(self, ws):
        ws = sorted(set(ws))
        while len(ws) > 1:
            nxt = []
            for i in range(0, len(ws) - 1, 2):
                nxt.append(self.add("or", ws[i], ws[i + 1]))
            if len(ws) % 2:
                nxt.append(ws[-1])
            ws = nxt
        return ws[0]


def group_build(n, edges, keys):
    """keys: vertex set; every edge must touch keys. Edge assigned to its
    key endpoint (if both, to the key whose group is currently smaller)."""
    b = Builder(n)
    groups = defaultdict(list)
    for u, v in edges:
        ku, kv = u in keys, v in keys
        if ku and kv:
            k, other = (u, v) if len(groups[u]) <= len(groups[v]) else (v, u)
        elif ku:
            k, other = u, v
        elif kv:
            k, other = v, u
        else:
            return None
        groups[k].append(other)
    terms = []
    for u in sorted(groups):
        nbrs = groups[u]
        t = b.add("and", u, nbrs[0]) if len(nbrs) == 1 else b.add("and", u, b.or_set(nbrs))
        terms.append(t)
    return b.gates, b.or_set(terms)


def layered_build(n, edges, keys):
    """Grouping variant that mirrors real CC circuits (see data/d4cc.jsonl):
    build ALL neighbourhood ORs first, then the ANDs, then the final OR
    tree. The first gates are ORs of input pairs in ~99% of real CCs,
    so this form's depth-ordered prefix is structurally much closer to
    a real circuit than the interleaved grouping order, even when its
    gate count is a few above the mixed grouping."""
    b = Builder(n)
    groups = defaultdict(list)
    for u, v in edges:
        ku, kv = u in keys, v in keys
        if ku and kv:
            k, other = (u, v) if len(groups[u]) <= len(groups[v]) else (v, u)
        elif ku:
            k, other = u, v
        elif kv:
            k, other = v, u
        else:
            return None
        groups[k].append(other)
    ors = {}
    for u in sorted(groups):
        nbrs = groups[u]
        ors[u] = b.or_set(nbrs) if len(nbrs) > 1 else nbrs[0]
    terms = [b.add("and", u, ors[u]) for u in sorted(groups)]
    return b.gates, b.or_set(terms)


def greedy_cover(n, edges):
    uncovered = set(range(len(edges)))
    cover = set()
    while uncovered:
        deg = defaultdict(int)
        for i in uncovered:
            u, v = edges[i]
            deg[u] += 1
            deg[v] += 1
        u = max(deg, key=lambda x: (deg[x], -x))
        cover.add(u)
        uncovered = {i for i in uncovered if u not in edges[i]}
    return cover


def factor_build(n, edges, u):
    """f = B OR (x_u AND T); B over G-u, T = OR of all vertices != u."""
    sub_edges = [(a, b) for a, b in edges if a != u and b != u]
    keys = greedy_cover(n, sub_edges)
    got = group_build(n, sub_edges, keys)
    if got is None:
        return None
    bgates, bout = got
    b = Builder(n)
    b.gates = list(bgates)
    for j, g in enumerate(bgates):
        b.memo[g] = n + j
    t = b.or_set([v for v in range(n) if v != u])
    out = b.or_set([bout, b.add("and", u, t)])
    return b.gates, out


def evaluate(n, gates, out, r):
    w = [(r >> i) & 1 for i in range(n)]
    for op, a, b in gates:
        w.append(w[a] & w[b] if op == "and" else w[a] | w[b])
    return w[out]


def check(n, gates, out, mask):
    return all(evaluate(n, gates, out, r) == (mask >> r) & 1 for r in range(1 << n))


def depth_order(n, gates, out):
    """Renumber gates by depth (inputs depth 0); returns (gates, out)."""
    depth = [0] * n + [0] * len(gates)
    for j, (op, a, b) in enumerate(gates):
        depth[n + j] = 1 + max(depth[a], depth[b])
    order = sorted(range(len(gates)), key=lambda j: (depth[n + j], j))
    remap = {n + old: n + new for new, old in enumerate(order)}
    new = []
    for old in order:
        op, a, b = gates[old]
        new.append((op, remap.get(a, a), remap.get(b, b)))
    return new, remap.get(out, out)


def fmt_circuit(n, gates, out):
    lines = [f"w{n + j} = {op}[{a}, {b}]" for j, (op, a, b) in enumerate(gates)]
    lean = ", ".join(
        f"⟨PEqualNP.CircuitLowerBounds.GateOp.{op}, [{a}, {b}]⟩" for op, a, b in gates
    )
    return lines, f"lean gates: [{lean}], output {out}"


def main():
    n = int(sys.argv[1])
    edges = []
    for tok in sys.argv[2].split(","):
        tok = tok.strip()
        if tok:
            edges.append((int(tok[0], 36), int(tok[1], 36)))
    lemma = sys.argv[3]
    s = int(sys.argv[4]) if len(sys.argv) > 4 else 15
    budget = int(sys.argv[5]) if len(sys.argv) > 5 else 900
    t0 = time.time()

    def el():
        return time.time() - t0

    mask = 0
    for r in range(1 << n):
        bits = [(r >> i) & 1 for i in range(n)]
        if any(bits[u] and bits[v] for u, v in edges):
            mask |= 1 << r
    wd = os.path.join(HERE, "work", "find", f"fastm_{lemma}")
    os.makedirs(wd, exist_ok=True)
    print(f"[{el():6.1f}s] {lemma}: n={n} edges={len(edges)} mask={mask:#x}", flush=True)

    cands = []
    cover = greedy_cover(n, edges)
    variants = [("cover", cover),
                ("first", {u for u, v in edges}),
                ("second", {v for u, v in edges})]
    for name, keys in variants:
        got = group_build(n, edges, keys)
        if got is None:
            print(f"[{el():6.1f}s] construction {name}: keys do not cover all edges", flush=True)
            continue
        gates, out = got
        assert check(n, gates, out, mask), f"construction {name} wrong"
        cands.append((len(gates), name, gates, out))
        print(f"[{el():6.1f}s] construction {name}: {len(gates)} gates (verified)", flush=True)
    for name, keys in variants:
        got = layered_build(n, edges, keys)
        if got is None:
            continue
        gates, out = got
        assert check(n, gates, out, mask), f"layered {name} wrong"
        cands.append((len(gates), f"layered-{name}", gates, out))
        print(f"[{el():6.1f}s] construction layered-{name}: {len(gates)} gates (verified)", flush=True)
    deg = defaultdict(int)
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    for u in range(n):
        if deg[u] >= n - 2:
            got = factor_build(n, edges, u)
            if got is not None:
                gates, out = got
                assert check(n, gates, out, mask), "factorisation wrong"
                cands.append((len(gates), f"factor{u}", gates, out))
                print(f"[{el():6.1f}s] construction factor{u}: {len(gates)} gates (verified)", flush=True)
    cands.sort(key=lambda c: c[0])

    def emit(gates, out, how):
        lines, lean = fmt_circuit(n, gates, out)
        path = os.path.join(wd, "circuit.txt")
        with open(path, "w") as f:
            f.write(f"{lemma} — monotone circuit, {len(gates)} gates, output wire {out}\n")
            f.write(f"found by: {how}\n\n")
            f.write("\n".join(lines) + f"\noutput: {out}\n\n{lean}\n")
        print(f"[{el():6.1f}s] CIRCUIT {len(gates)} gates via {how} -> {path}", flush=True)
        for ln in lines:
            print("   ", ln, flush=True)
        print(f"    output {out}", flush=True)

    iso_path = os.path.join(HERE, "iso_index.json")
    if isoindex is not None and os.path.exists(iso_path):
        try:
            hit = isoindex.lookup(isoindex.load_index(iso_path), n, edges)
        except Exception:
            hit = None
        if hit is not None:
            gates, out, src, m_iso = hit
            if len(gates) <= s and check(n, gates, out, mask):
                emit(gates, out,
                     f"isomorphism: transported CC of {src} (d4cc, m={m_iso})")
                return
            print(f"[{el():6.1f}s] iso hit {src} but transport failed "
                  f"verification; falling through", flush=True)

    if cands and cands[0][0] <= s:
        emit(cands[0][2], cands[0][3], f"construction {cands[0][1]} (no SAT)")
        return

    def solve(cnf, model, secs):
        try:
            run = subprocess.run([CADICAL, cnf, model], capture_output=True,
                                 text=True, timeout=secs)
            if "s SATISFIABLE" in run.stdout:
                return "SAT"
            if "s UNSATISFIABLE" in run.stdout:
                return "UNSAT"
            return "UNKNOWN"
        except subprocess.TimeoutExpired:
            return "TIMEOUT"

    def try_cnf(tag, extra_args, secs):
        cnf = os.path.join(wd, f"{tag}.cnf")
        model = os.path.join(wd, f"{tag}.out")
        gen = subprocess.run(
            [sys.executable, os.path.join(HERE, "genfind.py"), str(n), str(s),
             hex(mask), cnf, "--mono"] + extra_args,
            capture_output=True, text=True)
        print(f"[{el():6.1f}s] {tag}: {gen.stderr.strip().splitlines()[-1] if gen.stderr.strip() else ''}", flush=True)
        res = solve(cnf, model, secs)
        print(f"[{el():6.1f}s] {tag}: {res} (budget {secs}s)", flush=True)
        if res == "SAT":
            dec = subprocess.run(
                [sys.executable, os.path.join(HERE, "decode_find.py"), str(n), str(s),
                 hex(mask), model], capture_output=True, text=True)
            print(dec.stdout, flush=True)
            if "verified" in dec.stdout:
                print(f"[{el():6.1f}s] done: circuit decoded and verified ({tag})", flush=True)
                return True
            print("decode did not verify", file=sys.stderr, flush=True)
        return False

    # prefix portfolio over the two best constructions, plus the best
    # layered one (its OR-first prefix matches real CC shapes even when
    # its gate count is a few above the mixed grouping)
    pool = list(cands[:2])
    layered_best = [c for c in cands if c[1].startswith("layered-")]
    if layered_best and layered_best[0] not in pool:
        pool.append(layered_best[0])
    seen = set()
    for cnt, name, gates, out in pool:
        dgates, dout = depth_order(n, gates, out)
        assert check(n, dgates, dout, mask)
        for K in (3, 5, 8, 11):
            if K >= len(dgates) or el() > budget - 30:
                continue
            key = tuple(dgates[:K])
            if key in seen:
                continue
            seen.add(key)
            prefix = os.path.join(wd, f"prefix_{name}_{K}.txt")
            with open(prefix, "w") as f:
                for j in range(K):
                    op, a, b = dgates[j]
                    f.write(f"{j} {OPN[op]} {a} {b}\n")
            if try_cnf(f"fix_{name}_{K}", ["--fix", prefix], 90):
                return
    remaining = int(budget - el())
    if remaining > 30:
        if try_cnf("plain", ["--lex"], remaining):
            return
    print(f"[{el():6.1f}s] no circuit within budget; best construction "
          f"{cands[0][0] if cands else '-'} gates", flush=True)
    sys.exit(1)


if __name__ == "__main__":
    main()
