#!/usr/bin/env python3
"""Isomorphism index over the Direction-4 ground-truth DB (d4cc.jsonl).

Implements Appendix A-0 of cube-splitting-design.md: before any search,
canonicalise the query graph and look it up among the known
(graph, m, CC) rows. On a hit, transport the stored circuit along the
isomorphism; the caller verifies it on all rows before trusting it.

Canonical form: 1-WL colour refinement partitions the vertices; the
canonical adjacency bitmask is the minimum over all permutations that
respect the colour classes (labels are assigned blockwise, classes in
colour order). For the n <= 10 graphs of this family the class-size
product stays small; a guard skips the lookup if it ever explodes.

Conventions: a perm p is a list with new_label = p[old_label].
canonical() returns (key, p) with key = f"{n}:{mask}" the minimal
relabeled adjacency bitmask. Transport: stored row has perm ps, the
query has perm pq; stored vertex v corresponds to query vertex
pq^{-1}(ps(v)).

CLI:
  isoindex.py build D4CC_JSONL INDEX_JSON
  isoindex.py lookup INDEX_JSON N EDGES     (EDGES like "04,14,24")
Module use (fastm): load_index(path), lookup(index, n, edges).
"""
import itertools, json, math, sys
from collections import defaultdict

PERM_GUARD_BUILD = 20_000_000
PERM_GUARD_QUERY = 2_000_000


def wl_classes(n, edges):
    """1-WL refinement; returns colour classes (lists of vertices),
    ordered by colour."""
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    color = [len(adj[v]) for v in range(n)]
    while True:
        sigs = []
        for v in range(n):
            sigs.append((color[v], tuple(sorted(color[u] for u in adj[v]))))
        uniq = sorted(set(sigs))
        rank = {s: i for i, s in enumerate(uniq)}
        new = [rank[s] for s in sigs]
        if len(uniq) == len(set(color)):
            color = new
            break
        color = new
    classes = defaultdict(list)
    for v in range(n):
        classes[color[v]].append(v)
    return [classes[c] for c in sorted(classes)]


def canonical(n, edges, guard):
    """(key, perm) or None if the class-permutation product exceeds
    the guard. perm maps old label -> canonical label."""
    classes = wl_classes(n, edges)
    total = 1
    for c in classes:
        total *= math.factorial(len(c))
        if total > guard:
            return None
    edge_set = {tuple(sorted(e)) for e in edges}
    best_mask = None
    best_perm = None
    # positions: blockwise intervals in class order
    blocks = []
    pos = 0
    for c in classes:
        blocks.append((c, list(range(pos, pos + len(c)))))
        pos += len(c)
    per_block = [list(itertools.permutations(members)) for members, _ in blocks]
    for combo in itertools.product(*per_block):
        perm = [0] * n
        for (members, positions), chosen in zip(blocks, combo):
            for old, p in zip(chosen, positions):
                perm[old] = p
        mask = 0
        for u, v in edge_set:
            a, b = perm[u], perm[v]
            if a > b:
                a, b = b, a
            mask |= 1 << (a * n + b)
        if best_mask is None or mask < best_mask:
            best_mask = mask
            best_perm = perm
    return f"{n}:{best_mask}", best_perm


def evaluate(n, gates, out, r):
    w = [(r >> i) & 1 for i in range(n)]
    for op, a, b in gates:
        w.append(w[a] & w[b] if op == "and" else w[a] | w[b])
    return w[out]


def graph_mask(n, edges):
    mask = 0
    for r in range(1 << n):
        bits = [(r >> i) & 1 for i in range(n)]
        if any(bits[u] and bits[v] for u, v in edges):
            mask |= 1 << r
    return mask


def build(d4cc_path, index_path):
    index = {}
    stats = {"rows": 0, "skipped_perm_guard": 0, "cc_unverified": 0,
             "m_conflicts": []}
    m_by_key = {}
    for ln in open(d4cc_path):
        row = json.loads(ln)
        n, edges, m = row["n"], [tuple(e) for e in row["edges"]], row["m"]
        gates = [(op, a, b) for op, a, b in row["cc"]]
        out = row["out"]
        if not all(evaluate(n, gates, out, r) == ((graph_mask(n, edges) >> r) & 1)
                   for r in range(1 << n)):
            stats["cc_unverified"] += 1
            continue
        got = canonical(n, edges, PERM_GUARD_BUILD)
        if got is None:
            stats["skipped_perm_guard"] += 1
            continue
        key, perm = got
        if key in m_by_key and m_by_key[key] != m:
            stats["m_conflicts"].append((row["lemma"], key, m_by_key[key], m))
        m_by_key[key] = m
        index.setdefault(key, []).append(
            {"lemma": row["lemma"], "m": m, "cc": row["cc"], "out": out,
             "perm": perm})
        stats["rows"] += 1
    stats["keys"] = len(index)
    stats["multi_row_keys"] = sum(1 for v in index.values() if len(v) > 1)
    with open(index_path, "w") as f:
        json.dump(index, f)
    return stats


def load_index(path):
    with open(path) as f:
        return json.load(f)


def lookup(index, n, edges):
    """Returns (gates, out, src_lemma, m) with the circuit transported
    to the query graph's labels, or None. The caller MUST verify the
    transported circuit on all rows before using it."""
    got = canonical(n, [tuple(e) for e in edges], PERM_GUARD_QUERY)
    if got is None:
        return None
    key, pq = got
    rows = index.get(key)
    if not rows:
        return None
    inv_pq = [0] * n
    for old, new in enumerate(pq):
        inv_pq[new] = old
    for row in rows:
        ps = row["perm"]
        # stored vertex v -> query vertex inv_pq[ps[v]]
        phi = [inv_pq[ps[v]] for v in range(n)]
        gates = []
        for op, a, b in row["cc"]:
            gates.append((op,
                          phi[a] if a < n else a,
                          phi[b] if b < n else b))
        return gates, row["out"], row["lemma"], row["m"]
    return None


def main():
    if sys.argv[1] == "build":
        stats = build(sys.argv[2], sys.argv[3])
        print(json.dumps(stats, indent=1))
    elif sys.argv[1] == "lookup":
        index = load_index(sys.argv[2])
        n = int(sys.argv[3])
        edges = []
        for tok in sys.argv[4].split(","):
            tok = tok.strip()
            if tok:
                edges.append((int(tok[0], 36), int(tok[1], 36)))
        got = lookup(index, n, edges)
        if got is None:
            print("MISS")
            return
        gates, out, lemma, m = got
        mask = graph_mask(n, edges)
        ok = all(evaluate(n, gates, out, r) == ((mask >> r) & 1)
                 for r in range(1 << n))
        print(f"HIT {lemma} m={m} gates={len(gates)} verified={ok}")


if __name__ == "__main__":
    main()
