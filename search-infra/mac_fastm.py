#!/usr/bin/env python3
"""Mac batch benchmark for the Direction-4 fast path.

For each embedded instance (graph + proven m, extracted from merged
proofs), try to FIND an m-gate monotone circuit and time it:
  1. grouping/factorisation constructions (instant if one hits m);
  2. prefix portfolio: first K gates (depth order) of the two best
     constructions fixed in the CNF, K in (3, 5);
  3. plain CNF with --lex.
Solving uses python-sat (Cadical195 preferred) with doubling wall-clock
budget rounds per attempt (interrupt timers). Results are appended line by line to
mac_fastm_results.txt next to this script, so stopping at any time
keeps the results. Put this file in the same folder as genfind.py and
decode_find.py.

Run:  caffeinate -i nohup /usr/bin/python3 mac_fastm.py > mac_fastm.log 2>&1 &
"""
import json, os, subprocess, sys, time
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
RESULTS = os.path.join(HERE, "mac_fastm_results.txt")
WORK = os.path.join(HERE, "mac_fastm_work")
os.makedirs(WORK, exist_ok=True)
FIX_CAP = 300                # wall seconds per prefix attempt
PLAIN_CAP = 600              # wall seconds for the plain attempt
INSTANCE_CAP = 1800          # wall seconds per instance
OPN = {"and": 0, "or": 1}

INSTANCES = [{"lemma": "L_meta_8525", "n": 8, "edges": [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 5], [3, 6], [4, 7], [5, 6], [6, 7]], "m": 13}, {"lemma": "L_meta_8531", "n": 8, "edges": [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [3, 5], [4, 6], [5, 6], [5, 7], [6, 7]], "m": 13}, {"lemma": "L_meta_8533", "n": 8, "edges": [[0, 1], [0, 2], [0, 3], [1, 2], [1, 4], [2, 5], [3, 6], [4, 6], [5, 7], [6, 7]], "m": 13}, {"lemma": "L_meta_4352", "n": 9, "edges": [[0, 1], [0, 4], [0, 5], [1, 2], [1, 6], [2, 3], [2, 7], [3, 4], [3, 8], [5, 7], [5, 8], [6, 8]], "m": 13}, {"lemma": "L_meta_8449", "n": 8, "edges": [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [1, 5], [2, 6], [3, 4], [5, 7], [6, 7]], "m": 14}, {"lemma": "L_meta_8453", "n": 8, "edges": [[0, 1], [0, 2], [0, 3], [0, 4], [1, 2], [3, 5], [3, 6], [4, 7], [5, 6], [5, 7]], "m": 14}, {"lemma": "L_meta_8459", "n": 8, "edges": [[0, 1], [0, 2], [0, 3], [1, 2], [1, 4], [3, 5], [3, 6], [4, 5], [4, 7], [6, 7]], "m": 14}, {"lemma": "L_meta_10414", "n": 9, "edges": [[0, 4], [0, 6], [1, 5], [1, 7], [2, 6], [2, 7], [2, 8], [3, 7], [4, 8], [5, 8]], "m": 14}, {"lemma": "L_meta_10830", "n": 9, "edges": [[0, 4], [0, 6], [0, 7], [1, 5], [1, 6], [2, 6], [2, 8], [3, 7], [3, 8], [4, 7], [5, 8]], "m": 15}, {"lemma": "L_meta_10838", "n": 9, "edges": [[0, 4], [0, 6], [0, 7], [1, 5], [1, 7], [1, 8], [2, 6], [2, 8], [3, 7], [5, 8], [6, 8]], "m": 15}, {"lemma": "L_meta_10976", "n": 9, "edges": [[0, 4], [0, 7], [1, 5], [1, 7], [1, 8], [2, 6], [2, 8], [3, 8], [4, 7], [6, 8], [7, 8]], "m": 15}, {"lemma": "L_meta_10980", "n": 9, "edges": [[0, 4], [0, 7], [0, 8], [1, 5], [1, 8], [2, 6], [2, 8], [3, 7], [5, 8], [6, 8], [7, 8]], "m": 15}, {"lemma": "L_meta_11028", "n": 9, "edges": [[0, 4], [0, 5], [0, 6], [1, 4], [1, 7], [2, 5], [2, 7], [2, 8], [3, 6], [3, 8], [4, 7], [6, 8]], "m": 16}, {"lemma": "L_meta_11042", "n": 9, "edges": [[0, 4], [0, 7], [1, 5], [1, 8], [2, 6], [2, 8], [3, 7], [3, 8], [4, 7], [5, 8], [6, 8], [7, 8]], "m": 16}, {"lemma": "L_meta_6003", "n": 9, "edges": [[0, 1], [0, 4], [0, 5], [1, 2], [1, 6], [2, 3], [2, 7], [3, 4], [3, 8], [5, 7], [5, 8], [6, 8]], "m": 16}, {"lemma": "L_meta_6432", "n": 9, "edges": [[0, 1], [0, 4], [0, 5], [1, 2], [1, 6], [2, 3], [2, 7], [3, 4], [3, 8], [5, 7], [5, 8], [6, 8]], "m": 16}, {"lemma": "L_meta_17611", "n": 10, "edges": [[0, 1], [0, 4], [0, 5], [1, 2], [1, 6], [2, 3], [2, 7], [3, 4], [3, 8], [4, 9], [5, 7], [5, 8], [6, 8], [6, 9], [7, 9]], "m": 18}, {"lemma": "L_meta_5790", "n": 10, "edges": [[0, 1], [0, 4], [0, 5], [1, 2], [1, 6], [2, 3], [2, 7], [3, 4], [3, 8], [4, 9], [5, 7], [5, 8], [6, 8], [6, 9], [7, 9]], "m": 18}, {"lemma": "L_meta_18007", "n": 10, "edges": [[0, 1], [0, 2], [0, 4], [0, 5], [1, 2], [1, 6], [2, 3], [2, 7], [3, 4], [3, 8], [4, 9], [5, 7], [5, 8], [6, 8], [6, 9], [7, 9]], "m": 18}, {"lemma": "L_meta_18511", "n": 10, "edges": [[0, 1], [0, 2], [0, 4], [0, 5], [1, 2], [1, 6], [2, 3], [2, 7], [3, 4], [3, 8], [4, 9], [5, 7], [5, 8], [6, 8], [6, 9], [7, 9]], "m": 18}, {"lemma": "L_meta_5236", "n": 10, "edges": [[0, 1], [0, 4], [0, 5], [1, 2], [1, 6], [2, 3], [2, 7], [3, 4], [3, 8], [4, 9], [5, 7], [5, 8], [6, 8], [6, 9], [7, 9]], "m": 19}, {"lemma": "L_meta_6030", "n": 10, "edges": [[0, 1], [0, 2], [0, 4], [0, 5], [1, 2], [1, 6], [2, 3], [2, 7], [3, 4], [3, 8], [4, 9], [5, 7], [5, 8], [6, 8], [6, 9], [7, 9]], "m": 19}]


def log(line):
    print(line, flush=True)
    with open(RESULTS, "a") as f:
        f.write(line + "\n")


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
    sub = [(a, b) for a, b in edges if a != u and b != u]
    got = group_build(n, sub, greedy_cover(n, sub))
    if got is None:
        return None
    bgates, bout = got
    b = Builder(n)
    b.gates = list(bgates)
    for j, g in enumerate(bgates):
        b.memo[g] = n + j
    t = b.or_set([v for v in range(n) if v != u])
    return b.gates, b.or_set([bout, b.add("and", u, t)])


def evaluate(n, gates, out, r):
    w = [(r >> i) & 1 for i in range(n)]
    for op, a, b in gates:
        w.append(w[a] & w[b] if op == "and" else w[a] | w[b])
    return w[out]


def check(n, gates, out, mask):
    return all(evaluate(n, gates, out, r) == (mask >> r) & 1 for r in range(1 << n))


def depth_order(n, gates, out):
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


def make_solver():
    from pysat.solvers import Cadical195, Cadical153, Glucose4
    for cls in (Cadical195, Cadical153, Glucose4):
        try:
            return cls, cls()
        except Exception:
            continue
    raise RuntimeError("no pysat solver available")


SOLVE_ONE = '''import sys, time
from pysat.formula import CNF
cnf_path, model_path = sys.argv[1], sys.argv[2]
solver = None
for name in ("Cadical195", "Cadical153", "Glucose4"):
    try:
        mod = __import__("pysat.solvers", fromlist=[name])
        solver = getattr(mod, name)()
        break
    except Exception:
        continue
if solver is None:
    print("NOSOLVER")
    sys.exit(3)
solver.append_formula(CNF(from_file=cnf_path).clauses)
t0 = time.time()
res = solver.solve()
secs = time.time() - t0
try:
    conflicts = solver.accum_stats().get("conflicts", -1)
except Exception:
    conflicts = -1
if res:
    model = solver.get_model()
    with open(model_path, "w") as f:
        f.write("s SATISFIABLE\\n")
        for i in range(0, len(model), 20):
            f.write("v " + " ".join(map(str, model[i:i + 20])) + "\\n")
        f.write("v 0\\n")
    print("SAT", conflicts, round(secs, 1))
else:
    print("UNSAT", conflicts, round(secs, 1))
solver.delete()
'''


def solve_cnf(cnf_path, model_path, cap_secs):
    """Solve in a child process with a hard timeout (in-process budget
    mechanisms proved unreliable on the target pysat build).
    Returns (verdict, conflicts, seconds)."""
    helper = os.path.join(WORK, "solve_one.py")
    with open(helper, "w") as f:
        f.write(SOLVE_ONE)
    t0 = time.time()
    try:
        r = subprocess.run([sys.executable, helper, cnf_path, model_path],
                           capture_output=True, text=True, timeout=cap_secs)
    except subprocess.TimeoutExpired:
        return "NONE", -1, time.time() - t0
    out = r.stdout.strip().split()
    if len(out) >= 3 and out[0] in ("SAT", "UNSAT"):
        return out[0], int(out[1]), float(out[2])
    return "NONE", -1, time.time() - t0


def gen_cnf(n, s, mask, tag, extra):
    cnf = os.path.join(WORK, f"{tag}.cnf")
    r = subprocess.run([sys.executable, os.path.join(HERE, "genfind.py"),
                        str(n), str(s), hex(mask), cnf, "--mono"] + extra,
                       capture_output=True, text=True, timeout=180)
    if r.returncode != 0:
        raise RuntimeError("genfind failed: " + r.stderr)
    return cnf


def run_instance(inst):
    lemma, n, m = inst["lemma"], inst["n"], inst["m"]
    edges = [tuple(e) for e in inst["edges"]]
    t0 = time.time()
    mask = 0
    for r in range(1 << n):
        bits = [(r >> i) & 1 for i in range(n)]
        if any(bits[u] and bits[v] for u, v in edges):
            mask |= 1 << r
    cands = []
    variants = [("cover", greedy_cover(n, edges)),
                ("first", {u for u, v in edges}),
                ("second", {v for u, v in edges})]
    for name, keys in variants:
        got = group_build(n, edges, keys)
        if got and check(n, got[0], got[1], mask):
            cands.append((len(got[0]), name, got[0], got[1]))
    deg = defaultdict(int)
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    for u in range(n):
        if deg[u] >= n - 2:
            got = factor_build(n, edges, u)
            if got and check(n, got[0], got[1], mask):
                cands.append((len(got[0]), f"factor{u}", got[0], got[1]))
    cands.sort(key=lambda c: c[0])
    cstr = " ".join(f"{name}={cnt}" for cnt, name, _, _ in cands)
    log(f"{lemma} n={n} m={m} constructions: {cstr}")
    if cands and cands[0][0] <= m:
        log(f"{lemma} RESULT construction {cands[0][1]} gates={cands[0][0]} "
            f"seconds={time.time()-t0:.1f}")
        return
    attempts = []
    seen = set()
    for cnt, name, gates, out in cands[:2]:
        dgates, _ = depth_order(n, gates, out)
        for K in (3, 5):
            if K < len(dgates) and tuple(dgates[:K]) not in seen:
                seen.add(tuple(dgates[:K]))
                attempts.append((f"fix_{name}_{K}", dgates[:K]))
    attempts.append(("plain", None))
    for tag, prefix in attempts:
        if time.time() - t0 > INSTANCE_CAP:
            log(f"{lemma} RESULT none (instance cap {INSTANCE_CAP}s)")
            return
        extra = ["--lex"] if prefix is None else []
        if prefix is not None:
            pf = os.path.join(WORK, f"{lemma}_{tag}.txt")
            with open(pf, "w") as f:
                for j, (op, a, b) in enumerate(prefix):
                    f.write(f"{j} {OPN[op]} {a} {b}\n")
            extra = ["--fix", pf]
        cnf = gen_cnf(n, m, mask, f"{lemma}_{tag}", extra)
        model = os.path.join(WORK, f"{lemma}_{tag}.out")
        verdict, conflicts, secs = solve_cnf(
            cnf, model, FIX_CAP if tag.startswith("fix") else PLAIN_CAP)
        log(f"{lemma} attempt={tag} verdict={verdict} conflicts={conflicts} "
            f"seconds={secs:.1f}")
        if verdict == "SAT":
            dec = subprocess.run([sys.executable,
                                  os.path.join(HERE, "decode_find.py"),
                                  str(n), str(m), hex(mask), model],
                                 capture_output=True, text=True)
            ok = "verified" in dec.stdout
            log(f"{lemma} RESULT sat attempt={tag} verified={ok} "
                f"total_seconds={time.time()-t0:.1f}")
            if ok:
                with open(os.path.join(WORK, f"{lemma}_circuit.txt"), "w") as f:
                    f.write(dec.stdout)
            return
    log(f"{lemma} RESULT none total_seconds={time.time()-t0:.1f}")


def main():
    lock = os.path.join(HERE, "mac_fastm.lock")
    try:
        fd = os.open(lock, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
        os.write(fd, str(os.getpid()).encode())
        os.close(fd)
    except FileExistsError:
        print("another mac_fastm instance holds the lock; exiting", flush=True)
        return
    try:
        _main()
    finally:
        try:
            os.unlink(lock)
        except OSError:
            pass


def _main():
    done = set()
    if os.path.exists(RESULTS):
        for ln in open(RESULTS):
            if " RESULT " in ln:
                done.add(ln.split()[0])
    for inst in INSTANCES:
        if inst["lemma"] in done:
            print(f"skip {inst['lemma']} (already has a RESULT)", flush=True)
            continue
        try:
            run_instance(inst)
        except Exception as e:
            log(f"{inst['lemma']} ERROR {e!r}")
    log("BATCH DONE")


if __name__ == "__main__":
    main()
