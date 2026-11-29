#!/usr/bin/env python3
"""Cube-and-conquer driver over the Lean-exact enc2 encoding.

Splits enc2 n s (edge function, rows) into the 3(n+s) cubes of
Defs.LratEncoding.enc2Cube (see Library/LRAT/Cube.lean: enc2_cover and
lower_of_cubes). Cube k fixes the LAST gate's first source
x = k % (n+s) and operation t = k / (n+s) (0 AND, 1 OR, 2 TRUE) with
two unit clauses. All cubes UNSAT => no monotone circuit of size <= s
computes the edge function (lower bound s+1). Any cube SAT => a circuit
of size <= s exists; it is decoded and verified on all rows.

Base CNF: genenc2.py (full rows) or genenc2rows.py (--rows mono:
minimal true rows = edges, maximal false rows = maximal independent
sets). Cubes are tried SAT-likely first (last gate OR, then AND, then
TRUE; design doc section 7: statistics order, never prune). State is
kept in <workdir>/state.json (base CNF sha256 + per-cube verdicts), so
runs resume and shard with --k-range. With --lrat, one proof file per
cube is written (cube_<k>.lrat).

Usage: cubedrive.py N EDGES S WORKDIR [--budget SEC] [--k-range A:B]
                    [--rows full|mono] [--lrat]
EDGES like "04,14,24". Exit code 0 = all cubes UNSAT (lower bound),
2 = a cube was SAT (circuit written to WORKDIR/circuit.txt),
1 = incomplete (some cube UNKNOWN / not run).
"""
import hashlib, json, os, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
CADICAL = os.path.expanduser("~/workspace/pequalnp-muse/bin/cadical")
T_ORDER = [1, 0, 2]  # OR, AND, TRUE


def ix(n, s, kd, j, a):
    A = (1 << n) + n + s + 1
    return (kd * (s + 1) + j) * A + a


def mono_rows(n, edges):
    """Minimal true rows (the edges) + maximal false rows (maximal
    independent sets), as row indices."""
    es = [tuple(sorted(e)) for e in edges]

    def has_edge(r):
        return any((r >> u) & 1 and (r >> v) & 1 for u, v in es)

    true_rows = sorted((1 << u) | (1 << v) for u, v in es)
    false_rows = []
    for r in range(1 << n):
        if has_edge(r):
            continue
        if all(has_edge(r | (1 << w))
               for w in range(n) if not (r >> w) & 1):
            false_rows.append(r)
    return true_rows + false_rows


def edge_mask(n, edges):
    mask = 0
    for r in range(1 << n):
        bits = [(r >> i) & 1 for i in range(n)]
        if any(bits[u] and bits[v] for u, v in edges):
            mask |= 1 << r
    return mask


def gen_base(n, s, edges, edges_arg, rows_mode, wd):
    base = os.path.join(wd, "base.cnf")
    if rows_mode == "full":
        cmd = [sys.executable, os.path.join(HERE, "genenc2.py"),
               str(n), str(s), edges_arg, base]
    else:
        rows = mono_rows(n, edges)
        cmd = [sys.executable, os.path.join(HERE, "genenc2rows.py"),
               str(n), str(s), edges_arg, base,
               ",".join(map(str, rows))]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError("base CNF generation failed: " + r.stderr)
    return base


def cube_cnf(base_path, n, s, k, out_path):
    """Append cube k's two unit clauses to a copy of the base CNF."""
    t, x = divmod(k, n + s)
    lits = [ix(n, s, 1, s - 1, x) + 1, ix(n, s, 0, s - 1, t) + 1]
    with open(base_path) as f:
        text = f.read()
    lines = text.splitlines()
    for i, ln in enumerate(lines):
        if ln.startswith("p cnf"):
            parts = ln.split()
            lines[i] = f"p cnf {parts[2]} {int(parts[3]) + 2}"
            break
    lines += [f"{lits[0]} 0", f"{lits[1]} 0"]
    with open(out_path, "w") as f:
        f.write("\n".join(lines) + "\n")
    return lits


def decode_model(n, s, model_text, mask):
    """Decode an enc2 model (CaDiCaL stdout) into a pruned, verified
    circuit. Returns (gates, out) or None."""
    val = set()
    for ln in model_text.splitlines():
        if ln.startswith("v"):
            val |= {int(x) for x in ln.split()[1:] if int(x) > 0}

    def T(kd, j, a):
        return (ix(n, s, kd, j, a) + 1) in val

    raw = []
    for j in range(s):
        op = next((t for t in range(3) if T(0, j, t)), None)
        s1 = next((k for k in range(n + j + 1) if T(1, j, k)), None)
        s2 = next((k for k in range(n + j + 1) if T(2, j, k)), None)
        if op is None or s1 is None or s2 is None:
            return None
        raw.append((op, s1, s2))
    outk = next((k for k in range(n + s + 1) if T(6, 0, k)), None)
    if outk is None or outk >= n + s:
        return None
    out_wire = outk  # wires: inputs 0..n-1, gate j = n+j; selector uses same ids
    reach = set()
    stack = [out_wire]
    while stack:
        w = stack.pop()
        if w < n or w in reach:
            continue
        reach.add(w)
        _, a, b = raw[w - n]
        stack += [a, b]
    remap = {}
    gates = []
    for j in range(s):
        w = n + j
        if w not in reach:
            continue
        op, a, b = raw[j]
        if op == 2:
            return None  # reachable TRUE gate: constant circuit, not an edge function
        remap[w] = n + len(gates)
        gates.append((["and", "or"][op],
                      remap.get(a, a), remap.get(b, b)))
    out = remap.get(out_wire, out_wire)

    def ev(r):
        w = [(r >> i) & 1 for i in range(n)]
        for op, a, b in gates:
            w.append(w[a] & w[b] if op == "and" else w[a] | w[b])
        return w[out]

    if all(ev(r) == ((mask >> r) & 1) for r in range(1 << n)):
        return gates, out
    return None


def main():
    n = int(sys.argv[1])
    edges_arg = sys.argv[2]
    s = int(sys.argv[3])
    wd = sys.argv[4]
    budget = 300
    k_range = None
    rows_mode = "mono"
    lrat = False
    args = sys.argv[5:]
    i = 0
    while i < len(args):
        if args[i] == "--budget":
            budget = int(args[i + 1]); i += 2
        elif args[i] == "--k-range":
            a, b = args[i + 1].split(":"); k_range = (int(a), int(b)); i += 2
        elif args[i] == "--rows":
            rows_mode = args[i + 1]; i += 2
        elif args[i] == "--lrat":
            lrat = True; i += 1
        else:
            raise SystemExit(f"unknown arg {args[i]}")
    os.makedirs(wd, exist_ok=True)
    edges = [(int(tok[0], 36), int(tok[1], 36))
             for tok in edges_arg.split(",") if tok]
    mask = edge_mask(n, edges)
    base = gen_base(n, s, edges, edges_arg, rows_mode, wd)
    sha = hashlib.sha256(open(base, "rb").read()).hexdigest()
    state_path = os.path.join(wd, "state.json")
    state = {"n": n, "s": s, "rows": rows_mode, "base_sha256": sha,
             "cubes": {}}
    if os.path.exists(state_path):
        old = json.load(open(state_path))
        if old.get("base_sha256") == sha:
            state = old
        else:
            print("state.json belongs to a different base CNF; starting fresh",
                  flush=True)
    total = 3 * (n + s)
    order = []
    for t in T_ORDER:
        for x in range(n + s):
            order.append(t * (n + s) + x)
    if k_range is not None:
        order = [k for k in order if k_range[0] <= k < k_range[1]]
    print(f"cubedrive: n={n} s={s} rows={rows_mode} cubes={total} "
          f"this run={len(order)} budget/cube={budget}s lrat={lrat}",
          flush=True)
    verdict = None
    for k in order:
        key = str(k)
        prev = state["cubes"].get(key)
        if prev and prev["verdict"] in ("UNSAT", "SAT"):
            if prev["verdict"] == "SAT":
                verdict = "SAT"
            continue
        cnf = os.path.join(wd, f"cube_{k}.cnf")
        cube_cnf(base, n, s, k, cnf)
        cmd = [CADICAL, cnf]
        proof = None
        if lrat:
            proof = os.path.join(wd, f"cube_{k}.lrat")
            cmd = [CADICAL, "--lrat=true", "--binary=false", cnf, proof]
        t0 = time.time()
        try:
            run = subprocess.run(cmd, capture_output=True, text=True,
                                 timeout=budget)
            out_text = run.stdout
            if "s SATISFIABLE" in out_text:
                v = "SAT"
            elif "s UNSATISFIABLE" in out_text:
                v = "UNSAT"
            else:
                v = "UNKNOWN"
        except subprocess.TimeoutExpired:
            v, out_text = "UNKNOWN", ""
        secs = time.time() - t0
        state["cubes"][key] = {"verdict": v, "seconds": round(secs, 2),
                               "t": k // (n + s), "x": k % (n + s)}
        with open(state_path, "w") as f:
            json.dump(state, f, indent=1)
        print(f"cube {k:3d} (t={k // (n + s)}, x={k % (n + s)}): {v} "
              f"[{secs:.1f}s]", flush=True)
        if v == "SAT":
            got = decode_model(n, s, out_text, mask)
            if got is None:
                print("SAT model failed to decode/verify!", flush=True)
                sys.exit(1)
            gates, out = got
            with open(os.path.join(wd, "circuit.txt"), "w") as f:
                f.write(f"circuit from cube {k}: {len(gates)} gates, "
                        f"output wire {out}\n")
                for j, (op, a, b) in enumerate(gates):
                    f.write(f"w{n + j} = {op}[{a}, {b}]\n")
                f.write(f"output: {out}\n")
            print(f"SAT: {len(gates)}-gate circuit decoded and verified "
                  f"(cube {k})", flush=True)
            verdict = "SAT"
            break
    done = state["cubes"]
    n_unsat = sum(1 for c in done.values() if c["verdict"] == "UNSAT")
    n_unk = sum(1 for c in done.values() if c["verdict"] == "UNKNOWN")
    if verdict == "SAT":
        sys.exit(2)
    if n_unsat == total:
        print(f"ALL {total} CUBES UNSAT: lower bound {s + 1} established",
              flush=True)
        sys.exit(0)
    print(f"incomplete: {n_unsat}/{total} UNSAT, {n_unk} UNKNOWN", flush=True)
    sys.exit(1)


if __name__ == "__main__":
    main()
