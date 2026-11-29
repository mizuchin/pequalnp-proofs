#!/usr/bin/env python3
"""mac_solve2.py — like mac_solve.py, but prints progress while solving.

A single pysat solve() call is blocking and silent, so this loops
solve_limited() with a doubling conflict budget on ONE solver object
(learned clauses are kept between rounds) and prints elapsed time plus
cumulative conflicts/restarts after each round. The final result is
written in CaDiCaL .out format, same as mac_solve.py.

Usage: mac_solve2.py in.cnf out.txt [solver-name] [initial-conflict-budget]
"""
import sys, time
from pysat.formula import CNF

def pick(name):
    from pysat import solvers as S
    for cand in ([name] if name else []) + ["Cadical195", "Cadical153", "Glucose4"]:
        cls = getattr(S, cand, None)
        if cls is not None:
            return cand, cls
    raise RuntimeError("no solver available")

cnf_path, out_path = sys.argv[1], sys.argv[2]
name = sys.argv[3] if len(sys.argv) > 3 else None
budget = int(sys.argv[4]) if len(sys.argv) > 4 else 100000
sname, cls = pick(name)
print(f"solver: {sname}", flush=True)
f = CNF(from_file=cnf_path)
t0 = time.time()
model = None
with cls(bootstrap_with=f.clauses) as s:
    rnd = 0
    while True:
        rnd += 1
        s.conf_budget(budget)
        res = s.solve_limited(expect_interrupt=True)
        el = time.time() - t0
        try:
            st = s.accum_stats()
            extra = f"conflicts={st.get('conflicts')} restarts={st.get('restarts')} decisions={st.get('decisions')}"
        except Exception:
            extra = "stats n/a"
        print(f"[{el:7.0f}s] round {rnd} budget={budget} result={res} {extra}", flush=True)
        if res is not None:
            sat = res
            if sat:
                model = s.get_model()
            break
        budget *= 2
dt = time.time() - t0
with open(out_path, "w") as o:
    if sat:
        o.write("s SATISFIABLE\n")
        line = "v"
        for lit in model:
            if len(line) + len(str(lit)) + 1 > 100:
                o.write(line + "\n")
                line = "v"
            line += f" {lit}"
        o.write(line + " 0\n")
    else:
        o.write("s UNSATISFIABLE\n")
print(("SAT" if sat else "UNSAT"), f"({dt:.0f}s) -> {out_path}", flush=True)
