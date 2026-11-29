#!/usr/bin/env python3
"""Solve a DIMACS CNF with python-sat and write the result in CaDiCaL .out
format (s SATISFIABLE / v-lines), so decode_find.py can consume it as-is.

Usage: mac_solve.py in.cnf out.txt [solver-name]
Solver preference: Cadical195, Cadical153, then Glucose4.
Written for the user's school Mac (2026-11-28): self-compiled binaries are
blocked by the management policy, but python-sat's signed wheels load fine.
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
sname, cls = pick(name)
print(f"solver: {sname}", flush=True)
f = CNF(from_file=cnf_path)
t = time.time()
with cls(bootstrap_with=f.clauses) as s:
    sat = s.solve()
    model = s.get_model() if sat else None
dt = time.time() - t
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
print(("SAT" if sat else "UNSAT"), f"({dt:.0f}s) -> {out_path}")
