#!/usr/bin/env python3
"""Petersen edge function, monotone s=19: the decisive test for the
L-meta-4941 refutation (a <=19-gate circuit is the counterexample).
Constructions give 20; d4db split floors give >= 19. SAT here settles
monotone min = 19; UNSAT makes it 20 and pushes the refutation to
NOT-using circuits."""
import os, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
CADICAL = os.path.expanduser("~/workspace/pequalnp-muse/bin/cadical")
EDGES = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (0, 5), (1, 6), (2, 7),
         (3, 8), (4, 9), (5, 7), (7, 9), (9, 6), (6, 8), (8, 5)]
N, S = 10, 19
WD = os.path.join(HERE, "work", "find", "petersen")
os.makedirs(WD, exist_ok=True)
mask = 0
for r in range(1 << N):
    bits = [(r >> i) & 1 for i in range(N)]
    if any(bits[u] and bits[v] for u, v in EDGES):
        mask |= 1 << r
cnf = os.path.join(WD, "s19.cnf")
out = os.path.join(WD, "s19.out")
t0 = time.time()
gen = subprocess.run([sys.executable, os.path.join(HERE, "genfind.py"),
                      str(N), str(S), hex(mask), cnf, "--mono", "--lex"],
                     capture_output=True, text=True)
print("genfind:", gen.stderr.strip().splitlines()[-1] if gen.stderr.strip() else "",
      f"[{time.time() - t0:.0f}s]", flush=True)
try:
    run = subprocess.run([CADICAL, cnf], capture_output=True, text=True,
                         timeout=7200)
    text = run.stdout
    verdict = ("SAT" if "s SATISFIABLE" in text
               else "UNSAT" if "s UNSATISFIABLE" in text else "UNKNOWN")
except subprocess.TimeoutExpired:
    verdict, text = "TIMEOUT", ""
print(f"verdict: {verdict} [{time.time() - t0:.0f}s]", flush=True)
if verdict == "SAT":
    with open(out, "w") as f:
        f.write(text)
    dec = subprocess.run([sys.executable, os.path.join(HERE, "decode_find.py"),
                          str(N), str(S), hex(mask), out],
                         capture_output=True, text=True)
    print(dec.stdout, flush=True)
    print(dec.stderr, flush=True)
print("DONE", flush=True)
