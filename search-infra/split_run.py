#!/usr/bin/env python3
"""Driver for the L-meta-4941 split search (exactly-1-NOT range).
Phases: validation (NOT forbidden; must be UNSAT), then the five
first-gate cubes under the Petersen automorphism group. Sequential,
per-phase caps, everything logged. Stops early on a verified SAT."""
import os, subprocess, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
CADICAL = os.path.expanduser("~/workspace/pequalnp-muse/bin/cadical")
EDGES = "0-1,1-2,2-3,3-4,4-0,0-5,1-6,2-7,3-8,4-9,5-7,7-9,9-6,6-8,8-5"
WD = os.path.join(HERE, "work", "find", "petersen_split")
os.makedirs(WD, exist_ok=True)
LOG = open(os.path.join(WD, "run.log"), "a")
T0 = time.time()


def log(*xs):
    msg = f"[{time.time() - T0:7.1f}s] " + " ".join(map(str, xs))
    print(msg, flush=True)
    LOG.write(msg + "\n")
    LOG.flush()


def gen(tag, extra):
    cnf = os.path.join(WD, tag + ".cnf")
    if not os.path.exists(cnf):
        r = subprocess.run([sys.executable, os.path.join(HERE, "genfind_split.py"),
                            "10", "18", EDGES, cnf] + extra,
                           capture_output=True, text=True)
        log(tag, "gen:", r.stderr.strip())
    return cnf


def solve(tag, cnf, cap):
    try:
        run = subprocess.run([CADICAL, cnf], capture_output=True, text=True,
                             timeout=cap)
        text = run.stdout
        v = ("SAT" if "s SATISFIABLE" in text
             else "UNSAT" if "s UNSATISFIABLE" in text else "UNKNOWN")
    except subprocess.TimeoutExpired:
        v, text = "TIMEOUT", ""
    log(tag, "verdict:", v)
    if v == "SAT":
        out = os.path.join(WD, tag + ".out")
        with open(out, "w") as fh:
            fh.write(text)
        dec = subprocess.run([sys.executable, os.path.join(HERE, "decode_split.py"),
                              "10", "18", EDGES, out],
                             capture_output=True, text=True)
        log(tag, "decode:\n" + dec.stdout + dec.stderr)
        return "VERIFIED" if "VERIFIED" in dec.stdout else "SAT-UNVERIFIED"
    return v


def main():
    cap_v = int(sys.argv[1]) if len(sys.argv) > 1 else 480
    cap_c = int(sys.argv[2]) if len(sys.argv) > 2 else 480
    v = solve("valid", gen("valid", ["--nots", "0"]), cap_v)
    if v in ("SAT", "VERIFIED", "SAT-UNVERIFIED"):
        log("VALIDATION FAILED: monotone split encoding is SAT -- encoding bug; stopping")
        return
    cubes = [("cube_or_edge", ["--fix0", "1", "0", "1"]),
             ("cube_and_edge", ["--fix0", "0", "0", "1"]),
             ("cube_or_nonedge", ["--fix0", "1", "0", "2"]),
             ("cube_and_nonedge", ["--fix0", "0", "0", "2"]),
             ("cube_not_first", ["--fix0", "3", "0", "0"])]
    for tag, fix in cubes:
        r = solve(tag, gen(tag, ["--nots", "1"] + fix), cap_c)
        if r == "VERIFIED":
            log("DONE: verified split circuit found in", tag)
            return
    log("ALL PHASES DONE")


if __name__ == "__main__":
    main()
