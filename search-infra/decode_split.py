#!/usr/bin/env python3
"""Decode a genfind_split.py model and re-verify in the project's
Lean semantics: wires accumulate left to right, an out-of-range wire
reads as false, NOT negates its first input only. Checks the split
conditions on all 2^n rows from the decoded gate list alone.

Usage: decode_split.py n s EDGES model.out
"""
import sys

n, s = int(sys.argv[1]), int(sys.argv[2])
edges = []
for tok in sys.argv[3].split(','):
    a, b = tok.split('-')
    edges.append((int(a), int(b)))
R = 1 << n
A = R + n + s + 1
val = set()
for line in open(sys.argv[4]):
    if line.startswith('v'):
        val |= {int(x) for x in line.split()[1:] if int(x) > 0}


def ix(kd, j, a):
    return (kd * (s + 1) + j) * A + a


def T(kd, j, a):
    return (ix(kd, j, a) + 1) in val


def f(r):
    return any((r >> u) & 1 and (r >> v) & 1 for u, v in edges)


# pin down each gate from the model's value variables
gates = []
for j in range(s):
    wv = [T(3, j, r) for r in range(R)]
    u1v = [T(4, j, r) for r in range(R)]
    u2v = [T(5, j, r) for r in range(R)]

    def wire_val(w, r):
        if w < n:
            return (r >> w) & 1 == 1
        if w < n + j:
            return T(3, w - n, r)
        return False  # w == n + j: out-of-range reads false

    found = None
    for op in (0, 1, 3):
        if not T(0, j, op):
            continue
        for s1 in range(n + j + 1):
            if not T(1, j, s1):
                continue
            if any(wire_val(s1, r) != u1v[r] for r in range(R)):
                continue
            for s2 in range(n + j + 1):
                if not T(2, j, s2):
                    continue
                if op != 3 and any(wire_val(s2, r) != u2v[r] for r in range(R)):
                    continue
                ok = True
                for r in range(R):
                    if op == 0:
                        v = u1v[r] and u2v[r]
                    elif op == 1:
                        v = u1v[r] or u2v[r]
                    else:
                        v = not u1v[r]
                    if v != wv[r]:
                        ok = False
                        break
                if ok:
                    found = (op, s1, s2)
                    break
            if found:
                break
        if found:
            break
    if not found:
        print(f"gate {j}: cannot pin down op/sources from model")
        sys.exit(1)
    gates.append(found)

sel = {name: [w for w in range(n + s) if (ix(8, jj, w) + 1) in val]
       for name, jj in (("A", 0), ("B", 1))}
if len(sel["A"]) != 1 or len(sel["B"]) != 1:
    print("selectors not one-hot in model:", sel)
    sys.exit(1)
a, b = sel["A"][0], sel["B"][0]

# final verification from the gate list alone, Lean semantics
OPN = {0: "and", 1: "or", 3: "not"}
bad = []
wa_all, wb_all = [], []
for r in range(R):
    wires = [(r >> i) & 1 == 1 for i in range(n)]
    for op, s1, s2 in gates:
        v1 = wires[s1] if s1 < len(wires) else False
        v2 = wires[s2] if s2 < len(wires) else False
        wires.append(v1 and v2 if op == 0 else v1 or v2 if op == 1 else not v1)
    wa, wb, fr = wires[a], wires[b], f(r)
    wa_all.append(wa)
    wb_all.append(wb)
    if (wa or wb) != fr or (wa and not fr) or (wb and not fr):
        bad.append(r)
proper_a = any(fr and not wa for r, (wa, fr) in enumerate(zip(wa_all, [f(r) for r in range(R)])))
proper_b = any(fr and not wb for r, (wb, fr) in enumerate(zip(wb_all, [f(r) for r in range(R)])))
print(f"a={a} b={b} split-violations={len(bad)} w_a!=f: {proper_a} w_b!=f: {proper_b}")
for j, (op, s1, s2) in enumerate(gates):
    print(f"gate {j} (wire {n + j}): {OPN[op]}[{s1}, {s2}]" if op != 3
          else f"gate {j} (wire {n + j}): not[{s1}]")
if not bad and proper_a and proper_b:
    print("VERIFIED: split conditions hold on all", R, "rows")
else:
    print("NOT VERIFIED")
    sys.exit(1)
