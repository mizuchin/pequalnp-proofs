#!/usr/bin/env python3
"""Split-witness circuit search for the L-meta-4941 refutation.

Exists a circuit of exactly s gates (AND/OR/NOT, fan-in <= 2, no
padding; gate j reads wires < n+j, and wire index n+j itself reads as
constant false, matching the project's wires.getD semantics) and two
wires a < b such that, on ALL 2^n rows:
  w_a OR w_b = f,  w_a <= f,  w_b <= f,  w_a != f,  w_b != f,
where f is the edge function of the given graph.

Base encoding: genfind_not.py's layout (ix(kd, j, a), A = 2^n+n+s+1)
minus the output selector and the pad machinery; op 2 (pad) is
forbidden by units. Source order src1 < src2 is enforced for binary
gates (waived for NOT gates, whose src2 is a dummy). The NOT count is
fixed exactly (--nots 0 or 1). --fix0 OP A B pins gate 0 exactly
(op, src1, src2; for OP=3 src2 stays free), for cube splitting under
the graph's automorphism group.

Split encoding (kind 8/9 variables, inside the same var space):
selA/selB one-hot over wires, index(selA) < index(selB);
valA/valB per-row values linked to the selected wire's value;
f(r)=0 rows force valA=valB=0; f(r)=1 rows force valA OR valB;
witness vars force a 1-row where valA (resp. valB) is 0.

Usage: genfind_split.py n s EDGES out.cnf --nots {0,1} [--fix0 OP A B]
EDGES like 0-1,1-2,... (op codes: 0 AND, 1 OR, 3 NOT)
"""
import sys

n, s = int(sys.argv[1]), int(sys.argv[2])
edges = []
for tok in sys.argv[3].split(','):
    a, b = tok.split('-')
    edges.append((int(a), int(b)))
out = sys.argv[4]
nots = None
fix0 = None
i = 5
while i < len(sys.argv):
    if sys.argv[i] == '--nots':
        nots = int(sys.argv[i + 1]); i += 2
    elif sys.argv[i] == '--fix0':
        fix0 = tuple(int(x) for x in sys.argv[i + 1:i + 4]); i += 4
    else:
        raise SystemExit(f'unknown argument: {sys.argv[i]}')
assert nots in (0, 1)
R = 1 << n
A = R + n + s + 1
rows = list(range(R))


def g(r):
    return any((r >> u) & 1 and (r >> v) & 1 for u, v in edges)


def ix(kd, j, a):
    return (kd * (s + 1) + j) * A + a


def P(v):
    return v + 1


def Q(v):
    return -(v + 1)


def L(v, b):
    return P(v) if b else Q(v)


def bit(r, k):
    return (r >> k) & 1 == 1


def selA(w):
    return ix(8, 0, w)


def selB(w):
    return ix(8, 1, w)


def valA(r):
    return ix(8, 2, r)


def valB(r):
    return ix(8, 3, r)


def witA(r):
    return ix(9, 0, r)


def witB(r):
    return ix(9, 1, r)


def wire_lit(w, r):
    """Literal for 'wire w is true on row r' (positive form)."""
    if w < n:
        return None if bit(r, w) else False  # constant True / False marker
    return ix(3, w - n, r)


def link_clauses(sel, val, w, r):
    """sel(w) -> (val(r) <-> value of wire w on row r)."""
    wl = wire_lit(w, r)
    if wl is None:      # wire is constant true on this row
        yield [Q(sel(w)), P(val(r))]
    elif wl is False:   # constant false
        yield [Q(sel(w)), Q(val(r))]
    else:
        yield [Q(sel(w)), Q(val(r)), P(wl)]
        yield [Q(sel(w)), P(val(r)), Q(wl)]


def clauses():
    # fOp: at least one op; pad (2) forbidden
    for j in range(s):
        yield [P(ix(0, j, t)) for t in range(4)]
        yield [Q(ix(0, j, 2))]
    # NOT count exact
    if nots == 0:
        for j in range(s):
            yield [Q(ix(0, j, 3))]
    else:
        yield [P(ix(0, j, 3)) for j in range(s)]
        for j in range(s):
            for j2 in range(j + 1, s):
                yield [Q(ix(0, j, 3)), Q(ix(0, j2, 3))]
    # fSrcAlo
    for sd in (1, 2):
        for j in range(s):
            yield [P(ix(sd, j, k)) for k in range(n + j + 1)]
    # source order src1 < src2 for binary gates (waived for NOT)
    for j in range(s):
        for k in range(n + j + 1):
            for l in range(k + 1):
                yield [Q(ix(1, j, k)), Q(ix(2, j, l)), P(ix(0, j, 3))]
    # fSrcEq
    for sd in (1, 2):
        for j in range(s):
            for r in rows:
                for k in range(n + j + 1):
                    if k < n:
                        yield [Q(ix(sd, j, k)), L(ix(sd + 3, j, r), bit(r, k))]
                    elif k < n + j:
                        yield [Q(ix(sd, j, k)), Q(ix(sd + 3, j, r)), P(ix(3, k - n, r))]
                        yield [Q(ix(sd, j, k)), P(ix(sd + 3, j, r)), Q(ix(3, k - n, r))]
                    else:
                        yield [Q(ix(sd, j, k)), Q(ix(sd + 3, j, r))]
    # fGate
    for j in range(s):
        for r in rows:
            o0, o1, o3 = ix(0, j, 0), ix(0, j, 1), ix(0, j, 3)
            w, u1, u2 = ix(3, j, r), ix(4, j, r), ix(5, j, r)
            yield [Q(o0), Q(w), P(u1)]; yield [Q(o0), Q(w), P(u2)]; yield [Q(o0), P(w), Q(u1), Q(u2)]
            yield [Q(o1), P(w), Q(u1)]; yield [Q(o1), P(w), Q(u2)]; yield [Q(o1), Q(w), P(u1), P(u2)]
            yield [Q(o3), Q(w), Q(u1)]; yield [Q(o3), P(w), P(u1)]
    # gate 0 cube fix (exact: chosen flags set, other op/src1 flags cleared)
    if fix0 is not None:
        op, a, b = fix0
        yield [P(ix(0, 0, op))]
        for t in range(4):
            if t != op:
                yield [Q(ix(0, 0, t))]
        yield [P(ix(1, 0, a))]
        for k in range(n + 1):
            if k != a:
                yield [Q(ix(1, 0, k))]
        if op != 3:
            yield [P(ix(2, 0, b))]
            for k in range(n + 1):
                if k != b:
                    yield [Q(ix(2, 0, k))]
    # split selectors: one-hot + a < b
    W = n + s
    yield [P(selA(w)) for w in range(W)]
    yield [P(selB(w)) for w in range(W)]
    for u in range(W):
        for v in range(u + 1, W):
            yield [Q(selA(u)), Q(selA(v))]
            yield [Q(selB(u)), Q(selB(v))]
    for u in range(W):
        for v in range(u + 1):
            yield [Q(selA(u)), Q(selB(v))]
    # linking + row conditions + witnesses
    true_rows = [r for r in rows if g(r)]
    for r in rows:
        if g(r):
            yield [P(valA(r)), P(valB(r))]
        else:
            yield [Q(valA(r))]
            yield [Q(valB(r))]
    for w in range(W):
        for r in rows:
            yield from link_clauses(selA, valA, w, r)
            yield from link_clauses(selB, valB, w, r)
    yield [P(witA(r)) for r in true_rows]
    yield [P(witB(r)) for r in true_rows]
    for r in true_rows:
        yield [Q(witA(r)), Q(valA(r))]
        yield [Q(witB(r)), Q(valB(r))]


nv = 10 * (s + 1) * A
tmp = out + '.body'
cnt = 0
with open(tmp, 'w') as o:
    for c in clauses():
        o.write(' '.join(map(str, c)) + ' 0\n')
        cnt += 1
with open(out, 'w') as o:
    o.write(f'p cnf {nv} {cnt}\n')
    with open(tmp) as t:
        while True:
            chunk = t.read(1 << 22)
            if not chunk:
                break
            o.write(chunk)
import os
os.remove(tmp)
print(f'true_rows={sum(1 for r in rows if g(r))} vars={nv} clauses={cnt}',
      file=sys.stderr)
