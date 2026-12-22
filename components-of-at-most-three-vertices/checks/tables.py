"""Tables indexed by set partitions, and the quintic Phi, written from the definitions of Section 2 of the note.

A table on labels 0..n-1 is a dict {partition: value}; a partition is a tuple of block numbers in order of first
appearance, for example (0, 0, 1, 2) for 01|2|3. The values may be integers, Fractions or flint polynomials.
"""
from itertools import combinations, product

PAIRS = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


def canon(blocks):
    names = {}
    return tuple(names.setdefault(b, len(names)) for b in blocks)


PARTITIONS = sorted({canon(t) for t in product(range(4), repeat=4)})
DISCRETE = (0, 1, 2, 3)
assert len(PARTITIONS) == 15


def add_edge(table, i, j, weight):
    """Product with 1 + weight * [ij]: a forest may use the edge ij only if i and j are not yet connected."""
    out = dict(table)
    for p, value in table.items():
        if p[i] != p[j]:
            q = canon(tuple(p[i] if b == p[j] else b for b in p))
            out[q] = out.get(q, 0) + weight * value
    return out


def forget(table, i):
    out = {}
    for p, value in table.items():
        q = canon(p[:i] + p[i + 1:])
        out[q] = out.get(q, 0) + value
    return out


def isolate_first(table):
    """The operator E: forget label 0 and put it back as an isolated label 0."""
    return {canon((len(p) + 1,) + p): value for p, value in forget(table, 0).items()}


def graph_table(n, edges, inner):
    """Table on the labels 0..n-1 of a weighted graph, with the labels in `inner` forgotten."""
    table = {tuple(range(n)): 1}
    for i, j, w in edges:
        table = add_edge(table, i, j, w)
    for i in sorted(inner, reverse=True):
        table = forget(table, i)
    return table


def glue(s, t):
    """Gluing product: join the partitions when the ranks add, 0 otherwise."""
    out = {}
    for p, x in s.items():
        for q, y in t.items():
            r = join(p, q)
            if len(set(r)) + len(p) == len(set(p)) + len(set(q)):
                out[r] = out.get(r, 0) + x * y
    return out


def join(p, q):
    lab = list(p)
    for i, j in combinations(range(len(q)), 2):
        if q[i] == q[j] and lab[i] != lab[j]:
            old, new = lab[j], lab[i]
            lab = [new if b == old else b for b in lab]
    return canon(lab)


def scaled_omega(table):
    """(total, total^6 * Omega), a sextic polynomial in the 15 entries."""
    total = sum(table.values())
    conn = lambda *v: sum(x for p, x in table.items() if len({p[i] for i in v}) == 1)
    P = {(i, j): conn(i, j) for i, j in PAIRS}
    H = [conn(*[j for j in range(4) if j != i]) for i in range(4)]
    W = conn(0, 1, 2, 3)
    F = [table.get(p, 0) for p in ((0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0))]
    A = [P[0, 1] * P[2, 3], P[0, 2] * P[1, 3], P[0, 3] * P[1, 2]]
    ell = [A[k] - total * (W + 2 * F[k] - sum(F)) for k in range(3)]
    d = [sum(A) - A[k] - ell[k] for k in range(3)]
    out = 4 * A[0] * A[1] * A[2] - sum(A[k] * d[k] * d[k] for k in range(3)) - d[0] * d[1] * d[2]
    out = out - 16 * total * total * H[0] * H[1] * H[2] * H[3]
    for i in range(4):
        around = 1
        for j in range(4):
            if j != i:
                around = around * P[min(i, j), max(i, j)]
        out = out - 4 * total * H[i] * H[i] * around
    split = {(0, 1): 0, (2, 3): 0, (0, 2): 1, (1, 3): 1, (0, 3): 2, (1, 2): 2}
    for i, j in PAIRS:
        out = out + 4 * total * H[i] * H[j] * P[i, j] * d[split[i, j]]
    return total, out


def phi(table):
    """The quintic Phi of a table with integer or Fraction entries: total^5 * Omega if the total is not 0.

    If the total is 0, the value comes from the tables with s = 1, ..., 6 added at 0|1|2|3: a polynomial of degree at most 5 in s
    has a vanishing sixth difference.
    """
    from fractions import Fraction
    from math import comb
    total, sextic = scaled_omega(table)
    if total == 0:
        return sum((-1) ** (s + 1) * comb(6, s) * phi({**table, DISCRETE: table.get(DISCRETE, 0) + s}) for s in range(1, 7))
    return Fraction(sextic) / total


def coefficients(table):
    """The 64 coefficients of w -> Phi(table (+) w), indexed by the subset of pairs whose weight is present."""
    value = []
    for mask in range(64):
        t = table
        for b, (i, j) in enumerate(PAIRS):
            if mask >> b & 1:
                t = add_edge(t, i, j, 1)
        value.append(phi(t))
    for b in range(6):
        for mask in range(64):
            if mask >> b & 1:
                value[mask] -= value[mask ^ (1 << b)]
    return value


def is_good(table):
    return table[DISCRETE] > 0 and min(coefficients(table)) >= 0
