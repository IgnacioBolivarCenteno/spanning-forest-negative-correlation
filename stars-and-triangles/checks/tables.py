"""Set partitions, the product of tables, and the gap of a table with the four ends a, b, c, d = 0, 1, 2, 3."""
from itertools import product


def canonical(labels):
    names = {}
    return tuple(names.setdefault(x, len(names)) for x in labels)


def partitions(n):
    """All set partitions of 0..n-1 as tuples of block numbers; the discrete partition comes first."""
    found = {canonical(x) for x in product(range(n), repeat=n)}
    return sorted(found, key=lambda p: (-len(set(p)), p))


def join(p, q):
    labels = list(p)
    for i in range(len(q)):
        for j in range(i):
            if q[i] == q[j]:
                old, new = labels[i], labels[j]
                labels = [new if x == old else x for x in labels]
    return canonical(labels)


def rank(p):
    return len(p) - len(set(p))


class Algebra:
    """Tables on n labels: M_p M_q = M_(p join q) if the ranks add, and 0 otherwise."""

    def __init__(self, n):
        self.parts = partitions(n)
        self.index = {p: i for i, p in enumerate(self.parts)}
        self.rank = [rank(p) for p in self.parts]
        self.mult = {}
        for i, p in enumerate(self.parts):
            for j, q in enumerate(self.parts):
                k = self.index[join(p, q)]
                if self.rank[k] == self.rank[i] + self.rank[j]:
                    self.mult[i, j] = k

    def block(self, *blocks):
        """Index of the partition with the given blocks; all other labels are single."""
        labels = list(range(len(self.parts[0])))
        for b in blocks:
            for x in b:
                labels[x] = b[0]
        return self.index[canonical(labels)]

    def times(self, x, y, zero):
        out = [zero] * len(self.parts)
        for (i, j), k in self.mult.items():
            if x[i] != 0 and y[j] != 0:
                out[k] = out[k] + x[i] * y[j]
        return out


FOUR = Algebra(4)
E_FREE = [p[0] != p[1] for p in FOUR.parts]
F_FREE = [p[2] != p[3] for p in FOUR.parts]
BOTH_FREE = [e and f and len({p[0], p[1]} | {p[2], p[3]}) > 2 for e, f, p in zip(E_FREE, F_FREE, FOUR.parts)]


def gap(x, y, zero):
    """N_e(x) N_f(y) - Z(x) N_ef(y); for x = y this is the gap."""
    def total(table, test):
        return sum((v for v, t in zip(table, test) if t), zero)
    return total(x, E_FREE) * total(y, F_FREE) - total(x, [True] * 15) * total(y, BOTH_FREE)


CROSSING = [(0, 2), (0, 3), (1, 2), (1, 3)]  # ac, ad, bc, bd


def forest_table(n, edges, one, zero):
    """Table of the ends 0..3 for the graph on 0..n-1 with weighted edges (u, v, w)."""
    states = {tuple(range(n)): one}
    for u, v, w in edges:
        new = dict(states)
        for lab, c in states.items():
            if lab[u] != lab[v]:
                merged = canonical([lab[u] if x == lab[v] else x for x in lab])
                new[merged] = new.get(merged, zero) + c * w
        states = new
    out = [zero] * 15
    for lab, c in states.items():
        k = FOUR.index[canonical(lab[:4])]
        out[k] = out[k] + c
    return out


def gap_with_bundles(table, bundles, zero):
    """phi(exp(sum E_uv x_uv) (T, T)), x_uv = t + t' - t t', for bundles {(u, v): E_uv}."""
    pairs = [(1, table, table)]
    for (u, v), e in bundles.items():
        t = FOUR.block((u, v))

        def shift(x):
            out = [zero] * 15
            for i, c in enumerate(x):
                if (t, i) in FOUR.mult:
                    out[FOUR.mult[t, i]] = out[FOUR.mult[t, i]] + c
            return out
        new = []
        for c, x, y in pairs:
            sx, sy = shift(x), shift(y)
            new += [(c, x, y), (c * e, sx, y), (c * e, x, sy), (c * (e * e - e), sx, sy)]
        pairs = new
    return sum((gap(x, y, zero) * c for c, x, y in pairs), zero)


def centred_form(kappa, half):
    """B0, g, A, sigma of the note, for kappa = log(T / T(discrete)); the order of the coordinates is ac, ad, bc, bd."""
    def k(*blocks):
        return kappa[FOUR.block(*[["abcd".index(x) for x in b] for b in blocks])]
    k1, k2, k3 = k("ac", "bd"), k("ad", "bc"), k("ab", "cd")
    g = k1 + k2 - k3 - k("abcd")
    sigma = k1 - k2
    ac = k("ac") - k("abc") - k("acd") - k2 - k3
    ad = k("ad") - k("abd") - k("acd") - k1 - k3
    bc = k("bc") - k("abc") - k("bcd") - k1 - k3
    bd = k("bd") - k("abd") - k("bcd") - k2 - k3
    b0 = [[ac, k("acd") + k3, k("abc") + k3, k1 - k3],
          [k("acd") + k3, ad, k2 - k3, k("abd") + k3],
          [k("abc") + k3, k2 - k3, bc, k("bcd") + k3],
          [k1 - k3, k("abd") + k3, k("bcd") + k3, bd]]
    pb = [b0[3], [-x for x in b0[2]], [-x for x in b0[1]], b0[0]]  # P B0
    trace_square = sum(pb[i][j] * pb[j][i] for i in range(4) for j in range(4))
    return b0, g, g + half * trace_square - sigma * sigma, sigma, pb
