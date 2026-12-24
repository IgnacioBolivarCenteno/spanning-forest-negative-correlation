"""Step 2: the star formula, for every number of leaves (Proposition "star formula" of the note).

Both sides, divided by the square of s_1 ... s_k, are the value of a linear functional at exp(X_1 + ... + X_k + sum E_uv X_uv),
where X_j depends on leaf j only and all X commute.  The program computes the space V spanned by all possible X_j and by the four
X_uv, closes the start vector (left functional, right functional) under V, and compares the two sides on the closure.
Everything is exact; a prime is used only to choose which vectors form a basis.
"""
from itertools import product
from math import comb, prod

import numpy as np
from flint import Ordering, fmpq_mat, fmpz_mat, fmpz_mpoly_ctx

from tables import CROSSING, FOUR, Algebra, canonical, gap

PRIME = 2147483629
RING = fmpz_mpoly_ctx.get(["p0", "p1", "p2", "p3", "u", "d"], Ordering.lex)
*P, U, D = RING.gens()
ONE, ZERO = RING.constant(1), RING.constant(0)
FIVE = Algebra(5)  # the ends 0..3 and the hub 4

# Variables of the right side: N (crossing pairs), Omega split as h h^T + B, and H.
PAIRS = [(i, j) for i in range(4) for j in range(i, 4)]
VARS = [("N", e) for e in CROSSING] + [("B", e) for e in PAIRS] + [("h", i) for i in range(4)] + [("H",)]
VAR = {v: i for i, v in enumerate(VARS)}
MARKS = [tuple(v[1].count(m) if v[0] in "NB" else int(v[0] == "h" and v[1] == m) for m in range(4)) for v in VARS]


def add_to(poly, key, c):
    c = poly.get(key, 0) + c
    if c == 0:
        poly.pop(key, None)
    else:
        poly[key] = c


def pmul(x, y):
    out = {}
    for a, c in x.items():
        for b, e in y.items():
            add_to(out, tuple(i + j for i, j in zip(a, b)), c * e)
    return out


def psum(*terms):
    out = {}
    for c, x in terms:
        for a, e in x.items():
            add_to(out, a, c * e)
    return out


def var(*v):
    return {tuple(int(i == VAR[v]) for i in range(len(VARS))): 1}


def right_side():
    """Psi = (H det N + <cof N, Omega_xy>)^2 + sum_(i<j) b_i b_j (x_i cof(N) y_j - x_j cof(N) y_i)^2 as a polynomial in the variables."""
    n = {e: var("N", e) for e in CROSSING}
    omega = {}
    for i, j in PAIRS:
        omega[i, j] = omega[j, i] = psum((1, var("B", (i, j))), (1, pmul(var("h", i), var("h", j))))
    cof = {(0, 2): (1, n[1, 3]), (0, 3): (-1, n[1, 2]), (1, 2): (-1, n[0, 3]), (1, 3): (1, n[0, 2])}
    det = psum((1, pmul(n[0, 2], n[1, 3])), (-1, pmul(n[0, 3], n[1, 2])))
    bracket = psum((1, pmul(var("H"), det)), *[(s, pmul(x, omega[e])) for e, (s, x) in cof.items()])
    squares = []
    for (i, k), (s, x) in cof.items():
        for (j, l), (t, y) in cof.items():
            xy = pmul(x, y)
            squares.append((s * t, pmul(xy, pmul(omega[i, j], omega[k, l]))))
            squares.append((-s * t, pmul(xy, pmul(omega[i, l], omega[j, k]))))
    return psum((1, pmul(bracket, bracket)), *squares)


def logarithm(x, degree, products):
    """log(1 + x) in a graded algebra, from the rule: degree derivative of 1 + x = (1 + x) (degree derivative of log)."""
    out = {}
    for a in sorted(x, key=degree):
        c = x[a] * degree(a)
        for b, e in products(a):
            if b in x and e in out:
                c = c - x[b] * out[e] * degree(e)
        if c != 0:
            terms = c.to_dict()
            assert all(int(v) % degree(a) == 0 for v in terms.values())
            out[a] = RING.from_dict({m: int(v) // degree(a) for m, v in terms.items()})
    return out


def left_logarithm():
    """log of (table of a leaf on the ends and the hub) / s = (1-u) d Lambda(p) + u Sigma(p)."""
    x = {}
    for bits in product((0, 1), repeat=4):
        marks = [i for i in range(4) if bits[i]]
        weight = ONE
        for i in marks:
            weight = weight * P[i]
        for block, c in ((marks, (1 - U) * D), (marks + [4], U)):
            if len(block) > 1:
                k = FIVE.block(block)
                x[k] = x.get(k, ZERO) + c * weight
    # partitions with two blocks do not occur in x but occur in the logarithm
    for k in range(1, 52):
        x.setdefault(k, ZERO)
    split = {}
    for (i, j), k in FIVE.mult.items():
        if i and j:
            split.setdefault(k, []).append((i, j))
    return logarithm(x, lambda k: FIVE.rank[k], lambda k: split.get(k, []))


def right_logarithm(second=1):
    """log of E exp(sum delta_i d/dvar_i), delta = change of the variables by a leaf; E n = p, E n^2 = p^2 + second * p."""
    shift = {}
    for v in VARS:
        if v[0] == "N":
            shift[v] = (1 - U) * D
        elif v[0] == "B":
            shift[v] = U * (1 - U) * D
        elif v[0] == "h":
            shift[v] = U
    moment = [[ONE, p, p * p + second * p] for p in P]
    monomials = {(0,) * len(VARS): (ONE, (0, 0, 0, 0))}
    for i, v in enumerate(VARS):
        if v[0] == "H":
            continue
        new = dict(monomials)
        for a, (c, m) in monomials.items():
            for power in range(1, 5):
                m = tuple(s + t for s, t in zip(m, MARKS[i]))
                if max(m) > 2:
                    break
                c = c * shift[v]
                b = a[:i] + (power,) + a[i + 1:]
                new[b] = (c, m)
        monomials = new
    x = {}  # coefficients with respect to divided powers d^alpha / alpha!
    for a, (c, m) in monomials.items():
        if any(a):
            for i in range(4):
                c = c * moment[i][m[i]]
            x[a] = c

    def products(a):
        for b in product(*[range(n + 1) for n in a]):
            if any(b) and b != a:
                yield b, tuple(s - t for s, t in zip(a, b))
    # with divided powers the product carries binomials
    out = {}
    for a in sorted(x, key=sum):
        c = x[a] * sum(a)
        for b, e in products(a):
            if e in out:
                c = c - x[b] * out[e] * (sum(e) * prod(comb(s, t) for s, t in zip(a, b)))
        if c != 0:
            terms = c.to_dict()
            assert all(int(v) % sum(a) == 0 for v in terms.values())
            out[a] = RING.from_dict({m: int(v) // sum(a) for m, v in terms.items()})
    h = VAR["H",]
    out[tuple(int(i == h) for i in range(len(VARS)))] = U * (P[0] + P[1] + P[2] + P[3])
    return out


def span_of_values(components):
    """Basis (integer vectors) of the span of the values of the components at all p >= 0, 0 <= u < 1, with d = 1/(1+P)."""
    s = 1 + P[0] + P[1] + P[2] + P[3]
    top = max(m[5] for c in components for m in c.to_dict())
    powers = [ONE]
    for _ in range(top):
        powers.append(powers[-1] * s)
    rows = {}
    for col, c in enumerate(components):
        parts = {}
        for m, v in c.to_dict().items():
            parts.setdefault(m[5], {})[m[:5] + (0,)] = v
        total = ZERO
        for k, terms in parts.items():
            total = total + RING.from_dict(terms) * powers[top - k]
        for m, v in total.to_dict().items():
            rows.setdefault(m, {})[col] = int(v)
    n = len(components)
    matrix = fmpz_mat([[r.get(c, 0) for c in range(n)] for r in rows.values()])
    reduced, den, rk = matrix.rref()
    basis = []
    for i in range(rk):
        row = [int(reduced[i, j]) for j in range(n)]
        g = np.gcd.reduce(np.array(row, dtype=object))
        basis.append([v // int(g) for v in row])
    return basis


class Module:
    """Pairs (functional on pairs of five-label tables, polynomial in the variables of the right side), as integer vectors.

    The first 52 * 52 entries are the values of the functional at the pairs of partitions, the others the coefficients."""

    def __init__(self):
        self.psi = right_side()
        monomials = set()
        for a in self.psi:
            monomials.update(product(*[range(n + 1) for n in a]))
        self.monomials = sorted(monomials)
        self.place = {a: 2704 + i for i, a in enumerate(self.monomials)}

    def start(self):
        forget = np.zeros((52, 15), dtype=np.int64)
        for i, p in enumerate(FIVE.parts):
            forget[i, FOUR.index[canonical(p[:4])]] = 1
        unit = [[int(i == j) for j in range(15)] for i in range(15)]
        form = np.array([[gap(x, y, 0) for y in unit] for x in unit], dtype=np.int64)
        left = forget.dot(form + form.T).dot(forget.T)  # the polar form: twice the gap on the diagonal
        right = np.zeros(len(self.monomials), dtype=np.int64)
        for a, c in self.psi.items():
            right[self.place[a] - 2704] = 2 * c
        return np.concatenate([left.reshape(-1), right])

    def operator(self, table, op, bundle=False):
        """Sparse matrix of the action of X = (table (x) 1 + 1 (x) table [- table (x) table], sum op[alpha] d^alpha / alpha!)."""
        entries = {}
        act = {}
        for (i, j), k in FIVE.mult.items():
            if table[i]:
                act.setdefault(j, []).append((k, table[i]))  # X M_j = sum of c M_k
        for i in range(52):
            for j in range(52):
                here = 52 * i + j
                for k, c in act.get(i, []):
                    entries[here, 52 * k + j] = entries.get((here, 52 * k + j), 0) + c
                for k, c in act.get(j, []):
                    entries[here, 52 * i + k] = entries.get((here, 52 * i + k), 0) + c
                if bundle:
                    for k, c in act.get(i, []):
                        for m, e in act.get(j, []):
                            entries[here, 52 * k + m] = entries.get((here, 52 * k + m), 0) - c * e
        for a, c in op.items():
            for b, source in self.place.items():
                if all(s <= t for s, t in zip(a, b)):
                    to = self.place[tuple(t - s for s, t in zip(a, b))]
                    entries[to, source] = entries.get((to, source), 0) + c * prod(comb(t, s) for s, t in zip(a, b))
        return SparseMap(entries, 2704 + len(self.monomials))


class SparseMap:
    def __init__(self, entries, length):
        keys = sorted(k for k, v in entries.items() if v)
        self.row = np.array([k[0] for k in keys])
        self.col = np.array([k[1] for k in keys])
        self.val = np.array([entries[k] for k in keys], dtype=np.int64)
        self.first = np.flatnonzero(np.r_[True, self.row[1:] != self.row[:-1]])
        self.target = self.row[self.first]
        self.norm = int(np.add.reduceat(np.abs(self.val), self.first).max())
        self.length = length

    def __call__(self, v):
        assert int(np.abs(v).max()) * self.norm < 2 ** 62  # no overflow
        out = np.zeros(self.length, dtype=np.int64)
        out[self.target] = np.add.reduceat(self.val * v[self.col], self.first)
        return out


def closure(start, operators):
    """Integer vectors that are independent modulo PRIME and contain the start; every image was reduced to 0 modulo PRIME."""
    vectors, reduced, pivots = [], np.zeros((0, len(start)), dtype=np.int64), []

    def try_to_add(vector):
        nonlocal reduced
        v = vector % PRIME
        if pivots:  # the rows are in reduced form, so one step is enough
            c = v[pivots]
            for k in np.flatnonzero(c):
                v = (v - c[k] * reduced[k]) % PRIME
        nonzero = np.flatnonzero(v)
        if len(nonzero):
            pivot = int(nonzero[0])
            v = v * pow(int(v[pivot]), -1, PRIME) % PRIME
            for k in range(len(pivots)):
                if reduced[k, pivot]:
                    reduced[k] = (reduced[k] - reduced[k, pivot] * v) % PRIME
            reduced = np.vstack([reduced, v])
            pivots.append(pivot)
            vectors.append(vector)

    try_to_add(start)
    done = 0
    while done < len(vectors):
        for op in operators:
            try_to_add(op(vectors[done]))
        done += 1
    return vectors, pivots


def is_stable(vectors, pivots, operators):
    """Exact proof that every image is a rational combination of the vectors: it is the one read off from the pivot columns."""
    stacked = np.array(vectors)
    keep = np.flatnonzero(np.any(stacked != 0, axis=0))
    square = fmpz_mat([[int(v) for v in row] for row in stacked[:, pivots]])
    solution = fmpq_mat(square).inv() * fmpq_mat(fmpz_mat(stacked[:, keep].tolist()))
    numerator, denominator = solution.numer_denom()
    outside = np.setdiff1d(np.arange(stacked.shape[1]), keep)
    for op in operators:
        images = np.array([op(v) for v in vectors])
        if np.any(images[:, outside]):
            return False
        if fmpz_mat(images[:, keep].tolist()) * denominator != fmpz_mat(images[:, pivots].tolist()) * numerator:
            return False
    return True


def compare(second):
    """Closure for the noise with E n^2 = p^2 + second * p, and the number of its basis vectors on which the sides differ."""
    module = Module()
    left = left_logarithm()
    right = {a: c for a, c in right_logarithm(second).items() if a in module.place}  # the others act as 0
    left_keys, right_keys = sorted(left), sorted(right)
    basis = span_of_values([left[k] for k in left_keys] + [right[k] for k in right_keys])
    operators = []
    for row in basis:
        table = [0] * 52
        for k, v in zip(left_keys, row):
            table[k] = v
        operators.append(module.operator(table, {k: v for k, v in zip(right_keys, row[len(left_keys):]) if v}))
    for u, v in CROSSING:
        table = [0] * 52
        table[FIVE.block((u, v))] = 1
        one = tuple(int(i == VAR["N", (u, v)]) for i in range(len(VARS)))
        operators.append(module.operator(table, {one: 1}, bundle=True))
    vectors, pivots = closure(module.start(), operators)
    h = VAR["H",]
    at_start = [i for a, i in module.place.items() if not any(a[:h] + a[h + 1:])]  # N = B = h = 0, H = 1
    different = sum(1 for v in vectors if v[0] != sum(int(v[i]) for i in at_start))
    return len(basis), operators, vectors, pivots, different


def main():
    size, operators, vectors, pivots, different = compare(1)
    assert different == 0, "the two sides differ"
    assert is_stable(vectors, pivots, operators), "the space is not stable"
    print("  V: dimension %d and 4 bundles; closure: dimension %d, stable; both sides agree on it" % (size, len(vectors)))
    size, operators, vectors, pivots, different = compare(2)
    assert different > 0
    print("  control, noise of variance 2p: the sides differ on %d of %d vectors" % (different, len(vectors)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O: the checks are assert statements")
    main()
