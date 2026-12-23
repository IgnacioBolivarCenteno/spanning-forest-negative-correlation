"""Exact forest sums of class graphs, and the terms of the gap formula. Standard library only.

A class graph is given by sizes n[r], a symmetric integer matrix W and an integer z: two different vertices of the classes r and s are
joined by an edge of weight W[r][s]/z (r = s allowed; weight 0 means no edge).
"""
from fractions import Fraction
from itertools import product
from math import comb


def det(rows):
    """Determinant of a square matrix of Fractions or integers, by elimination."""
    a = [[Fraction(x) for x in row] for row in rows]
    value = Fraction(1)
    for k in range(len(a)):
        pivot = next((r for r in range(k, len(a)) if a[r][k]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            value = -value
        value *= a[k][k]
        for r in range(k + 1, len(a)):
            factor = a[r][k] / a[k][k]
            if factor:
                a[r] = [x - factor * y for x, y in zip(a[r], a[k])]
    return value


def solve(rows, rhs):
    """Solution of a regular linear system in Fractions."""
    n = len(rows)
    a = [[Fraction(x) for x in row] + [Fraction(b)] for row, b in zip(rows, rhs)]
    for k in range(n):
        pivot = next(r for r in range(k, n) if a[r][k])
        a[k], a[pivot] = a[pivot], a[k]
        a[k] = [x / a[k][k] for x in a[k]]
        for r in range(n):
            if r != k and a[r][k]:
                factor = a[r][k]
                a[r] = [x - factor * y for x, y in zip(a[r], a[k])]
    return [row[-1] for row in a]


def forest_sum(n, W, z=1, extra=()):
    """z^(number of vertices) times the sum over all forests of the product of the weights.

    extra: triples (r, s, w), w/z is added to the weight between two classes of size one.
    Formula: sum over vertex sets S of c(S) det L[V - S], where c(S) counts each vertex of S as a root (z) or two vertices of S as the ends
    of a marked edge (-z W). A tree has one more vertex than it has edges, so each forest is counted once.
    """
    k = len(n)
    W = [list(row) for row in W]
    for r, s, w in extra:
        assert n[r] == n[s] == 1 and r != s
        W[r][s] += w
        W[s][r] += w
    # diagonal of L plus the weight inside the class
    diagonal = [sum(W[r][s] * n[s] for s in range(k)) for r in range(k)]
    subsets = [[r for r in range(k) if mask >> r & 1] for mask in range(1 << k)]
    minor = [int((-1) ** len(R) * det([[W[r][s] for s in R] for r in R])) for R in subsets]
    terms = []
    for mask in range(1 << k):
        row = []
        for sub, R in enumerate(subsets):
            if sub & ~mask == 0 and minor[sub]:
                value = minor[sub]
                for r in subsets[mask]:
                    if not sub >> r & 1:
                        value *= diagonal[r]
                row.append((value, R))
        terms.append(row)
    power = [[1] for _ in range(k)]
    for r in range(k):
        for _ in range(n[r]):
            power[r].append(power[r][-1] * diagonal[r])
    c, total = {}, 0
    for s in product(*[range(x + 1) for x in n]):
        r = next((i for i in range(k) if s[i]), None)
        if r is None:
            value = 1
        else:
            u = list(s)
            u[r] -= 1
            value = z * c[tuple(u)]
            for t in range(k):
                if u[t] and W[r][t]:
                    choices = u[t]
                    u[t] -= 1
                    value -= z * W[r][t] * choices * c[tuple(u)]
                    u[t] += 1
        c[s] = value
        if not value:
            continue
        rest = [x - y for x, y in zip(n, s)]
        mask = sum(1 << r for r in range(k) if rest[r])
        block = 0
        for coefficient, R in terms[mask]:
            for r in R:
                coefficient *= rest[r]
            block += coefficient
        for r in range(k):
            value *= comb(n[r], s[r])
            if rest[r] > 1:
                value *= power[r][rest[r] - 1]
        total += value * block
    return total


def gap(n, W, z=1, e=(0, 1), f=(2, 3)):
    """N / Z^2 for the graph without e and f; e, f join classes of size one. Fraction."""
    z00 = forest_sum(n, W, z)
    z10 = forest_sum(n, W, z, [(*e, z)]) - z00
    z01 = forest_sum(n, W, z, [(*f, z)]) - z00
    z11 = forest_sum(n, W, z, [(*e, z), (*f, z)]) - z00 - z10 - z01
    return Fraction(z10 * z01 - z00 * z11, z00 * z00)


def potential(n, W, z, source, sink, ground):
    """Potentials of a unit current from source to sink, one value for each class, 0 at ground. All three are classes of size one."""
    k = len(n)
    rows = [[-Fraction(W[r][s] * n[s], z) for s in range(k)] for r in range(k)]
    for r in range(k):
        rows[r][r] += Fraction(sum(W[r][s] * n[s] for s in range(k)), z)
    keep = [r for r in range(k) if r != ground]
    x = solve([[rows[r][s] for s in keep] for r in keep], [(r == source) - (r == sink) for r in keep])
    x.insert(ground, Fraction(0))
    return x


def main_terms(n, W, z=1):
    """Exact values of K, E', S2, wbar, kappa, and of E without the change of gauge, for e = (0, 1), f = (2, 3)."""
    k = len(n)
    al = potential(n, W, z, 0, 1, 2)
    ga = potential(n, W, z, 2, 3, 0)
    w = [[Fraction(x, z) for x in row] for row in W]
    rho = [1 / (sum(w[r][s] * n[s] for s in range(k)) - w[r][r]) for r in range(k)]
    size = sum(n)
    mean = lambda x: sum(a * b for a, b in zip(x, n)) / size

    def energy(x, y):
        return sum(n[r] * n[s] * w[r][s] * (x[r] * y[s] - x[s] * y[r]) ** 2 for r in range(k) for s in range(r))
    al0, ga0 = [x - mean(al) for x in al], [x - mean(ga) for x in ga]
    pairs = [(i, j) for i in (0, 1) for j in (2, 3)]
    two_steps = lambda i, j, g: sum(n[s] * w[i][s] * w[j][s] * g(s) for s in range(k))
    return {"n": size, "K": al[2] - al[3], "E": energy(al, ga), "E mean-zero gauge": energy(al0, ga0),
            "S2": sum(rho[i] ** 2 * rho[j] ** 2 * two_steps(i, j, lambda s: rho[s] ** 2) for i, j in pairs),
            "wbar": sum(w[i][j] for i, j in pairs), "kappa": sum(two_steps(i, j, lambda s: 1) for i, j in pairs), "rho": rho}


def limit(points):
    """Value at 1/n = 0 of the polynomial in 1/n through the given points (n, y)."""
    total = Fraction(0)
    for i, (ni, yi) in enumerate(points):
        value = Fraction(yi)
        for j, (nj, _) in enumerate(points):
            if i != j:
                value *= Fraction(ni, ni - nj)
        total += value
    return float(total)


def enumerate_forests(n, edges):
    """Sum over all forests of the product of the weights, by deletion and contraction. edges: list of (i, j, weight)."""
    def run(k, label, value):
        if k == len(edges):
            return value
        i, j, w = edges[k]
        total = run(k + 1, label, value)
        if label[i] != label[j]:
            total += run(k + 1, [label[i] if x == label[j] else x for x in label], value * w)
        return total
    return run(0, list(range(n)), Fraction(1))


def expand(n, W, z=1):
    """The edges of a class graph, for enumeration."""
    owner = [r for r in range(len(n)) for _ in range(n[r])]
    return [(i, j, Fraction(W[owner[i]][owner[j]], z)) for j in range(len(owner)) for i in range(j) if W[owner[i]][owner[j]]]


def tree_sum(n, W, z=1):
    """The sum over all spanning trees of the product of the weights W/z. Class 0 has size one."""
    assert n[0] == 1
    k = len(n)
    diagonal = [sum(W[r][s] * n[s] for s in range(k)) for r in range(k)]
    block = det([[(r == s) * diagonal[r] - n[r] * W[r][s] for s in range(1, k)] for r in range(1, k)])
    for r in range(1, k):
        block *= diagonal[r] ** (n[r] - 1)
    return block / Fraction(z) ** (sum(n) - 1)
