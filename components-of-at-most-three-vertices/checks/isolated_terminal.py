"""Double check, not part of the proof: the formulas of Section 10 of the note (components joined to at most three ends).

(1) For a table T in which terminal 0 is isolated, with entries d, x, y, z, q at the partitions 1|2|3, 23, 13, 12, 123,
        Phi(T (+) w) = 4 w01 w02 w03 d^2 (x y z + q (x y + x z + y z) - d q^2),
    where the weights of 12, 13, 23 are already contained in T. Proved for free entries. Control: d q^2 with the other sign.
(2) The quadratic in t of Lemma 10.2, and the last bracket of (1) as (sum of entries)^3 (P12 P13 P23 - Q^2), for free entries.
(3) The formula for adding an edge in Lemma 10.1, at random rational matrices. Control: without the shift by w L.
(4) Q^2 <= P12 P13 P23 on random graphs with up to four further vertices. Control: with weights of both signs it fails.
"""
import random
from fractions import Fraction as Q

import flint

from tables import add_edge, graph_table, scaled_omega

CTX = flint.fmpq_mpoly_ctx.get(("d", "x", "y", "z", "q", "u", "v", "w", "t"), "lex")


def isolated(sign=-1):
    d, x, y, z, q, u, v, w, _ = CTX.gens()
    table = {(0, 1, 2, 3): d, (0, 1, 2, 2): x, (0, 1, 2, 1): y, (0, 1, 1, 2): z, (0, 1, 1, 1): q}
    for i, weight in ((1, u), (2, v), (3, w)):
        table = add_edge(table, 0, i, weight)
    total, sextic = scaled_omega(table)
    return sextic == total * 4 * u * v * w * d * d * (x * y * z + q * (x * y + x * z + y * z) + sign * d * q * q)


def quadratic(factor=2):
    d, x, y, z, q, _, _, _, t = CTX.gens()
    Z = d + x + y + z + q
    p23, p13, p12 = x + q, y + q, z + q
    value, one, two, both = Z * (1 + t), Z + t * (Z - p13), Z + t * (Z - p23), Z - p12 + t * d
    form = Z * p12 * (1 + t) ** 2 - factor * Z * q * t * (1 + t) + p13 * p23 * t ** 2
    bracket = x * y * z + q * (x * y + x * z + y * z) - d * q * q
    return one * two - value * both == form and bracket == p12 * p13 * p23 - q * q * Z


def determinant(M):
    if not M:
        return Q(1)
    return sum((-1) ** j * M[0][j] * determinant([row[:j] + row[j + 1:] for row in M[1:]]) for j in range(len(M)) if M[0][j])


def forest_sum(n, edges, X):
    """R_H(X): the sum over the forests of the determinants of 1 + (sums of X over pairs of components)."""
    total = Q(0)
    for p, weight in graph_table(n, edges, []).items():
        blocks = [[v for v in range(n) if p[v] == b] for b in range(max(p) + 1)]
        total += weight * determinant([[int(A is B) + sum(X[i][j] for i in A for j in B) for B in blocks] for A in blocks])
    return total


def adding_an_edge(shift=1, runs=40):
    rng = random.Random(10)
    number = lambda: Q(rng.randint(-9, 9), rng.randint(1, 4))
    for _ in range(runs):
        n = rng.randint(2, 4)
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        i, j = rng.choice(pairs)
        edges = [(a, b, abs(number())) for a, b in pairs if (a, b) != (i, j) and rng.random() < 0.7]
        w = Q(rng.randint(1, 9), rng.randint(1, 4))
        X = [[Q(0)] * n for _ in range(n)]
        for a in range(n):
            for b in range(a, n):
                X[a][b] = X[b][a] = number()

        def f(s, t):
            Y = [row[:] for row in X]
            Y[i][i] += shift * w + s
            Y[j][j] += shift * w + t
            Y[i][j] -= shift * w
            Y[j][i] -= shift * w
            return forest_sum(n, edges, Y)

        mixed = f(1, 1) - f(1, 0) - f(0, 1) + f(0, 0)
        if f(0, 0) - w * mixed != forest_sum(n, edges + [(i, j, w)], X):
            return False
    return True


def three_terminals(factor=1, runs=300):
    rng = random.Random(11)
    for _ in range(runs):
        n = 3 + rng.randint(0, 4)
        weight = lambda: rng.choice([0, 1, Q(1, rng.randint(1, 50)), rng.randint(1, 50)])
        edges = [(a, b, weight()) for a in range(n) for b in range(a + 1, n)]
        table = graph_table(n, edges, list(range(3, n)))
        total, q = sum(table.values()), table.get((0, 0, 0), 0)
        p = [sum(x for k, x in table.items() if k[a] == k[b]) for a, b in ((0, 1), (0, 2), (1, 2))]
        if q * q * total > factor * p[0] * p[1] * p[2]:
            return False
    return True


def main():
    for name, test, control in (("Phi with an isolated terminal, free entries", isolated, dict(sign=1)),
                                ("the quadratic in t, free entries", quadratic, dict(factor=1)),
                                ("adding an edge, 40 random cases", adding_an_edge, dict(shift=0)),
                                ("Q^2 <= P12 P13 P23, 300 random graphs", three_terminals, dict(factor=Q(99, 100)))):
        assert test(), name
        assert not test(**control), name
        print("  %s: holds; the control fails, as it must" % name)


if __name__ == "__main__":
    main()
