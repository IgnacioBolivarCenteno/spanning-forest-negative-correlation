"""The exact identities behind the proofs, on small random graphs in rational arithmetic, each with a wrong version that has to fail."""
import random
from fractions import Fraction
from itertools import combinations

from engine import det, enumerate_forests, solve


def random_weights(rng, n, density=1.0, absent=()):
    w = [[Fraction(0)] * n for _ in range(n)]
    for i, j in combinations(range(n), 2):
        if (i, j) not in absent and rng.random() < density:
            w[i][j] = w[j][i] = Fraction(rng.randint(1, 40), rng.randint(4, 40))
    return w


def laplacian(w):
    n = len(w)
    return [[sum(w[i]) if i == j else -w[i][j] for j in range(n)] for i in range(n)]


def trees(w):
    L = laplacian(w)
    return det([row[1:] for row in L[1:]])


def green(w):
    """The matrix g with L g = 1 - J/n and zero row sums."""
    n = len(w)
    shifted = [[x + Fraction(1, n) for x in row] for row in laplacian(w)]
    columns = [solve(shifted, [i == j for i in range(n)]) for j in range(n)]
    return [[columns[j][i] - Fraction(1, n) for j in range(n)] for i in range(n)]


def partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for k in range(len(rest) + 1):
        for chosen in combinations(rest, k):
            left = [x for x in rest if x not in chosen]
            for p in partitions(left):
                yield [(first, *chosen)] + p


def factorial(k):
    return 1 if k < 2 else k * factorial(k - 1)


def gauge_formula(rng):
    """Lemma 4.1: Z = T sum_S det g[S] sum over partitions of S of prod J_A. Control: exponent 1 in place of 2."""
    good = bad = 0
    for _ in range(12):
        n = rng.choice((3, 4, 5))
        w = random_weights(rng, n)
        edges = [(i, j, w[i][j]) for i, j in combinations(range(n), 2)]
        Z, T, g = enumerate_forests(n, edges), trees(w), green(w)

        def total(exponent):
            def J(A):
                value = Fraction(exponent * factorial(len(A) - 1), n ** len(A))
                return value + (1 if len(A) == 1 else -w[A[0]][A[1]] if len(A) == 2 else 0)
            result = Fraction(0)
            for size in range(n + 1):
                for S in combinations(range(n), size):
                    weight = Fraction(0)
                    for p in partitions(list(S)):
                        value = Fraction(1)
                        for A in p:
                            value *= J(A)
                        weight += value
                    result += weight * det([[g[i][j] for j in S] for i in S])
            return T * result
        good += total(2) == Z
        bad += total(1) == Z
    assert (good, bad) == (12, 0)
    print("  Z in terms of the pseudoinverse (Lemma 4.1): 12 of 12; control with (1 - nu)^-1: 0 of 12")


def gauge_change(rng):
    """Lemma 6.2: E(alpha, beta) in terms of E'. Control: the sign of K^2 in the two sums."""
    good = bad = 0
    for _ in range(12):
        n = rng.choice((6, 7, 8))
        w = random_weights(rng, n, 0.8, absent=((0, 1), (2, 3)))
        for i in range(n - 1):  # a path through all vertices except the pairs e, f keeps the graph connected
            if (i, i + 1) not in ((0, 1), (2, 3)):
                w[i][i + 1] = w[i + 1][i] = Fraction(rng.randint(1, 9), 4)
        w[0][4] = w[4][0] = w[1][4] = w[4][1] = Fraction(3, 2)
        g = green(w)
        al = [g[i][0] - g[i][1] for i in range(n)]
        ga = [g[i][2] - g[i][3] for i in range(n)]
        K, s, t = al[2] - al[3], ga[0], al[2]
        al1, ga1 = [x - t for x in al], [x - s for x in ga]
        energy = lambda x, y: sum(w[i][j] * (x[i] * y[j] - x[j] * y[i]) ** 2 for i, j in combinations(range(n), 2))
        Re, Rf = al[0] - al[1], ga[2] - ga[3]
        rest = energy(al, ga) - energy(al1, ga1) - s * s * Re - t * t * Rf + 2 * s * t * K
        good += rest == 2 * s * (K * K + K * al1[1]) + 2 * t * (K * K + K * ga1[3])
        bad += rest == 2 * s * (-K * K + K * al1[1]) + 2 * t * (-K * K + K * ga1[3])
    assert (good, bad) == (12, 0)
    print("  change of gauge in E (Lemma 6.2): 12 of 12; control with -K^2: 0 of 12")


def subdivision(rng):
    """Lemma 7.2: a path in place of an edge. Control: without the 1 that is subtracted."""
    good = bad = 0
    for _ in range(12):
        weight = lambda: Fraction(rng.randint(1, 50), rng.randint(5, 50))
        edges = [(i, j, weight()) for i, j in combinations(range(4), 2)]
        first, second = [weight() for _ in range(3)], [weight() for _ in range(2)]
        (a, b, _), (c, d, _) = edges[0], edges[1]
        long_graph = edges[2:] + [(a, 4, first[0]), (4, 5, first[1]), (5, b, first[2]), (c, 6, second[0]), (6, d, second[1])]

        def factors(u, shift):
            product = value = Fraction(1)
            for x in u:
                product *= 1 + x
                value *= 1 + 1 / x
            full = Fraction(1)
            for x in u:
                full *= x
            return product - full, 1 / (value - shift)
        (D1, x1), (D2, x2) = factors(first, 1), factors(second, 1)
        exact = enumerate_forests(7, long_graph)
        good += exact == D1 * D2 * enumerate_forests(4, edges[2:] + [(a, b, x1), (c, d, x2)])
        y1, y2 = factors(first, 0)[1], factors(second, 0)[1]
        bad += exact == D1 * D2 * enumerate_forests(4, edges[2:] + [(a, b, y1), (c, d, y2)])
    assert (good, bad) == (12, 0)
    print("  edges replaced by paths (Lemma 7.2): 12 of 12; control without the 1: 0 of 12")


def main():
    rng = random.Random(20261223)
    gauge_formula(rng)
    gauge_change(rng)
    subdivision(rng)


if __name__ == "__main__":
    main()
