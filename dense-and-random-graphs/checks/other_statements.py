"""Pairs with a common end (Proposition 6.3) and the spectral gap of the graph classes (Lemma 7.1)."""
import random
from fractions import Fraction

from engine import gap, limit, potential


def star(rows, inner, bc):
    """a, b, c and two large classes. rows: weights of a, b, c to P and Q; inner = (PP, PQ, QQ); bc = weight of the edge bc."""
    W = [[0] * 5 for _ in range(5)]
    for i, row in enumerate(rows):
        for j in (0, 1):
            W[i][3 + j] = W[3 + j][i] = row[j]
    W[1][2] = W[2][1] = bc
    W[3][3], W[4][4] = inner[0], inner[2]
    W[3][4] = W[4][3] = inner[1]
    return W


FAMILIES = [("complete graph", star([(1, 1)] * 3, (1, 1, 1), 1), 1), ("K_{m,m}", star([(0, 1), (1, 0), (1, 0)], (0, 1, 0), 0), 1),
            ("two clusters", star([(10, 1), (1, 10), (10, 1)], (10, 1, 10), 1), 10), ("uneven", star([(5, 0), (1, 3), (0, 2)], (1, 1, 4), 3), 2)]


def common_end():
    for name, W, z in FAMILIES:
        ratio, third, fourth = [], [], []
        for m in (10, 20, 35, 50):
            n = [1, 1, 1, m, m]
            size = sum(n)
            value = gap(n, W, z, (0, 1), (0, 2))
            ga = potential(n, W, z, 0, 2, 2)  # e = ab, f = ac
            K = ga[0] - ga[1]
            ratio.append((size, value / K ** 2))
            third.append(abs(float((value - K ** 2) * size ** 3)))
            fourth.append(abs(float((value - K ** 2) * size ** 4)))
        assert abs(limit(ratio) - 1) < 0.01 and third[-1] < 1.25 * third[-2] and fourth[-1] > 1.1 * fourth[-2], (name, third, fourth)
        print("  common end, %-14s n = 23 to 103: N/(Z K)^2 = %.3f to %.3f, limit %.4f; n^3 error at most %.1f; control: n^4 error still grows, %.0f to %.0f in the last step"
              % (name, ratio[0][1], ratio[-1][1], limit(ratio), max(third), fourth[-2], fourth[-1]))


def positive_semidefinite(rows):
    a = [row[:] for row in rows]
    n = len(a)
    for k in range(n):
        if a[k][k] < 0 or (a[k][k] == 0 and any(a[k][k:])):
            return False
        for r in range(k + 1, n):
            if a[r][k]:
                factor = a[r][k] / a[k][k]
                a[r] = [x - factor * y for x, y in zip(a[r], a[k])]
    return True


def spectral_gap():
    """L - c (1 - J/n) is positive semidefinite for c = (least number of common neighbours)/4, not for 8 times this value."""
    rng = random.Random(3)
    good = bad = graphs = 0
    while graphs < 20:
        n, p = rng.randint(9, 14), rng.choice((0.6, 0.75, 0.9))
        adjacent = [[False] * n for _ in range(n)]
        for i in range(n):
            for j in range(i):
                adjacent[i][j] = adjacent[j][i] = rng.random() < p
        common = min(sum(adjacent[i][k] and adjacent[j][k] for k in range(n)) for i in range(n) for j in range(i))
        if not common:
            continue
        graphs += 1

        def shifted(c):
            return [[Fraction(sum(adjacent[i])) - c + Fraction(c) / n if i == j else Fraction(c) / n - adjacent[i][j] for j in range(n)] for i in range(n)]
        good += positive_semidefinite(shifted(Fraction(common, 4)))
        bad += positive_semidefinite(shifted(Fraction(2 * common)))
    assert good == 20 and bad < 10, (good, bad)
    print("  spectral gap at least a quarter of the common neighbours: 20 of 20; control with twice the number: %d of 20" % bad)


def main():
    common_end()
    spectral_gap()


if __name__ == "__main__":
    main()
