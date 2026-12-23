"""Theorem 2.2 on nine families of graphs with growing n: exact values of N/Z^2 against K^2 + E' + S2.

For each family the ratio of the exact value to the main term is extrapolated to n = infinity and has to be 1. The controls are wrong
versions of the formula: one term left out or doubled, or E' without the change of gauge; each has to miss 1 where the changed term counts.
The error, divided by the bound of the theorem, has to stay bounded.
"""
import random

from engine import enumerate_forests, expand, forest_sum, gap, limit, main_terms


def graph(rows, inner, links=()):
    """a, b, c, d and two large classes P, Q. rows: weights of a, b, c, d to P and Q; inner = (PP, PQ, QQ)."""
    W = [[0] * 6 for _ in range(6)]
    for i, row in enumerate(rows):
        for j in (0, 1):
            W[i][4 + j] = W[4 + j][i] = row[j]
    W[4][4], W[5][5] = inner[0], inner[2]
    W[4][5] = W[5][4] = inner[1]
    for i, j, w in links:
        W[i][j] = W[j][i] = w
    return W


ALL = [(0, 2, 1), (0, 3, 1), (1, 2, 1), (1, 3, 1)]
COMPLETE = [[0, 0, 1, 1, 1], [0, 0, 1, 1, 1], [1, 1, 0, 0, 1], [1, 1, 0, 0, 1], [1, 1, 1, 1, 1]]
PART = [0, 1, 0, 2, 0, 1, 2]
TRIPARTITE = [[int(PART[r] != PART[s]) for s in range(7)] for r in range(7)]
for i, j in ((0, 1), (2, 3)):
    TRIPARTITE[i][j] = TRIPARTITE[j][i] = 0

# name, matrix, z, sizes of the large classes; the last item lists the wrong versions that have to fail for this family
FAMILIES = [
    ("complete graph", COMPLETE, 1, [(m,) for m in (12, 24, 48, 80, 120)], ["no E'", "E' twice"]),
    ("K_{m,m}, two edges", graph([(0, 1), (1, 0), (0, 1), (1, 0)], (0, 1, 0), [(0, 3, 1), (1, 2, 1)]), 1,
     [(m, m) for m in (6, 10, 16, 23, 30)], ["no K^2", "no E'", "E' twice"]),
    ("K_{m,3m}, two edges", graph([(0, 1), (1, 0), (0, 1), (1, 0)], (0, 1, 0), [(0, 3, 1), (1, 2, 1)]), 1,
     [(m, 3 * m) for m in (4, 7, 11, 15, 19)], ["no K^2", "no E'", "E' twice"]),
    ("K_{m,m,m}, two edges", TRIPARTITE, 1, [(m, m, m) for m in (2, 4, 6, 8, 10)], ["no E'", "E' twice"]),
    ("weights 1/3 to 3, two links", graph([(3, 6), (1, 9), (9, 3), (2, 8)], (0, 3, 9), [(0, 2, 1), (1, 3, 1)]), 3,
     [(m, m) for m in (6, 10, 16, 23, 30)], ["no K^2"]),
    ("no link, K = E' = 0", graph([(1, 2), (1, 2), (2, 1), (2, 1)], (0, 1, 8)), 1,
     [(m, m) for m in (6, 10, 16, 23, 30)], ["no S2", "S2 twice"]),
    ("no link, K = 0, first", graph([(3, 0), (3, 0), (3, 0), (0, 3)], (3, 1, 3)), 1,
     [(m, m) for m in (8, 14, 21, 28, 35)], ["no S2", "S2 twice", "E' in the mean-zero gauge"]),
    ("no link, K = 0, second", graph([(5, 1), (5, 1), (1, 0), (0, 5)], (1, 1, 4)), 1,
     [(m, m) for m in (8, 14, 21, 28, 35)], ["no E'", "no S2", "S2 twice"]),
    ("no link, K = 0, third", graph([(8, 1), (8, 1), (9, 1), (0, 1)], (3, 1, 2)), 2,
     [(m, m) for m in (8, 14, 21, 28, 35)], ["no E'", "no S2", "S2 twice", "E' in the mean-zero gauge"]),
]
WRONG = {"no K^2": lambda t: t["E"] + t["S2"], "no E'": lambda t: t["K"] ** 2 + t["S2"], "no S2": lambda t: t["K"] ** 2 + t["E"],
         "E' twice": lambda t: t["K"] ** 2 + 2 * t["E"] + t["S2"], "S2 twice": lambda t: t["K"] ** 2 + t["E"] + 2 * t["S2"],
         "E' in the mean-zero gauge": lambda t: t["K"] ** 2 + t["E mean-zero gauge"] + t["S2"]}


def check_engine():
    rng = random.Random(7)
    wrong = 0
    for _ in range(12):
        n = [1, 1, 1, rng.randint(1, 2), rng.randint(1, 2)]
        W = [[0] * 5 for _ in range(5)]
        for r in range(5):
            for s in range(r + 1):
                W[r][s] = W[s][r] = rng.randint(0, 4)
        for r in range(3):
            W[r][r] = 0
        z = rng.randint(1, 3)
        exact = enumerate_forests(sum(n), expand(n, W, z)) * z ** sum(n)
        assert forest_sum(n, W, z) == exact
        W[0][4] = W[4][0] = W[0][4] + 1
        wrong += forest_sum(n, W, z) != exact
    assert wrong == 12
    print("  exact forest sums: 12 of 12 agree with enumeration; control with one weight changed: 0 of 12")


def main():
    check_engine()
    for name, W, z, sizes, controls in FAMILIES:
        points, errors, wrong = [], [], {c: [] for c in controls}
        for bulk in sizes:
            n = [1] * (len(W) - len(bulk)) + list(bulk)
            value, t = gap(n, W, z), main_terms(n, W, z)
            assert t["K"] ** 2 >= 0 and t["E"] >= 0 and t["S2"] >= 0
            main_term, size = t["K"] ** 2 + t["E"] + t["S2"], t["n"]
            points.append((size, value / main_term))
            errors.append(abs(float((value - main_term) * size ** 6 / (1 + size * t["wbar"] + size ** 3 * abs(t["K"])))))
            for c in controls:
                predicted = WRONG[c](t)
                wrong[c].append((size, value / predicted if predicted else 10 ** 6))
        ratio = limit(points)
        assert abs(ratio - 1) < 0.01, (name, ratio)
        assert errors[-1] < 1.25 * errors[-2], (name, errors)
        bad = {c: limit(p) if p[-1][1] < 10 ** 5 else float("inf") for c, p in wrong.items()}
        assert all(abs(x - 1) > 0.1 for x in bad.values()), (name, bad)
        print("  %-27s n = %3d to %3d: ratio %.3f to %.3f, limit %.4f; error/bound at most %.1f; controls: %s" % (
            name, points[0][0], points[-1][0], points[0][1], points[-1][1], ratio, max(errors),
            ", ".join("%s %.2f" % (c, x) for c, x in bad.items())), flush=True)


if __name__ == "__main__":
    main()
