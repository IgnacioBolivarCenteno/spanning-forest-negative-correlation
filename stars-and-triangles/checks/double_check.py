"""Tests of statements that the note proves by hand, at random rational points; the proof does not use them.  No graph here has more
than seven vertices."""
import random
from fractions import Fraction as Q
from itertools import product

from flint import Ordering, fmpz_mpoly_ctx

from tables import CROSSING, FOUR, centred_form, forest_table, gap, gap_with_bundles

DISCRETE = 0


def logarithm(table):
    x = [c / table[DISCRETE] for c in table]
    x[DISCRETE] = Q(0)
    square = FOUR.times(x, x, Q(0))
    cube = FOUR.times(square, x, Q(0))
    return [a - b / 2 + c / 3 for a, b, c in zip(x, square, cube)]


def is_psd(matrix):
    """Exact symmetric elimination."""
    m = [list(row) for row in matrix]
    n = len(m)
    for i in range(n):
        if m[i][i] < 0 or (m[i][i] == 0 and any(m[i][j] != 0 for j in range(i, n))):
            return False
        if m[i][i] > 0:
            for r in range(i + 1, n):
                f = m[r][i] / m[i][i]
                for c in range(i, n):
                    m[r][c] -= f * m[i][c]
    return True


def is_good(table, factor=1):
    """B_sigma >= 0 and Gamma_(-sigma) >= 0; the control multiplies A by a factor below 1."""
    b0, g, a, sigma, _ = centred_form(logarithm(table), Q(1, 2))
    a = factor * a
    p = [[0, 0, 0, 1], [0, 0, -1, 0], [0, -1, 0, 0], [1, 0, 0, 0]]
    plus = [[b0[i][j] + sigma * p[i][j] for j in range(4)] for i in range(4)]
    k = [g / 2, -g / 2, -g / 2, g / 2]
    gamma = [[b0[i][j] - sigma * p[i][j] for j in range(4)] + [k[i]] for i in range(4)] + [k + [a - sigma * sigma]]
    return is_psd(plus) and is_psd(gamma)


def rational(rng, zero=0.0):
    return Q(0) if rng.random() < zero else Q(rng.randint(1, 60), rng.choice([1, 2, 5, 20, 60]))


def component(rng, kind, zero=0.0):
    """Inner edges and spokes of a random component with at most three inner vertices, as an edge list on 0..6."""
    inner = {"point": [], "edge": [(4, 5)], "path": [(4, 5), (4, 6)], "triangle": [(4, 5), (4, 6), (5, 6)]}[kind]
    n = {"point": 1, "edge": 2, "path": 3, "triangle": 3}[kind]
    edges = [(u, v, rational(rng)) for u, v in inner]
    return edges + [(4 + i, u, rational(rng, zero)) for i in range(n) for u in range(4)]


def star_right_side(p, w, bundle, second=1):
    """S^2 E{J^2 + squares} for a hub without spokes and leaves with spokes p_j and inner weights w_j."""
    leaves = range(len(p))
    s = [1 + sum(p[j]) + w[j] for j in leaves]
    a = [w[j] / s[j] for j in leaves]
    big = 1 + sum(a[j] * sum(p[j]) for j in leaves)
    variables = [(j, u) for j in leaves for u in range(4)]
    # E f = value at two points for a function of degree 2 with E n = p, E n^2 = p^2 + second * p: n = p + t, p - t, t^2 = second * p
    # is irrational, so the three points 0, 1, 2 are used: weights from the moments 1, p, p^2 + second * p.
    def weights(x):
        m1, m2 = x, x * x + second * x
        return [1 - m1 * Q(3, 2) + m2 / 2, 2 * m1 - m2, (m2 - m1) / 2]

    def integrand(n):
        m = {(u, v): bundle[u, v] + sum(n[j, u] * n[j, v] / s[j] for j in leaves) for u, v in CROSSING}
        c = {(0, 2): m[1, 3], (0, 3): -m[1, 2], (1, 2): -m[0, 3], (1, 3): m[0, 2]}
        vectors = [(Q(1), [sum(a[j] * n[j, u] for j in leaves) for u in range(4)])]
        vectors += [(a[j] / s[j], [n[j, u] for u in range(4)]) for j in leaves]
        value = big * (m[0, 2] * m[1, 3] - m[0, 3] * m[1, 2])
        value += sum(b * c[u, v] * x[u] * x[v] for b, x in vectors for u, v in CROSSING)
        total = value * value
        for i in range(len(vectors)):
            for j in range(i):
                (b, x), (e, y) = vectors[i], vectors[j]
                k = sum(c[u, v] * (x[u] * y[v] - y[u] * x[v]) for u, v in CROSSING)
                total += b * e * k * k
        return total

    def mean(fixed, rest):
        if not rest:
            return integrand(fixed)
        j, u = rest[0]
        if p[j][u] == 0:
            return mean({**fixed, (j, u): 0}, rest[1:])
        return sum(f * mean({**fixed, (j, u): x}, rest[1:]) for x, f in enumerate(weights(p[j][u])))
    product = Q(1)
    for x in s:
        product *= x
    return product * product * mean({}, variables)


def test_star_formula(rng):
    wrong = control = 0
    for case in range(16):
        k = 1 + case % 2
        p = [[rational(rng, 0.0 if k == 1 else 0.35) for _ in range(4)] for _ in range(k)]
        w = [rational(rng) for _ in range(k)]
        bundle = {e: Q(rng.randint(-6, 6), rng.randint(1, 4)) for e in CROSSING}
        edges = [(4, 5 + j, w[j]) for j in range(k)] + [(5 + j, u, p[j][u]) for j in range(k) for u in range(4)]
        table = forest_table(5 + k, edges, Q(1), Q(0))
        left = gap_with_bundles(table, bundle, Q(0))
        wrong += left != star_right_side(p, w, bundle)
        control += left != star_right_side(p, w, bundle, 2)
    assert wrong == 0 and control > 0
    print("  star formula against forests, one and two leaves: 16 cases, 0 wrong; control: %d wrong" % control, flush=True)


def test_star_bracket(rng):
    """F(f) = S J(f) for three leaves, in letters: each term involves at most three leaves, so this is the general case."""
    names = ["n%d%s" % (j, u) for j in range(3) for u in "abcd"] + ["w0", "w1", "w2", "r0", "r1", "r2"]
    ring = fmpz_mpoly_ctx.get(names + ["al", "x", "vac", "vad", "vbc", "vbd"], Ordering.lex)
    g = ring.gens()
    one, zero = ring.constant(1), ring.constant(0)
    n = [dict(enumerate(g[4 * j:4 * j + 4])) for j in range(3)]
    w, r, al, x, v = g[12:15], g[15:18], g[18], g[19], dict(zip(CROSSING, g[20:24]))  # r_j = 1 + P_j
    s = [a + b for a, b in zip(r, w)]
    big = s[0] * s[1] * s[2]

    def pair(m, k):
        """<cof of m, k> for the rank one matrices of the vectors m and k: a product of two determinants"""
        return (m[0] * k[1] - k[0] * m[1]) * (m[2] * k[3] - k[2] * m[3])

    def cross(m, k):
        return sum((v[a, b] * m[a] * k[b] for a, b in CROSSING), zero)
    left = zero  # sum over the sets I of leaves joined to the hub
    for joined in product((0, 1), repeat=3):
        inside = [j for j in range(3) if joined[j]]
        blocks = [({u: sum((n[j][u] for j in inside), zero) for u in range(4)}, 1 + sum((r[j] - 1 for j in inside), zero))]
        blocks += [(n[j], r[j]) for j in range(3) if not joined[j]]
        weight = one
        for j in inside:
            weight = weight * w[j]
        for skip in product((0, 1), repeat=len(blocks)):
            chosen = [b[0] for b, t in zip(blocks, skip) if t]
            if len(chosen) > 2:
                continue
            term = weight * (al if not chosen else cross(chosen[0], chosen[0]) if len(chosen) == 1 else x * pair(*chosen))
            for b, t in zip(blocks, skip):
                if not t:
                    term = term * b[1]
            left = left + term
    # S J(f), multiplied by S^2 to clear the denominators of a_j = w_j / s_j, b_j = w_j / s_j^2 and C
    rest = [s[1] * s[2], s[0] * s[2], s[0] * s[1]]  # S / s_j
    h = {u: sum((w[j] * rest[j] * n[j][u] for j in range(3)), zero) for u in range(4)}  # S h
    hh = big + sum((w[j] * rest[j] * (r[j] - 1) for j in range(3)), zero)  # S H
    f_c = al * big * big + sum((big * rest[j] * cross(n[j], n[j]) for j in range(3)), zero)  # S^2 f(C)
    f_c = f_c + x * sum((rest[i] * rest[j] * pair(n[i], n[j]) for i in range(3) for j in range(i)), zero)
    omega = cross(h, h) + sum((w[j] * rest[j] * rest[j] * cross(n[j], n[j]) for j in range(3)), zero)  # S^2 <v, Omega>
    with_c = sum((rest[j] * pair(n[j], h) for j in range(3)), zero)  # S^3 <cof C, Omega>
    with_c = with_c + sum((rest[j] * w[i] * rest[i] * rest[i] * pair(n[j], n[i]) for i in range(3) for j in range(3)), zero)
    right = hh * f_c + big * omega + x * with_c  # S^3 J(f) = S^2 (S J(f))
    assert left * big * big == right
    assert left * big * big != right + x * with_c
    print("  F(f) = S J(f) for three leaves: equal in letters; control, a doubled term: not equal", flush=True)


def test_good_tables(rng):
    counts = {}
    for case in range(1200):
        kind = ["point", "edge", "path", "triangle"][case % 4]
        table = forest_table(7, component(rng, kind, 0.25), Q(1), Q(0))
        assert is_good(table), kind
        assert gap(table, table, Q(0)) >= 0
        if not is_good(table, Q(1, 2)):
            counts[kind] = counts.get(kind, 0) + 1
    assert counts
    print("  1200 components with at most three vertices are good; control, A/2 in place of A: fails for", counts, flush=True)


def test_missing_end(rng):
    fails = 0
    for case in range(400):
        d = case % 4
        edges = [(4 + i, 4 + j, rational(rng, 0.3)) for i in range(3) for j in range(i)]
        edges += [(4 + i, u, rational(rng, 0.4)) for i in range(3) for u in range(4) if u != d]
        table = forest_table(7, edges, Q(1), Q(0))
        x, y, z = [u for u in range(4) if u != d]
        t = {name: table[FOUR.block(b)] / table[DISCRETE] for name, b in
             (("xy", (x, y)), ("yz", (y, z)), ("xz", (x, z)), ("xyz", (x, y, z)))}
        kappa = t["xyz"] - t["xy"] * t["yz"] - t["yz"] * t["xz"] - t["xz"] * t["xy"]
        assert t["yz"] * t["xz"] >= kappa * (t["yz"] + t["xz"])
        assert is_good(table)
        _, g, a, sigma, _ = centred_form(logarithm(table), Q(1, 2))
        assert g == a == sigma == 0
        fails += t["yz"] * t["xz"] < t["xyz"] * (t["yz"] + t["xz"])
    assert fails > 0
    print("  400 components that miss an end are good; control, table entry in place of kappa: fails %d times" % fails, flush=True)


def test_last_inequality(rng):
    """(tr Wv)^2 <= tr(vWvW) + sum_j (2/P_j)[...] for symmetric matrices v, one to five leaves."""
    fails = 0
    for case in range(1500):
        k = 1 + case % 5
        big_p, w = [rational(rng) for _ in range(k)], [rational(rng) for _ in range(k)]
        s = [1 + x + y for x, y in zip(big_p, w)]
        a = [y / x for x, y in zip(s, w)]
        h = 1 + sum(x * y for x, y in zip(a, big_p))
        weight = [[a[i] * a[j] + (a[i] / s[i] if i == j else 0) for j in range(k)] for i in range(k)]
        v = [[Q(0)] * k for _ in range(k)]
        for i in range(k):
            for j in range(i + 1):
                v[i][j] = v[j][i] = Q(rng.randint(-9, 9), rng.randint(1, 4)) + (3 if i == j else 0)
        wv = [[sum(weight[i][q] * v[q][j] for q in range(k)) for j in range(k)] for i in range(k)]
        trace = sum(wv[i][i] for i in range(k))
        right = sum(wv[i][j] * wv[j][i] for i in range(k) for j in range(k))
        for j in range(k):
            vwv = sum(v[j][q] * wv[q][j] for q in range(k))
            right += 2 / big_p[j] * ((h * v[j][j] / s[j] + wv[j][j]) ** 2 + weight[j][j] * vwv - wv[j][j] ** 2)
        assert trace ** 2 <= right
        fails += 4 * trace ** 2 > right
    assert fails > 0
    print("  last inequality for stars: 1500 cases, 0 wrong; control, factor 4 on the left: fails %d times" % fails, flush=True)


def test_theorem(rng):
    for case in range(300):
        edges = component(rng, "edge", 0.2) + [(6, u, rational(rng, 0.2)) for u in range(4)]
        edges += [(u, v, rational(rng, 0.5)) for u in range(4) for v in range(u)]
        table = forest_table(7, edges, Q(1), Q(0))
        assert is_good(table) and gap(table, table, Q(0)) >= 0
    print("  300 graphs with two components and edges between the ends: good, and the gap is >= 0", flush=True)


def main():
    rng = random.Random(20261224)
    for test in (test_star_formula, test_star_bracket, test_good_tables, test_missing_end, test_last_inequality, test_theorem):
        test(rng)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O: the checks are assert statements")
    main()
