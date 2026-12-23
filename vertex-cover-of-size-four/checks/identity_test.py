"""Double check, not part of the proof: the identities of the note on random weighted graphs, in exact arithmetic.

Graphs with cover {c, z1, z2, z3}, a vertex d outside it and up to five further vertices; random edges, positive rational weights,
rational masses of both signs. Checked: B = sum of the X_p; both path identities; the decomposition of R(m) and Z_0 B(m) into
squares and terms D l(m) l(m'); D >= 0; the inequality A_0 R >= Z_0 B^2; the pendant step; the formulas for the second
derivatives at m = 0, on random tables. The first identity without the cube term fails on every graph with a cube.
Letters: B, A_0, Z_0 are A(m), A(0), Z(0) in the note, e is the sum E, l is the factor l_tau, T is theta_f, and in the last part
g is the function h of (2.3) and A1, A2 are the products Pi_1, Pi_2 of (2.4).
"""
import random
from fractions import Fraction as Q
from itertools import combinations

import weights
from forests import add_edge, canonical, table_of

C, D, G = 0, 4, "g"
TERMS = []


def polynomial_D(values):
    if not TERMS:
        matchings, squares, cubes = weights.build_D()
        TERMS.extend((int(c), tuple(map(int, m))) for m, c in (matchings + squares + 4 * cubes).to_dict().items())
    total = Q(0)
    for c, m in TERMS:
        f = Q(c)
        for v, e in zip(values, m):
            if e:
                f *= v**e
                if not f:
                    break
        total += f
    return total


def classes(table, c, d, g):
    """A = (cd|g), B = (cg|d), C = (dg|c), e = (c|d|g), F = (cdg), by position in the label."""
    out = dict.fromkeys("ABCeF", 0)
    for label, v in table.items():
        x, y, h = label[c], label[d], label[g]
        out["F" if x == y == h else "A" if x == y else "B" if x == h else "C" if y == h else "e"] += v
    return out


def R_of(k):
    return k["A"] * (k["A"] + k["B"] + k["C"] + k["e"]) + k["B"] * k["C"] - k["e"] * k["F"]


def rule(pattern):
    """pattern: list of (direction, rank, T) in the order of the first path."""
    if not pattern:
        return 1
    if len(pattern) == 1:
        return pattern[0][2] if pattern[0][0] > 0 else 2 - pattern[0][2]
    for s in range(1, len(pattern)):
        left, right = pattern[:s], pattern[s:]
        if max(p[1] for p in left) < min(p[1] for p in right):
            return rule(left) * rule(right)
        if min(p[1] for p in left) > max(p[1] for p in right):
            return 2 - (2 - rule(left)) * (2 - rule(right))
    raise AssertionError("pattern not separable")


def steps(path):
    """edge -> (number, direction), the direction taken from the smaller to the larger end."""
    return {frozenset(e): (n, 1 if e[0] < e[1] else -1) for n, e in enumerate(zip(path, path[1:]))}


def one_graph(rng, outside, density):
    n = 5 + outside
    w = {}
    number = lambda: Q(rng.randint(1, 30), rng.randint(1, 30)) * Q(2)**rng.randint(-3, 3)

    def draw(i, j, p):
        if rng.random() < p:
            w[i, j] = w[j, i] = number()

    for i, j in combinations(range(4), 2):
        draw(i, j, 0.6 * density)
    for z in (1, 2, 3):
        draw(z, D, 0.95)
    for u in range(5, n):
        for t in range(4):
            draw(u, t, density)
    mass = [0 if v in (C, D) else Q(rng.randint(-60, 60), rng.randint(1, 12)) for v in range(n)]
    none = [0] * n

    def forest_table(terminals, others, m):
        def weight(u, v):
            return m[v] if u == G else m[u] if v == G else w.get((u, v), 0)
        return table_of(terminals, others, weight)

    paths = []

    def extend(p):
        if p[-1] == D:
            paths.append(tuple(p))
            return
        for u in range(n):
            if u not in p and (p[-1], u) in w:
                extend(p + [u])

    extend([C])

    def X(p, m):
        rest = [v for v in range(n) if v not in p]
        raised = {v: m[v] + sum(w.get((v, x), 0) for x in p) for v in rest}
        f = Q(1)
        for a, b in zip(p, p[1:]):
            f *= w[a, b]
        return f * sum(forest_table([v for v in rest if v < 4] + [G], [v for v in rest if v > 4], raised).values())

    X1, X0 = [X(p, mass) for p in paths], [X(p, none) for p in paths]
    whole = [0, 1, 2, 3, D, G]
    now, start = (classes(forest_table(whole, range(5, n), m), 0, 4, 5) for m in (mass, none))
    R, B, A0, Z0 = R_of(now), now["A"], start["A"], sum(start.values())
    assert B == sum(X1) and A0 == sum(X0)
    where = [steps(p) for p in paths]

    def U(s, t):
        common = sorted((s[e][0], e) for e in s if e in t)
        return rule([(s[e][1] * t[e][1], t[e][0], 1 + 1 / w[tuple(e)]) for _, e in common])

    table = [[U(s, t) for t in where] for s in where]
    first = sum(X1[i] * X1[j] * u for i, row in enumerate(table) for j, u in enumerate(row))
    second = sum(X0[i] * X1[j] * u for i, row in enumerate(table) for j, u in enumerate(row))

    size = {u: 1 + sum(w.get((u, t), 0) for t in range(4)) for u in range(5, n)}
    cube1 = cube2 = 0
    triple1 = triple2 = Q(0)
    skip = set()
    for three in combinations(range(5, n), 3):
        l1 = l0 = Q(1)
        for u in range(5, n):
            if u not in three:
                l1, l0 = l1 * (size[u] + mass[u]), l0 * size[u]
        x, y = [w.get((C, u), 0) for u in three], [w.get((D, z), 0) for z in (1, 2, 3)]
        W = [[w.get((u, z), 0) for z in (1, 2, 3)] for u in three]
        cubes = Q(0)
        for i in range(3):
            for t in range(3):
                rows, cols = [r for r in range(3) if r != i], [z for z in range(3) if z != t]
                for order in (cols, cols[::-1]):
                    missing = set(zip(rows, order))
                    q = x[rows[0]] * x[rows[1]] * y[cols[0]] * y[cols[1]]
                    for r in range(3):
                        for z in range(3):
                            if (r, z) not in missing:
                                q *= W[r][z]
                    cubes += q
        cube1, cube2 = cube1 + cubes * l1 * l1, cube2 + cubes * l1 * l0
        value = polynomial_D(x + y + W[0] + W[1] + W[2])
        assert value >= 0
        triple1, triple2 = triple1 + value * l1 * l1, triple2 + value * l1 * l0
        for a in three:
            for b in three:
                if a < b:
                    k = sum(three) - a - b
                    for z in (1, 2, 3):
                        for v in (1, 2, 3):
                            if v != z:
                                skip.add(frozenset(map(frozenset, ((a, z), (b, z), (k, v)))))
    assert first + 4 * cube1 == R and second + 4 * cube2 == Z0 * B
    assert (first == R) == (cube1 == 0)                                  # control
    # squares: one for each set S of edges with at most two components that avoid c and d, except the 18 sets of each triple
    sums = {}
    for p, a1, a0 in zip(paths, X1, X0):
        for r in range(len(p)):
            for S in combinations(range(len(p) - 1), r):
                parts = []
                for i in S:
                    if parts and parts[-1][-1] == i - 1:
                        parts[-1].append(i)
                    else:
                        parts.append([i])
                inner = [q for q in parts if q[0] > 0 and q[-1] < len(p) - 2]
                key = frozenset(frozenset(p[i:i + 2]) for i in S)
                if len(inner) > 2 or key in skip:
                    continue
                chi, lowest = 1, []
                for q in inner:
                    a, b = p[q[0]], p[q[-1] + 1]
                    chi *= 1 if a < b else -1
                    lowest.append(min(a, b))
                if len(lowest) == 2 and lowest[0] > lowest[1]:
                    chi = -chi
                s = sums.setdefault(key, [0, 0])
                s[0], s[1] = s[0] + chi * a1, s[1] + chi * a0
    squares = mixed = Q(0)
    for S, (a, b) in sums.items():
        f = Q(1)
        for e in S:
            f *= w[tuple(e)]
        squares, mixed = squares + a * a / f, mixed + a * b / f
    assert squares + triple1 == R and mixed + triple2 == Z0 * B
    assert A0 * R >= Z0 * B * B
    # pendant step: a new vertex 9 joined to d only
    y = number()
    t = forest_table(whole, range(5, n), mass)
    extended = {}
    for label, v in t.items():
        for joined, f in ((True, y), (False, 1)):
            q = canonical(label + ((label[4],) if joined else ("new",)))
            extended[q] = extended.get(q, 0) + v * f
    longer = classes(extended, 0, 6, 5)
    assert R_of(longer) == (y + y * y) * R and longer["A"] == y * B
    return cube1 != 0


def set_partitions(k):
    def go(prefix, blocks):
        if len(prefix) == k:
            yield prefix
            return
        for b in range(blocks + 1):
            yield from go(prefix + (b,), max(blocks, b + 1))
    return list(go((), 0))


def derivatives(rng, k, a, b, c, d):
    """Second derivatives of g = A_0/Z_0 - 2B/Z + R/Z^2 at 0 for a random table on k points, from its Taylor polynomial."""
    q = {p: Q(rng.randint(0, 9), rng.randint(1, 9)) for p in set_partitions(k)}
    total = sum(q.values()) or Q(1)
    P = lambda f: sum(v for p, v in q.items() if f(p)) / total

    def value(m, without=()):
        """Sum over tables of the product of 1 + m(block), leaving out the blocks of the points in `without`."""
        out = Q(0)
        for p, v in q.items():
            blocks = [p[i] for i in without]
            if len(set(blocks)) < len(blocks):
                continue
            for x in set(p) - set(blocks):
                v = v * (1 + sum(m[i] for i in range(k) if p[i] == x))
            out += v
        return out

    def B(m):
        out = Q(0)
        for p, v in q.items():
            if p[c] == p[d]:
                for x in set(p) - {p[c]}:
                    v = v * (1 + sum(m[i] for i in range(k) if p[i] == x))
                out += v
        return out

    # g Z^2 is a polynomial of degree <= 2 in each of two directions; g and its gradient vanish at 0, so g Z^2 / Z_0^2 has the same Hessian
    def h(s, t):
        m = [Q(0)] * k
        m[a] += s
        m[b] += t
        Z = value(m)
        R = value(m, (c,)) * value(m, (d,)) - Z * value(m, (c, d))
        return (P(lambda p: p[c] == p[d]) * Z * Z - 2 * B(m) * Z + R) / total**2

    def second(line):
        """2 x the coefficient of s^2 of a polynomial of degree at most 4 with no terms of degree 0 and 1."""
        assert line(Q(0)) == 0
        f1, f2, f3, f4 = (line(Q(i)) / i for i in (1, 2, -1, -2))
        # line(s)/s = c1 + c2 s + c3 s^2 + c4 s^3
        c1 = (4 * (f1 + f3) - (f2 + f4)) / 6
        c2 = (8 * (f1 - f3) - (f2 - f4)) / 12
        assert c1 == 0
        return 2 * c2

    naa, nbb, both = second(lambda s: h(s, 0)), second(lambda s: h(0, s)), second(lambda s: h(s, s))
    nab = (both - naa - nbb) / 2
    A1 = P(lambda p: p[a] == p[c]) * P(lambda p: p[b] == p[d])
    A2 = P(lambda p: p[a] == p[d]) * P(lambda p: p[b] == p[c])

    def addable(p):
        if p[a] == p[b]:
            return False
        r = [p[a] if x == p[b] else x for x in p]
        return r[c] != r[d]

    excess = P(lambda p: p[a] != p[b]) * P(lambda p: p[c] != p[d]) - P(addable)
    assert nab == A1 + A2 - excess and naa * nbb == 4 * A1 * A2
    assert naa == 2 * P(lambda p: p[a] == p[c]) * P(lambda p: p[a] == p[d])


def main():
    rng = random.Random(20261222)
    cubes = 0
    sizes = [0, 1, 2, 3, 3, 3, 4, 4, 4, 5]
    for i in range(20):
        cubes += one_graph(rng, sizes[i % 10], 1 if i % 3 == 0 else 0.85)
    assert cubes >= 5
    print("  20 random graphs with 5 to 10 vertices, %d of them with a cube: all identities hold" % cubes)
    for _ in range(40):
        derivatives(rng, 4, 0, 1, 2, 3)
        derivatives(rng, 3, 0, 1, 1, 2)
    print("  80 random tables: the formulas for the second derivatives hold")


if __name__ == "__main__":
    main()
