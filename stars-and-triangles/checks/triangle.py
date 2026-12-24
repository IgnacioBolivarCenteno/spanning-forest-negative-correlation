"""Step 3: the triangle (Proposition "triangle" of the note): the formula, one constant, and six positive minors."""
from itertools import combinations, product

from flint import Ordering, fmpz_mpoly_ctx

from tables import CROSSING, FOUR, forest_table, gap_with_bundles

EDGES = [(0, 1), (0, 2), (1, 2)]
SPOKES = [(i, u) for i in range(3) for u in range(4)]


def partitions_from_forests(w, one):
    """Blocks and weight of the seven forests of the triangle with edge weights w[i, j]."""
    out = [([(0,), (1,), (2,)], one)]
    for i, j in EDGES:
        out.append(([(i, j), (3 - i - j,)], w[i, j]))
    for e, f in combinations(EDGES, 2):
        out.append(([(0, 1, 2)], w[e] * w[f]))
    return out


def check_formula():
    names = ["p%d%s" % (i, "abcd"[u]) for i, u in SPOKES] + ["n%d%s" % (i, "abcd"[u]) for i, u in SPOKES]
    ring = fmpz_mpoly_ctx.get(names + ["w01", "w02", "w12", "Eac", "Ead", "Ebc", "Ebd", "s0", "s1", "s2"], Ordering.lex)
    g = ring.gens()
    one, zero = ring.constant(1), ring.constant(0)
    p = {s: g[i] for i, s in enumerate(SPOKES)}
    n = {s: g[12 + i] for i, s in enumerate(SPOKES)}
    w = dict(zip(EDGES, g[24:27]))
    weight = {**w, **{(j, i): v for (i, j), v in w.items()}}
    bundle = dict(zip(CROSSING, g[27:31]))
    s = g[31:]  # s_i = 1 + p_ia + p_ib + p_ic + p_id, inserted at the end

    # left side: the table is the sum over the forests of the triangle of a product with one factor for each block
    table = [zero] * 15
    for blocks, c in partitions_from_forests(w, one):
        term = [c] + [zero] * 14
        for b in blocks:
            factor = [zero] * 15
            for ends in product((0, 1), repeat=4):
                marks = [u for u in range(4) if ends[u]]
                if len(marks) > 1:
                    value = one
                    for u in marks:
                        value = value * sum((p[i, u] for i in b), zero)
                    factor[FOUR.block(marks)] = value
            factor[0] = 1 + sum((s[i] - 1 for i in b), zero)
            term = FOUR.times(term, factor, zero)
        table = [x + y for x, y in zip(table, term)]
    left = gap_with_bundles(table, bundle, zero)

    # right side, a polynomial in n, s, w and E
    def cof(m):
        return {(0, 2): m[1, 3], (0, 3): -m[1, 2], (1, 2): -m[0, 3], (1, 3): m[0, 2]}

    def k(i, j, m):
        """x_i cof(m) y_j - x_j cof(m) y_i"""
        c = cof(m)
        return sum((c[u, v] * (n[i, u] * n[j, v] - n[j, u] * n[i, v]) for u, v in CROSSING), zero)

    det_e = bundle[0, 2] * bundle[1, 3] - bundle[0, 3] * bundle[1, 2]
    cof_e = cof(bundle)
    first = zero
    for blocks, c in partitions_from_forests(w, one):
        size = [1 + sum((s[i] - 1 for i in b), zero) for b in blocks]
        spoke = [{u: sum((n[i, u] for i in b), zero) for u in range(4)} for b in blocks]
        total = det_e
        for x in size:
            total = total * x
        for a, h in enumerate(spoke):
            others = one
            for b, x in enumerate(size):
                if b != a:
                    others = others * x
            total = total + others * sum((cof_e[u, v] * h[u] * h[v] for u, v in CROSSING), zero)
        for a, b in combinations(range(len(blocks)), 2):
            others = one
            for q, x in enumerate(size):
                if q not in (a, b):
                    others = others * x
            h, m = spoke[a], spoke[b]
            total = total + others * (h[0] * m[1] - m[0] * h[1]) * (h[2] * m[3] - m[2] * h[3])
        first = first + c * total
    right = first * first
    for i, j in EDGES:
        q = 3 - i - j
        own = {(u, v): n[q, u] * n[q, v] for u, v in CROSSING}
        size = s[q] + weight[i, q] + weight[j, q]
        root = size * k(i, j, bundle) + weight[j, q] * k(i, q, bundle) + weight[i, q] * k(q, j, bundle) + k(i, j, own)
        right = right + w[i, j] * root * root + weight[i, q] * weight[j, q] * k(i, j, bundle) * k(i, j, bundle)

    def insert(poly):
        """Replaces s_i by 1 + p_ia + p_ib + p_ic + p_id."""
        parts = {}
        for m, c in poly.to_dict().items():
            parts.setdefault(m[31:], {})[m[:31] + (0, 0, 0)] = c
        total = zero
        for powers, terms in parts.items():
            factor = one
            for i in range(3):
                for _ in range(powers[i]):
                    factor = factor * (1 + sum((p[i, u] for u in range(4)), zero))
            total = total + ring.from_dict(terms) * factor
        return total

    def mean(poly, second=1):
        """E n = p, E n^2 = p^2 + second * p, for each spoke independently."""
        out = {}
        for m, c in poly.to_dict().items():
            choices = []
            for e in m[12:24]:
                assert e <= 2
                choices.append([(0, 1)] if e == 0 else [(1, 1)] if e == 1 else [(2, 1), (1, second)])
            for pick in product(*choices):
                key = tuple(x for x, _ in pick) + (0,) * 12 + m[24:]
                f = c
                for _, y in pick:
                    f = f * y
                out[key] = out.get(key, 0) + f
        return ring.from_dict(out)

    def groups(poly):
        """The coefficients of the monomials in w and E."""
        out = {}
        for m, c in poly.to_dict().items():
            out.setdefault(m[24:31], {})[m[:24] + (0,) * 7 + m[31:]] = c
        return out

    def differences(second):
        a, b = groups(left), groups(mean(right, second))
        wrong = 0
        for key in set(a) | set(b):
            if insert(ring.from_dict(a.get(key, {}))) != insert(ring.from_dict(b.get(key, {}))):
                wrong += 1
        return wrong, len(set(a) | set(b))

    # the table above against the forests of the graph, one by one
    graph = [(4 + i, u, p[i, u]) for i, u in SPOKES] + [(4 + i, 4 + j, w[i, j]) for i, j in EDGES]
    assert [insert(x) for x in table] == forest_table(7, graph, one, zero), "table of the triangle"
    wrong, total = differences(1)
    assert wrong == 0, "triangle formula"
    print("  triangle formula: all %d coefficients in w and E are equal" % total, flush=True)
    wrong, total = differences(2)
    assert wrong > 0
    print("  control, noise of variance 2p: %d of %d wrong" % (wrong, total), flush=True)

    # the constant: sum over the squares of the products of determinants, at n = p
    def x_det(i, j):
        return p[i, 0] * p[j, 1] - p[j, 0] * p[i, 1]

    def y_det(i, j):
        return p[i, 2] * p[j, 3] - p[j, 2] * p[i, 3]
    total = zero
    for i, j in EDGES:
        q = 3 - i - j
        size = s[q] + weight[i, q] + weight[j, q]
        f = [size * d(i, j) + weight[j, q] * d(i, q) + weight[i, q] * d(q, j) for d in (x_det, y_det)]
        total = total + w[i, j] * f[0] * f[1] + weight[i, q] * weight[j, q] * x_det(i, j) * y_det(i, j)
    y = {e: table[FOUR.block(e)] for e in CROSSING}
    minus_sigma = y[0, 2] * y[1, 3] - y[0, 3] * y[1, 2] - table[0] * (table[FOUR.block((0, 2), (1, 3))] - table[FOUR.block((0, 3), (1, 2))])
    assert insert(total) == insert(minus_sigma), "constant of the triangle"
    assert insert(total) != insert(2 * minus_sigma)
    print("  constant - sigma y_0^2: equal")


def check_minors():
    ring = fmpz_mpoly_ctx.get(["P0", "P1", "P2", "w01", "w02", "w12"], Ordering.lex)
    g = ring.gens()
    one, zero = ring.constant(1), ring.constant(0)
    big = g[:3]
    w = dict(zip(EDGES, g[3:]))
    weight = {**w, **{(j, i): v for (i, j), v in w.items()}}
    s = [1 + x for x in big]
    form_l = [[zero] * 3 for _ in range(3)]
    for blocks, c in partitions_from_forests(w, one):
        for b in blocks:
            term = c
            for other in blocks:
                if other != b:
                    term = term * (1 + sum((big[i] for i in other), zero))
            for i in b:
                for j in b:
                    form_l[i][j] = form_l[i][j] + term

    def cross(a, b):
        return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]]
    unit = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    gram = [[zero] * 3 for _ in range(3)]
    for i, j in EDGES:
        q = 3 - i - j
        base = cross(unit[i], unit[j])
        root = [(s[q] + weight[i, q] + weight[j, q]) * a + weight[j, q] * b + weight[i, q] * c
                for a, b, c in zip(base, cross(unit[i], unit[q]), cross(unit[q], unit[j]))]
        for a in range(3):
            for b in range(3):
                gram[a][b] = gram[a][b] + w[i, j] * root[a] * root[b] + weight[i, q] * weight[j, q] * base[a] * base[b]

    order = [(0, 1), (0, 2), (1, 2), (0, 0), (1, 1), (2, 2)]

    def symmetric(e):
        m = [[0] * 3 for _ in range(3)]
        m[e[0]][e[1]] = m[e[1]][e[0]] = 1
        return m

    def cof_polar(a, b):
        """cof(a + b) - cof(a) - cof(b) for symmetric 3 x 3 matrices"""
        def c(m):
            return [cross(m[1], m[2]), cross(m[2], m[0]), cross(m[0], m[1])]
        both = c([[x + y for x, y in zip(r, t)] for r, t in zip(a, b)])
        return [[both[i][j] - c(a)[i][j] - c(b)[i][j] for j in range(3)] for i in range(3)]

    def entry(e, f):
        """twice the polar form of P0 P1 P2 {sum_j [(Lv)_jj^2 + (e_j x v_j).G(e_j x v_j)] / P_j - tr(G cof v)}"""
        a, b = symmetric(e), symmetric(f)
        total = zero
        for j in range(3):
            la = sum((form_l[j][q] * a[q][j] for q in range(3)), zero)
            lb = sum((form_l[j][q] * b[q][j] for q in range(3)), zero)
            ca, cb = cross(unit[j], a[j]), cross(unit[j], b[j])
            inner = sum((gram[q][r] * (ca[q] * cb[r]) for q in range(3) for r in range(3)), zero)
            total = total + 2 * big[(j + 1) % 3] * big[(j + 2) % 3] * (la * lb + inner)
        c = cof_polar(a, b)
        return total - big[0] * big[1] * big[2] * sum((gram[q][r] * c[q][r] for q in range(3) for r in range(3)), zero)

    matrix = [[entry(e, f) for f in order] for e in order]

    def minor(size):
        """Determinant of the first rows and columns, by expansion along rows with stored sub-determinants."""
        level = {(): one}
        for row in range(size):
            new = {}
            for columns, value in level.items():
                for c in range(size):
                    if c not in columns and matrix[row][c] != 0:
                        key = tuple(sorted(columns + (c,)))
                        sign = -1 if sum(1 for x in columns if x > c) % 2 else 1
                        new[key] = new.get(key, zero) + sign * value * matrix[row][c]
            level = new
        return level.get(tuple(range(size)), zero)

    counts = []
    for size in range(1, 7):
        coefficients = [int(c) for c in minor(size).coeffs()]
        assert coefficients and min(coefficients) > 0, "a leading minor has a coefficient that is not positive"
        counts.append(len(coefficients))
    print("  six leading minors, all coefficients positive; numbers of terms:", counts)
    matrix[0][0] = matrix[0][0] - 2 * w[0, 1] * w[0, 1] * w[0, 1]
    assert min(int(c) for c in minor(1).coeffs()) < 0
    print("  control, a changed entry: negative coefficients appear")


def main():
    check_formula()
    check_minors()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O: the checks are assert statements")
    main()
