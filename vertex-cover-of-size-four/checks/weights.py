"""Computer part 3 (Lemma 7.2): the polynomial D of a triple of outside vertices, the two identities, (7.1), and Remark 7.5.

D is built from its definition (6.5). x[i] = weight of c a_i, y[z] = weight of d z, W[i][z] = weight of a_i z.
Controls: without the cubes, or without the 18 squares, the identity for the derivative fails.
Letters: the index z of a vertex z_1, z_2, z_3 is j in the note, and the row sums s of W are r there.
"""
from itertools import combinations, permutations

import flint

NAMES = ["x1", "x2", "x3", "y1", "y2", "y3"] + ["w%d%d" % (i, z) for i in (1, 2, 3) for z in (1, 2, 3)]
CTX = flint.fmpz_mpoly_ctx.get(NAMES, "lex")
GEN = CTX.gens()
X, Y, W = GEN[:3], GEN[3:6], [GEN[6:9], GEN[9:12], GEN[12:15]]


def quotient(p, q):
    r, rest = divmod(p, q)
    assert rest == 0
    return r


def build_D():
    """Returns the three parts: matchings, squares, cubes. D = matchings + squares + 4 cubes."""
    orders = list(permutations(range(3)))
    p = {}
    for i in orders:
        for z in orders:
            p[i, z] = (X[i[0]] * W[i[0]][z[0]] * W[i[1]][z[0]] * W[i[1]][z[1]] * W[i[2]][z[1]] * W[i[2]][z[2]] * Y[z[2]])
    zero = 0 * GEN[0]
    matchings = zero
    for m in orders:                                  # S = the three edges a_i z_{m(i)}
        s = zero
        for i in orders:
            for j in orders:
                relative = tuple(j.index(v) for v in i)
                e = 1 if relative in ((0, 1, 2), (2, 1, 0)) else -1
                s += e * p[i, tuple(m[v] for v in i)] * p[j, tuple(m[v] for v in j)]
        matchings += quotient(s, W[0][m[0]] * W[1][m[1]] * W[2][m[2]])
    squares = zero
    for a, b in combinations(range(3), 2):            # S = {a z, z b, k v}: the segment a z b and the edge k v
        k = 3 - a - b
        for z, v in permutations(range(3), 2):
            t = 3 - z - v
            edges = {(a, z), (b, z), (k, v)}
            form = zero
            for (i, q), weight in p.items():
                steps = [(i[0], q[0], 1), (i[1], q[0], -1), (i[1], q[1], 1), (i[2], q[1], -1), (i[2], q[2], 1)]
                place = {(r, s): (n, direction) for n, (r, s, direction) in enumerate(steps)}
                if not edges <= set(place):
                    continue
                chi = 1 if place[a, z][0] < place[b, z][0] else -1        # direction of the segment
                chi *= place[k, v][1]                                      # direction of the single edge
                chi *= 1 if place[a, z][0] < place[k, v][0] else -1        # order of the two components
                form += chi * weight
            squares += quotient(form * form, W[a][z] * W[b][z] * W[k][v])
    cubes = zero
    for i in range(3):                                # missing edges: c a_i, d z_t, and a matching of the rest
        for t in range(3):
            rows, columns = [r for r in range(3) if r != i], [z for z in range(3) if z != t]
            for order in (columns, columns[::-1]):
                missing = set(zip(rows, order))
                q = X[rows[0]] * X[rows[1]] * Y[columns[0]] * Y[columns[1]]
                for r in range(3):
                    for z in range(3):
                        if (r, z) not in missing:
                            q = q * W[r][z]
                cubes += q
    return matchings, squares, cubes


def first_identity(D):
    """Lemma 7.2(b): eta^2 s_a s_b dD/dx_e (x = s) = 2 sum_{z,v} om_az om_bv (H_bv H_ez s_a - H_az H_ev s_b)^2, s = row sums of W."""
    s, eta = [sum(row) for row in W], sum(Y)
    H = [[Y[z] * s[i] - W[i][z] * eta for z in range(3)] for i in range(3)]
    om = [[W[i][(z + 1) % 3] * W[i][(z + 2) % 3] for z in range(3)] for i in range(3)]
    for e in range(3):
        a, b = [i for i in range(3) if i != e]
        left = D.derivative(NAMES[e]).compose(*s, *GEN[3:], ctx=CTX) * eta**2 * s[a] * s[b]
        right = 2 * sum(om[a][z] * om[b][v] * (H[b][v] * H[e][z] * s[a] - H[a][z] * H[e][v] * s[b])**2
                        for z in range(3) for v in range(3))
        if left != right:
            return False
    return True


def three_terms(b, c, y):
    """Phi_1, Phi_2, Phi_3 (here A) and Omega (here total) of Remark 7.5, for numbers or polynomials. J, K are the vectors p, q there."""
    A = []
    for k in range(3):
        i, j = (k + 1) % 3, (k + 2) % 3
        A.append(b[k] * c[k] * ((b[i] - c[i]) * y[j] - (b[j] - c[j]) * y[i])**2
                 + (b[i] * c[j] + b[j] * c[i]) * (b[k] - c[k])**2 * y[k]**2
                 + b[k] * c[j] * (c[k] * y[i] - b[i] * y[k])**2 + b[i] * c[k] * (b[k] * y[j] - c[j] * y[k])**2
                 + b[j] * c[k] * (b[k] * y[i] - c[i] * y[k])**2 + b[k] * c[i] * (c[k] * y[j] - b[j] * y[k])**2)
    J = [y[(k + 1) % 3] * b[(k + 2) % 3] - y[(k + 2) % 3] * b[(k + 1) % 3] for k in range(3)]
    K = [y[(k + 1) % 3] * c[(k + 2) % 3] - y[(k + 2) % 3] * c[(k + 1) % 3] for k in range(3)]
    total = sum(c) * sum(b[i] * J[i]**2 for i in range(3)) + sum(b) * sum(c[i] * K[i]**2 for i in range(3))
    for i, j in permutations(range(3), 2):
        k = 3 - i - j
        e = 1 if (j - i) % 3 == 1 else -1
        v = b[k] - c[k]
        total += b[i] * c[j] * (sum(y)**2 * v**2 - 2 * e * sum(y) * v * (J[i] + K[j]))
    return A, total


def reduced(D):
    """D at x = (0, 1, 1)."""
    return D.compose(0 * GEN[0], 0 * GEN[0] + 1, 0 * GEN[0] + 1, *GEN[3:], ctx=CTX)


def main():
    matchings, squares, cubes = build_D()
    D = matchings + squares + 4 * cubes
    assert len(D) == 486 and D.total_degree() == 11 and len(cubes) == 18
    for order in permutations(range(3)):
        assert D.compose(*[X[i] for i in order], *Y, *[w for i in order for w in W[i]], ctx=CTX) == D
        assert D.compose(*X, *[Y[z] for z in order], *[W[i][z] for i in range(3) for z in order], ctx=CTX) == D
    assert first_identity(D)
    assert not first_identity(matchings + squares) and not first_identity(matchings + 4 * cubes)
    print("  D: 486 terms, degree 11; the derivative identity holds; both controls fail")
    zero, one = 0 * GEN[0], 0 * GEN[0] + 1
    scaled = D.compose(zero, one, one, *Y, *W[0], *[X[2] * w for w in W[1]], *[X[1] * w for w in W[2]], ctx=CTX)
    assert D.compose(zero, *GEN[1:], ctx=CTX) * X[1] * X[2] == scaled
    a = W[0]
    A, w = three_terms(W[1], W[2], Y)
    assert reduced(D) == sum(a) * (A[0] * a[1] * a[2] + A[1] * a[0] * a[2] + A[2] * a[0] * a[1]) - a[0] * a[1] * a[2] * w
    A, w = three_terms([2, 2, 2], [1, 1, 1], [1, 1, 1])
    assert A == [12, 12, 12] and w == 108
    print("  D(0, x2, x3) reduces to x2 = x3 = 1; form with Phi_1, Phi_2, Phi_3, Omega; equality at b = 2y, c = y, y = (1, 1, 1)")
    return D


if __name__ == "__main__":
    main()
