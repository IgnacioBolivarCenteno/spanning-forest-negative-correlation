"""Computer step 2: the normal form of Phi, a polynomial identity in 13 variables.

The table with discrete weight 1 and reduced coordinates a_e, t_x, f_k, W is expressed through the entries of the
matrices A, B, D, Y: with omega = (W - f1 - f2 - f3)/2 the variables are A_ii, B_ii, b_k = t_k + f_k, g_k = omega + f_k,
a = omega - t0. The 14th coordinate omega is set to 0, which loses nothing: moving omega with the other 13 fixed adds a
multiple of J, and Phi(T + s J) = Phi(T) by step 1. The program proves

    (det B)^4 * bracket = (det B)^3 * F with F a polynomial, of degree 1 in each A_ii and B_ii,        and    Phi = 4 F.

Second identity: both sides have degree at most 1 in each a_e (step 1 for Phi), so it is enough to compare them at the 64
points a_e in {0, 1}, with the 7 other variables free.
Control: with one sign changed in the matrix D the result differs from Phi.
"""
from itertools import product

import flint

from tables import DISCRETE, PAIRS, add_edge, scaled_omega

NAMES = ["A1", "A2", "A3", "B1", "B2", "B3", "b1", "b2", "b3", "g1", "g2", "g3", "a"]
CTX = flint.fmpq_mpoly_ctx.get(tuple(NAMES), "lex")
V = dict(zip(NAMES, CTX.gens()))
ZERO = CTX.from_dict({})
ONE = ZERO + 1


def mul(X, Y):
    return [[sum((X[i][k] * Y[k][j] for k in range(3)), ZERO) for j in range(3)] for i in range(3)]


def lin(x, X, y, Y):
    return [[x * X[i][j] + y * Y[i][j] for j in range(3)] for i in range(3)]


def tr(X):
    return [list(r) for r in zip(*X)]


def dot(X, Y):
    return sum((X[i][j] * Y[i][j] for i in range(3) for j in range(3)), ZERO)


def cof(M):
    c = lambda i: ((i + 1) % 3, (i + 2) % 3)
    return [[M[c(i)[0]][c(j)[0]] * M[c(i)[1]][c(j)[1]] - M[c(i)[0]][c(j)[1]] * M[c(i)[1]][c(j)[0]] for j in range(3)]
            for i in range(3)]


def det(M):
    return sum((M[0][j] * cof(M)[0][j] for j in range(3)), ZERO)


def frame(flip=1):
    """The matrices A, B, D, Y and the number a of the note (pivot 0), in the 13 variables."""
    b = [V["b1"], V["b2"], V["b3"]]
    g = [V["g1"], V["g2"], V["g3"]]
    off = lambda i, j: 3 - i - j
    A = [[V["A%d" % (i + 1)] if i == j else V["a"] - g[off(i, j)] for j in range(3)] for i in range(3)]
    B = [[V["B%d" % (i + 1)] if i == j else b[off(i, j)] for j in range(3)] for i in range(3)]
    D = [[g[j] - flip * b[i] if i == j else g[j] for j in range(3)] for i in range(3)]
    Y = [[-g[i] if i == j else ZERO for j in range(3)] for i in range(3)]
    return A, B, D, Y, V["a"]


def reduced_coordinates():
    """t_x, f_k, W at omega = 0, and the differences a_e - A_ii, a_e - B_ii."""
    f = [V["g1"], V["g2"], V["g3"]]
    t0 = -V["a"]
    t = [V["b%d" % (k + 1)] - f[k] for k in range(3)]
    x = {}
    for i in range(3):
        p, q = (i + 1) % 3, (i + 2) % 3
        x[0, i + 1] = t[p] + t[q] + f[p] + f[q]
        x[min(p, q) + 1, max(p, q) + 1] = t0 + t[i] + f[p] + f[q]
    return x, [t0] + t, f, f[0] + f[1] + f[2]


def cleared_right_side(A, B, D, Y, a):
    """(det B)^4 * [det U - <U, R H R^t> + 2 alpha det R - h^2], written without square roots:
    U1 = det B * U,  Q = (det B)^2 * R H R^t,  h1 = det B * h."""
    delta = det(B)
    ones = [[ONE] * 3 for _ in range(3)]
    unit = [[ONE if i == j else ZERO for j in range(3)] for i in range(3)]
    alpha = 1 + dot(B, ones)
    B1 = mul(B, ones)
    N = lin(alpha, B, -ONE, mul(B1, B))
    cD, aB = cof(D), cof(B)
    U1 = lin(delta, A, -ONE, mul(mul(D, N), tr(D)))
    X = mul(mul(cD, lin(alpha, unit, -ONE, tr(B1))), Y)
    Q = lin(ONE, mul(mul(cD, lin(alpha, aB, -delta, ones)), tr(cD)), delta, lin(ONE, lin(ONE, X, ONE, tr(X)), ONE, mul(mul(Y, N), Y)))
    M = lin(ONE, mul(lin(alpha, unit, -ONE, B1), tr(cD)), ONE, mul(N, Y))
    h1 = a * delta + dot(D, tr(M)) - alpha * det(D)
    detR = det(lin(ONE, mul(cD, aB), delta, Y))
    return delta, delta * det(U1) - delta * dot(U1, Q) + 2 * alpha * detR - delta * delta * h1 * h1


def table_at(point):
    """The table with a_e = point[e]."""
    x, t, f, W = reduced_coordinates()
    table = {DISCRETE: ONE, (0, 0, 0, 0): W, (0, 1, 1, 1): t[0], (0, 1, 0, 0): t[1], (0, 0, 1, 0): t[2],
             (0, 0, 0, 1): t[3], (0, 0, 1, 1): f[0], (0, 1, 0, 1): f[1], (0, 1, 1, 0): f[2]}
    for (i, j), value in zip(PAIRS, point):
        if value:
            table = add_edge(table, i, j, value * ONE)
    return table


def main():
    delta, right = cleared_right_side(*frame())
    F, rest = divmod(right, delta ** 3)
    assert rest == 0
    print("  (det B)^3 divides the cleared bracket (%d terms); the quotient F has %d terms" % (len(right), len(F)))
    del right, rest
    assert [max(m[i] for m in F.monoms()) for i in range(6)] == [1] * 6
    print("  F has degree 1 in each diagonal entry of A and B")
    shift = reduced_coordinates()[0]
    images = list(CTX.gens())
    for point in product((0, 1), repeat=6):
        a = dict(zip(PAIRS, point))
        for i in range(3):
            p, q = sorted(((i + 1) % 3, (i + 2) % 3))
            images[i] = a[p + 1, q + 1] - shift[p + 1, q + 1]
            images[3 + i] = a[0, i + 1] - shift[0, i + 1]
        total, sextic = scaled_omega(table_at(point))
        assert sextic == 4 * total * F.compose(*images, ctx=CTX)
    print("  Phi = 4 F at the 64 points a in {0, 1}^6, as polynomials in the other 7 variables")
    delta, wrong = cleared_right_side(*frame(flip=-1))
    assert divmod(wrong, delta ** 3)[0].compose(*images, ctx=CTX) * 4 * total != sextic
    print("  control (sign of t_i + f_i changed in D): the result is not Phi, as it must be")


if __name__ == "__main__":
    main()
