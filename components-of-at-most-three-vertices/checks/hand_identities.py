"""Double check, not part of the proof: statements that the note derives by hand, tested at random rational points.

Every comparison is exact, except for the Hermitian determinant. Each block ends with a control in which one ingredient is changed and the test must fail.
"""
import random
from fractions import Fraction as Q

from tables import DISCRETE, PAIRS, PARTITIONS, add_edge, coefficients, graph_table, isolate_first, phi

random.seed(20261222)
rnd = lambda: Q(random.randint(-9, 9), random.randint(1, 5))
pos = lambda: Q(random.randint(1, 9), random.randint(1, 5))


def mm(*Ms):
    out = Ms[0]
    for M in Ms[1:]:
        out = [[sum(out[i][k] * M[k][j] for k in range(len(M))) for j in range(len(M[0]))] for i in range(len(out))]
    return out


def add(*Ms):
    return [[sum(M[i][j] for M in Ms) for j in range(len(Ms[0][0]))] for i in range(len(Ms[0]))]


def scale(c, M):
    return [[c * x for x in row] for row in M]


def tr(M):
    return [list(r) for r in zip(*M)]


def trace(M):
    return sum(M[i][i] for i in range(len(M)))


def eye(n):
    return [[Q(int(i == j)) for j in range(n)] for i in range(n)]


def outer(x, y):
    return [[a * b for b in y] for a in x]


def cross(v):
    return [[Q(0), -v[2], v[1]], [v[2], Q(0), -v[0]], [-v[1], v[0], Q(0)]]


def cof(M):
    c = lambda i: ((i + 1) % 3, (i + 2) % 3)
    return [[M[c(i)[0]][c(j)[0]] * M[c(i)[1]][c(j)[1]] - M[c(i)[0]][c(j)[1]] * M[c(i)[1]][c(j)[0]] for j in range(3)]
            for i in range(3)]


def det(M):
    C = cof(M)
    return sum(M[0][j] * C[0][j] for j in range(3))


def dot(X, Y):
    return sum(x * y for p, q in zip(X, Y) for x, y in zip(p, q))


def wedge(x, y):
    return add(outer(x, y), scale(-1, outer(y, x)))


def block(X, i):
    out = [[Q(0)] * 6 for _ in range(6)]
    for a in range(3):
        for b in range(3):
            out[3 * i + a][3 * i + b] = X[a][b]
    return out


def merge(flip=1):
    """Gram matrix and trilinear form of the merged triple."""
    l = [Q(3, 5), Q(5, 13), Q(8, 17)]
    k = [Q(4, 5), Q(12, 13), Q(15, 17)]
    j = [rnd() for _ in range(3)]
    L = [[[x[p] if p == q else Q(0) for q in range(3)] for p in range(3)] for x in (l, k)]
    E = L[0] + L[1]
    m = [sum(E[r][c] * j[c] for c in range(3)) for r in range(6)]
    g = add(eye(6), outer(m, m))
    z = [[[rnd() for _ in range(3)] for _ in range(3)] for _ in range(2)]
    V = [[rnd() for _ in range(3)] for _ in range(3)]
    P = [add(block(cross(z[0][r]), 0), block(cross(z[1][r]), 1), mm(E, cross(V[r]), tr(E))) for r in range(3)]
    ip = lambda S, T: -trace(mm(S, g, T, g)) / 2
    H = cof(add(eye(3), outer(j, j)))
    al = 1 + sum(x * x for x in j)
    w = [[L[i][p][p] * j[p] for p in range(3)] for i in range(2)]
    Hi = [cof(add(eye(3), outer(x, x))) for x in w]
    ali = [1 + sum(x * x for x in y) for y in w]
    C = [cof(x) for x in L]
    zz = add(mm(z[0], C[0]), mm(z[1], C[1]))
    gram = add(*[mm(z[i], Hi[i], tr(z[i])) for i in range(2)], mm(V, H, tr(V)), mm(zz, H, tr(V)), mm(V, H, tr(zz)))
    first = all(ip(P[r], P[s]) == gram[r][s] for r in range(3) for s in range(3))
    y = scale(-1, add(mm(cof(z[0]), C[0]), mm(cof(z[1]), C[1])))
    a = ali[0] * det(z[0]) + ali[1] * det(z[1])
    scalar = a + al * (det(V) + dot(zz, cof(V))) + dot(add(mm(cof(zz), outer(j, j)), scale(-flip, mm(y, H))), V)
    return first and scalar == -trace(mm(P[0], g, P[1], g, P[2], g))


def projections(flip=1):
    """Lemma 4.4(b), and (d) for free a_i, y_i: V_i = V H C_i H_i^-1, sc(V) = tau(P) + sum of sc_i(V_i) - tau_i(P)."""
    L = [diagonal(x) for x in ([Q(3, 5), Q(5, 13), Q(8, 17)], [Q(4, 5), Q(12, 13), Q(15, 17)])]
    j = [rnd() for _ in range(3)]
    E = L[0] + L[1]
    m = [sum(E[r][c] * j[c] for c in range(3)) for r in range(6)]
    g = add(eye(6), outer(m, m))
    square = lambda: [[rnd() for _ in range(3)] for _ in range(3)]
    z, y, a, V = [square(), square()], [square(), square()], [rnd(), rnd()], square()
    w = [[L[i][p][p] * j[p] for p in range(3)] for i in range(2)]
    C = [cof(x) for x in L]

    def scalar(a, y, z, w, V):
        al, H = 1 + sum(x * x for x in w), cof(add(eye(3), outer(w, w)))
        return a + al * (det(V) + dot(z, cof(V))) + dot(add(mm(cof(z), outer(w, w)), scale(-1, mm(y, H))), V)

    H = cof(add(eye(3), outer(j, j)))
    al = [1 + sum(x * x for x in v) for v in w]
    inverse = [scale(1 / al[i], add(eye(3), outer(w[i], w[i]))) for i in range(2)]
    Vi = [scale(flip, mm(V, H, C[i], inverse[i])) for i in range(2)]
    P = [add(block(cross(z[0][r]), 0), block(cross(z[1][r]), 1), mm(E, cross(V[r]), tr(E))) for r in range(3)]
    ip = lambda S, T: -trace(mm(S, g, T, g)) / 2
    local = [add(z[i], Vi[i]) for i in range(2)]
    rest = [add(P[r], *[scale(-1, block(cross(local[i][r]), i)) for i in range(2)]) for r in range(3)]
    orthogonal = all(ip(x, block(cross(e), i)) == 0 for x in rest for e in eye(3) for i in range(2))
    total = scalar(sum(a), add(mm(y[0], C[0]), mm(y[1], C[1])), add(mm(z[0], C[0]), mm(z[1], C[1])), j, V)
    tau = -trace(mm(P[0], g, P[1], g, P[2], g))
    formula = tau + sum(scalar(a[i], y[i], z[i], w[i], Vi[i]) - al[i] * det(local[i]) for i in range(2))
    return orthogonal and total == formula


def diagonal(x):
    return [[x[p] if p == q else Q(0) for q in range(3)] for p in range(3)]


def solve(M, v):
    """Solution of M x = v for an invertible matrix M."""
    n, A = len(M), [list(row) + [c] for row, c in zip(M, v)]
    for c in range(n):
        k = next(i for i in range(c, n) if A[i][c] != 0)
        A[c], A[k] = A[k], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        A = [A[c] if i == c else [x - A[i][c] * y for x, y in zip(A[i], A[c])] for i in range(n)]
    return [row[n] for row in A]


def margin(g, basis, c1, c2, signs):
    """|c1 ^ c2|^2 - |omega_s(c1, c2, .)|^2 on the span of the basis; its first six elements span the two local spaces."""
    ip = lambda S, T: -trace(mm(S, g, T, g)) / 2
    bracket = lambda S, T: add(mm(S, g, T), scale(-1, mm(T, g, S)))

    def local(c, i):
        part = basis[3 * i:3 * i + 3]
        x = solve([[ip(p, q) for q in part] for p in part], [ip(p, c) for p in part])
        return add(*[scale(u, p) for u, p in zip(x, part)])

    form = bracket(c1, c2)
    pieces = [(signs[i] - 1, bracket(local(c1, i), local(c2, i)), i) for i in range(2)]
    v = [ip(form, b) + sum(k * ip(t, local(b, i)) for k, t, i in pieces) for b in basis]
    norm = sum(x * y for x, y in zip(v, solve([[ip(p, q) for q in basis] for p in basis], v)))
    return ip(c1, c1) * ip(c2, c2) - ip(c1, c2) ** 2 - norm


SIGNS = [(1, 1), (-1, 1), (1, -1), (-1, -1)]
LOCAL = [block(cross(e), i) for i in range(2) for e in eye(3)]


def orthogonal_planes(turn=1):
    """Lemma 4.9 for g = I and a random map: equality for two elements of the graph part and signs (1, 1), else the inequality."""
    graph = eye(3) + [[rnd() for _ in range(3)] for _ in range(3)]
    if det(graph[3:]) == 0:
        return orthogonal_planes(turn)
    basis = LOCAL + [mm(graph, cross(e), tr(graph)) for e in eye(3)]
    size = random.choice([Q(1, 20), Q(1, 2), Q(3)])
    flat = [add(*[scale(rnd(), b) for b in basis[6:]]) for _ in range(2)]
    if margin(eye(6), basis, *flat, (1, 1)) != 0:
        return False
    own = [[[size * rnd() for _ in range(3)] for _ in range(2)] for _ in range(2)]
    c = [add(flat[k], *[block(cross(own[k][i]), i) for i in range(2)]) for k in range(2)]
    coord = lambda S, i: [S[3 * i + 2][3 * i + 1], S[3 * i][3 * i + 2], S[3 * i + 1][3 * i]]
    tensor = lambda S, T: add(outer(coord(S, 0), coord(T, 1)), scale(-1, outer(coord(T, 0), coord(S, 1))))
    if turn == -1:
        c = flat
    gap = add(tensor(*c), scale(-turn, tensor(*flat)))
    return all(margin(eye(6), basis, *c, s) >= dot(gap, gap) for s in SIGNS)


def comass(everything=0):
    """(4.18) and Proposition 4.5: |omega_s(c1, c2, .)| <= |c1 ^ c2| on S. It fails on the space of all skew matrices."""
    E = diagonal([Q(3, 5), Q(5, 13), Q(8, 17)]) + diagonal([Q(4, 5), Q(12, 13), Q(15, 17)])
    j = [rnd() / (100 if everything else 3) for _ in range(3)]
    m = [sum(E[r][c] * j[c] for c in range(3)) for r in range(6)]
    g, I = add(eye(6), outer(m, m)), eye(6)
    if everything:
        basis = LOCAL + [wedge(I[p], I[q]) for p in range(3) for q in range(3, 6)]
        c = [add(wedge(I[0], I[3]), wedge(I[1], I[4])), add(wedge(I[0], I[1]), scale(-1, wedge(I[3], I[4])))]
        return margin(g, basis, *c, (1, 1)) >= 0
    basis = LOCAL + [mm(E, cross(e), tr(E)) for e in eye(3)]
    size = random.choice([Q(1, 20), Q(1), Q(5)])
    c = [add(*[scale(rnd() * (size if k < 6 else 1), b) for k, b in enumerate(basis)]) for _ in range(2)]
    return all(margin(g, basis, *c, s) >= 0 for s in SIGNS)


def minors(flip=1):
    """Lemma 3.2: the coefficients of w12 w13 w23 times w0i, i in I, are 4 D0^5 times the principal minors of B."""
    t = {p: rnd() for p in PARTITIONS}
    t[DISCRETE] = pos()
    d0 = t[DISCRETE]
    a = {(i, j): add_edge({DISCRETE: 1}, i, j, 1) for i, j in PAIRS}
    a = {e: t[next(p for p in one if p != DISCRETE)] / d0 for e, one in a.items()}
    rest = {p: x / d0 for p, x in t.items()}
    for (i, j), x in a.items():
        rest = add_edge(rest, i, j, -x)
    single = [rest[p] for p in ((0, 1, 1, 1), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))]
    f = [rest[p] for p in ((0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0))]
    B = [[Q(0)] * 3 for _ in range(3)]
    for i in range(3):
        u, v = (i + 1) % 3, (i + 2) % 3
        B[i][i] = a[0, i + 1] - single[u + 1] - single[v + 1] - f[u] - f[v]
        B[u][v] = B[v][u] = single[i + 1] + flip * f[i]
    value = coefficients(t)
    for mask in range(8):
        inside = [i for i in range(3) if mask >> i & 1]
        M = [[B[p][q] if p in inside and q in inside else Q(int(p == q)) for q in range(3)] for p in range(3)]
        # The coefficient without w0i, i in the set, is the minor of B on that set.
        pairs = [(1, 2), (1, 3), (2, 3)] + [(0, i + 1) for i in range(3) if i not in inside]
        if value[sum(1 << PAIRS.index(e) for e in pairs)] != 4 * d0 ** 5 * det(M):
            return False
    return True


def passing(flip=1):
    """The decomposition of [c1, c2] in the model with g(a, b) = c."""
    c, s = Q(3, 5), Q(4, 5)
    I = eye(6)
    g = [row[:] for row in I]
    g[0][1] = g[1][0] = c
    lin = lambda cs, vs: [sum(x * v[i] for x, v in zip(cs, vs)) for i in range(6)]
    a, b = I[0], I[1]
    e = [lin([rnd(), rnd()], I[2:4]) for _ in range(2)]
    f = [lin([rnd(), rnd()], I[4:6]) for _ in range(2)]
    p = [rnd(), rnd()]
    U, V = lin([-c / s, 1 / s], [a, b]), lin([1 / s, -c / s], [a, b])
    K = scale(1 / s, wedge(a, b))
    bracket = lambda S, T: add(mm(S, g, T), scale(-1, mm(T, g, S)))
    Z = [add(wedge(U, e[i]), wedge(V, f[i]), scale(p[i], K)) for i in range(2)]
    E = add(wedge(e[0], f[1]), scale(-1, wedge(e[1], f[0])))
    ip = lambda x, y: sum(p_ * q_ for p_, q_ in zip(x, y))
    x, x1 = [lin([rnd(), rnd()], I[2:4]) for _ in range(2)]     # local parts a^x + xi eps, b^y + eta phi_
    y, y1 = [lin([rnd(), rnd()], I[4:6]) for _ in range(2)]
    xi, xi1, eta, eta1 = [rnd() for _ in range(4)]
    eps, phi_ = wedge(I[2], I[3]), wedge(I[4], I[5])
    c1 = add(wedge(a, x), scale(xi, eps), wedge(b, y), scale(eta, phi_), Z[0])
    c2 = add(wedge(a, x1), scale(xi1, eps), wedge(b, y1), scale(eta1, phi_), Z[1])
    O = add(wedge(x, y1), scale(-1, wedge(x1, y)))
    local = add(scale(-1, wedge(x, x1)), scale(-1, wedge(y, y1)), scale(-1, wedge(e[0], e[1])), scale(-1, wedge(f[0], f[1])),
                wedge(a, lin([p[0], -p[1]], [e[1], e[0]])), wedge(b, lin([p[1], -p[0]], [f[0], f[1]])))
    R1 = add(scale(-1, wedge(x, f[1])), scale(-1, wedge(y, e[1])), wedge(x1, f[0]), wedge(y1, e[0]))
    R2 = add(scale(-ip(x, e[1]) + ip(x1, e[0]) + ip(y, f[1]) - ip(y1, f[0]), K),
             wedge(U, lin([p[1], -p[0]], [x, x1])), wedge(V, lin([-p[1], p[0]], [y, y1])))
    turn = lambda v, k: lin([-v[k + 1], v[k]], [I[k], I[k + 1]])      # quarter turn of a transverse plane
    R2 = add(R2, wedge(U, lin([-xi, xi1], [turn(e[1], 2), turn(e[0], 2)])), wedge(V, lin([-eta, eta1], [turn(f[1], 4), turn(f[0], 4)])))
    local = add(local, wedge(a, lin([xi1, -xi], [turn(x, 2), turn(x1, 2)])), wedge(b, lin([eta1, -eta], [turn(y, 4), turn(y1, 4)])))
    return bracket(c1, c2) == add(local, scale(flip * c, add(E, scale(-1, O))), scale(s, R1), R2)


def isolation(flip=0):
    t = {p: rnd() for p in PARTITIONS}
    a, b = pos(), pos()
    e = isolate_first(t)
    mixed = {p: a * e.get(p, 0) + b * (t[p] - e.get(p, 0)) for p in PARTITIONS}
    return phi(mixed) == a ** (2 + flip) * b ** 3 * phi(t)


def interpolate(xs, ys):
    """Coefficients of the polynomial through the points."""
    n = len(xs)
    table = list(ys)
    for k in range(1, n):
        for i in range(n - 1, k - 1, -1):
            table[i] = (table[i] - table[i - 1]) / (xs[i] - xs[i - k])
    poly = [Q(0)]
    for k in range(n - 1, -1, -1):
        shifted = [Q(0)] + poly
        poly = [u - xs[k] * v for u, v in zip(shifted, poly + [Q(0)])]
        poly[0] += table[k]
    return poly


def two_rows(break_it=0):
    """Free labels 0, 1 attached to inner vertices 4, 5, 6 with weights r/2 + x v and r/2 - x v: even, degree at most 6."""
    r = [pos() for _ in range(3)]
    v = [rnd() for _ in range(3)]
    inner = [(i, j, pos()) for i in range(2, 7) for j in range(i + 1, 7)]
    if break_it:
        inner.append((0, 2, Q(1)))
    xs = [Q(i) for i in range(-5, 6)]
    ys = []
    for x in xs:
        spokes = [(0, 4 + i, r[i] / 2 + x * v[i]) for i in range(3)] + [(1, 4 + i, r[i] / 2 - x * v[i]) for i in range(3)]
        ys.append(phi(graph_table(7, spokes + inner, [4, 5, 6])))
    poly = interpolate(xs, ys)
    return all(poly[k] == 0 for k in (1, 3, 5, 7, 8, 9, 10))


def two_hubs(break_it=0):
    """Phi = t (alpha d1 d2 + t (beta d1 + gamma d2 + delta t)) on two hubs with fixed totals."""
    U = [pos(), pos()]
    inner = [(i, j, pos()) for i in range(2, 6) for j in range(i + 1, 6)]
    rows, values = [], []
    for _ in range(9):
        x = [rnd(), rnd()]
        d = [x[i] * (1 - x[i]) / (1 + U[i]) for i in range(2)]
        t = d[0] + d[1] + (1 + break_it) * (x[0] - x[1]) ** 2
        rows.append([t * d[0] * d[1], t * t * d[0], t * t * d[1], t ** 3])
        spokes = [(0, 4 + i, U[i] * x[i]) for i in range(2)] + [(1, 4 + i, U[i] * (1 - x[i])) for i in range(2)]
        values.append(phi(graph_table(6, spokes + inner, [4, 5])))
    return consistent(rows, values)


def corner(shift=0):
    """The coefficient of s^3 in Phi(T(s xi)) is Phi of the convex combination of the tables S_1, S_2 with the weights xi_i U_i."""
    U = [pos(), pos()]
    c = Q(random.randint(1, 6), 7)
    share = [c, 1 - c]
    inner = [(i, j, pos()) for i in range(2, 6) for j in range(i + 1, 6)]
    xs, ys = [Q(i) for i in range(-5, 6)], []
    for s in xs:
        spokes = [(0, 4 + i, s * share[i]) for i in range(2)] + [(1, 4 + i, U[i] - s * share[i]) for i in range(2)]
        ys.append(phi(graph_table(6, spokes + inner, [4, 5])))
    poly = interpolate(xs, ys)
    S = [place_first_at(4 + i, inner + [(1, 4 + l, U[l] + shift) for l in range(2)]) for i in range(2)]
    mixed = {p: sum(share[i] * S[i].get(p, 0) for i in range(2)) for p in PARTITIONS}
    return poly[:3] == [0, 0, 0] and poly[3] == phi(mixed)


def three_hubs(break_it=0):
    """Phi = f(t) + d1 q1(t) + d2 q2(t) + d3 q3(t) on three hubs: 28 coefficients fitted to 34 values."""
    U = [pos() for _ in range(3)]
    inner = [(i, j, Q(random.randint(1, 4))) for i in range(2, 7) for j in range(i + 1, 7)]
    rows, values = [], []
    for _ in range(34):
        x = [rnd() for _ in range(3)]
        d = [x[i] * (1 - x[i]) / (1 + U[i]) for i in range(3)]
        t = [d[i] + (x[i] - x[i - 1]) * (x[i] - x[i - 2]) for i in range(3)]
        quad = [t[i] * t[j] for i in range(3) for j in range(i, 3)]
        cube = [t[i] * t[j] * t[k] for i in range(3) for j in range(i, 3) for k in range(j, 3)]
        rows.append((cube + [d[i] * q for i in range(3) for q in quad])[break_it:])
        spokes = [(0, 4 + i, U[i] * x[i]) for i in range(3)] + [(1, 4 + i, U[i] * (1 - x[i])) for i in range(3)]
        values.append(phi(graph_table(7, spokes + inner, [4, 5, 6])))
    return consistent(rows, values)


def curve(flip=1):
    """The curve of the cube theorem: t = (Pi / 4 Theta) tau and d_i = (Pi / 4 Theta)(tau_i + 1 / y_i)."""
    V = [1 + pos() for _ in range(3)]
    tau = [rnd() + Q(i, 7) for i in range(3)]
    m = [V[i] * tau[i] for i in range(3)]
    y0 = rnd() + Q(1, 11)
    y1 = (-(sum(V) - 1) - y0 * (m[0] - m[2])) / (m[1] - m[2])          # sum y = 0, sum m y = 1 - sum V
    y = [y0, y1, -y0 - y1]
    P = [V[i] + m[i] * y[i] for i in range(3)]
    sigma = [y[i - 2] * P[i - 1] - y[i - 1] * P[i - 2] for i in range(3)]
    alpha = [flip * (sum(sigma) - 2 * sigma[i]) / 2 if i else (sum(sigma) - 2 * sigma[i]) / 2 for i in range(3)]
    theta = alpha[0] ** 2 + y[1] * y[2] * P[0]
    lam = y[0] * y[1] * y[2] / (4 * theta)
    ok = True
    for i in range(3):                                                    # x_i = 1/2 + alpha_i / (2 sqrt(theta))
        d = (1 - alpha[i] ** 2 / theta) / 4 / V[i]
        t = d + (alpha[i] - alpha[i - 2]) * (alpha[i] - alpha[i - 1]) / (4 * theta)
        ok = ok and t == lam * tau[i] and d == lam * (tau[i] + 1 / y[i])
    return ok


def edge_removal(shift=0):
    """The convex combination of the edge removal lemma, with hubs 4, 5 and rational theta."""
    rest = [(i, j, pos()) for i in range(1, 6) for j in range(i + 1, 6) if (i, j) != (4, 5)]
    si, sj, theta = pos(), pos(), 1 + pos()
    S1 = 1 + si + sj
    e = si * sj / S1
    ui, uj = si / S1 / theta, sj / S1 / theta
    S = 1 / (1 - ui - uj)
    r = e - S * ui * uj
    graph = lambda spokes, w: graph_table(6, [(0, i, x) for i, x in spokes] + rest + [(4, 5, w)], [4, 5])
    full, less = graph([(4, S * ui), (5, S * uj)], r), graph([(4, si), (5, sj)], 0)
    Qi, Qj = [place_first_at(h, rest + [(4, 5, e)]) for h in (4, 5)]
    Q0 = isolate_first(Qi)
    k = 1 - 1 / theta
    c = k * (1 + 1 / theta - ui - uj)
    return r > 0 and Q0 == isolate_first(Qj) and all(
        full.get(p, 0) / S == less.get(p, 0) / S1 / theta ** (2 + shift) + k * (ui * Qi.get(p, 0) + uj * Qj.get(p, 0)) + c * Q0.get(p, 0)
        for p in PARTITIONS)


def place_first_at(hub, edges):
    """The graph with label 0 placed at the given hub."""
    moved = [(0 if i == hub else i, 0 if j == hub else j, w) for i, j, w in edges]
    return graph_table(6, [(min(i, j), max(i, j), w) for i, j, w in moved], [4, 5])


def hermitian(flip=1):
    """det of the Hermitian matrix at terminal 0 equals g * Omega / 4, and the matrix is positive definite (floating point)."""
    edges = [(i, j, pos()) for i in range(7) for j in range(i + 1, 7)]
    t = graph_table(7, edges, [4, 5, 6])
    total = float(sum(t.values()))
    conn = lambda *v: float(sum(x for p, x in t.items() if len({p[i] for i in v}) == 1)) / total
    F = [float(t[p]) / total for p in ((0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0))]
    p, x = [conn(2, 3), conn(1, 3), conn(1, 2)], [conn(0, 1), conn(0, 2), conn(0, 3)]
    W, Hh = conn(0, 1, 2, 3), [conn(1, 2, 3), conn(0, 2, 3), conn(0, 1, 3), conn(0, 1, 2)]
    u = [p[i] * x[i] for i in range(3)]
    ell = [u[i] - W - 2 * F[i] + sum(F) for i in range(3)]
    C = [-(sum(u) - u[i] - ell[i]) / 2 for i in range(3)]
    m = p[0] * p[1] * p[2]
    h = Hh[0] / m ** .5
    B = [Hh[i + 1] * m ** .5 / p[i] for i in range(3)]
    g = (1 - h * h) ** .5
    z = [C[i] + flip * complex(h, g) * B[i] for i in range(3)]
    d23, d31, d12 = complex(g, h) * z[0], z[1], z[2]
    a, b, c = [g * w for w in u]
    det3 = a * b * c - a * abs(d23) ** 2 - b * abs(d31) ** 2 - c * abs(d12) ** 2 + 2 * (d12 * d23 * d31).real
    omega = float(phi(t) / sum(t.values()) ** 5)
    return abs(det3 - g * omega / 4) < 1e-9 * a * b * c and a * b > abs(d12) ** 2 and det3 > 0


def consistent(rows, values):
    M = [row + [v] for row, v in zip(rows, values)]
    rank = 0
    for c in range(len(rows[0])):
        piv = next((i for i in range(rank, len(M)) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        M = [r if i == rank else [x - r[c] / M[rank][c] * y for x, y in zip(r, M[rank])] for i, r in enumerate(M)]
        rank += 1
    return all(r[-1] == 0 for r in M[rank:])


def main():
    for name, test, control, runs in (("minors of B", minors, dict(flip=-1), 10), ("merged triple", merge, dict(flip=-1), 8),
                                      ("merged triple, projections and free a_i, y_i", projections, dict(flip=-1), 8),
                                      ("orthogonal planes", orthogonal_planes, dict(turn=-1), 5), ("comass on S", comass, dict(everything=1), 5), ("bracket at g(a, b) = c", passing, dict(flip=-1), 8),
                                      ("isolation", isolation, dict(flip=1), 20), ("two rows", two_rows, dict(break_it=1), 5),
                                      ("two hubs", two_hubs, dict(break_it=1), 5),
                                      ("corner of the two-hub square", corner, dict(shift=1), 5),
                                      ("three hubs", three_hubs, dict(break_it=1), 2), ("curve of the cube theorem", curve, dict(flip=-1), 20),
                                      ("edge removal", edge_removal, dict(shift=-1), 10),
                                      ("Hermitian determinant (floating point)", hermitian, dict(flip=-1), 20)):
        assert all(test() for _ in range(runs)), name
        assert not test(**control), name
        print("  %s: %d tests hold; the control fails, as it must" % (name, runs))


if __name__ == "__main__":
    main()
