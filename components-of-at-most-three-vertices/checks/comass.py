"""Computer step 3 (comass inequality): determinants of three 6 x 6 Hermitian matrices, for four sign pairs.

For t in (0, inf)^3 and a unit vector n put M = I - i H and, with G = [diag(a) | diag(b)], N1 = G^t n n^t G,
N2 = G^t (I - n n^t + i [n]) G. After the congruence by S = diag(1/m, 1/l) every entry is a polynomial in t and n over
d1 d2 d3 or t1 t2 t3, where d_i is the sum of the other two t's. The program proves, modulo n1^2 + n2^2 + n3^2 = 1,
with p = t1 t2 t3, q = d1 d2 d3 and m = det S M S:

    signs (+,+):  det(M - N1) = 0,   det(M - N2) = 0,   det(M - N1 - N2) = 0
    one flip:     det S(M - N1)S = 4 * form * square^2 / (p q),   det(M - N1 - N2) = 0
    two flips:    det S(M - N1)S = 4 (p / q) m,                   det S(M - N1 - N2)S = 16 (p / q)^2 m

and m is not the zero polynomial. The forms and squares are written out in the function main; they are positive.
Control: with [n] replaced by -[n] in N2 the determinants for the signs (+,+) do not vanish.
"""
import flint

CTX = flint.fmpz_mpoly_ctx.get(("t1", "t2", "t3", "n1", "n2", "n3"), "lex")
GENS = CTX.gens()
T, N = GENS[:3], GENS[3:]
ZERO = CTX.from_dict({})
ONE = ZERO + 1
D = [T[1] + T[2], T[0] + T[2], T[0] + T[1]]
P = T[0] * T[1] * T[2]
Q = D[0] * D[1] * D[2]


class Gauss:
    """A polynomial with Gaussian-integer coefficients."""

    def __init__(self, re, im=ZERO):
        self.re, self.im = re, im

    def __add__(self, o):
        return Gauss(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return Gauss(self.re - o.re, self.im - o.im)

    def __mul__(self, o):
        return Gauss(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def is_zero(self):
        return self.re == 0 and self.im == 0


def det(M):
    """Laplace expansion, one row at a time, over subsets of columns."""
    size = len(M)
    level = {0: Gauss(ONE)}
    for row in range(size):
        new = {}
        for used, value in level.items():
            for c in range(size):
                if used >> c & 1 or M[row][c].is_zero():
                    continue
                term = value * M[row][c]
                key = used | 1 << c
                old = new.get(key, Gauss(ZERO))
                new[key] = old - term if bin(used >> c).count("1") % 2 else old + term
        level = new
    return level.get((1 << size) - 1, Gauss(ZERO))


def reduce_sphere(p):
    """Normal form modulo n3^2 = 1 - n1^2 - n2^2."""
    parts = {}
    for e, c in p.to_dict().items():
        half, odd = divmod(e[5], 2)
        parts.setdefault(half, {})[e[:5] + (odd,)] = c
    s = 1 - N[0] ** 2 - N[1] ** 2
    return sum((CTX.from_dict(d) * s ** h for h, d in parts.items()), ZERO)


def cross(v):
    return [[ZERO, -v[2], v[1]], [v[2], ZERO, -v[0]], [-v[1], v[0], ZERO]]


def bordered(s1, s2, first, second, orient=1):
    """p^3 q^3 det S(M - first * N1 - second * N2)S, with first, second in {0, 1}.

    Rows 1-3 are multiplied by p. The rank-one or rank-two term is moved to a border: for a 3 x 3 matrix C,
    det(M - G^t C G) = det [[M, G^t], [C G, I]], and G S = [diag(d) | diag(t d)] / sqrt(q)."""
    N1 = cross([T[1] * T[2] * N[0], T[0] * T[2] * N[1], T[0] * T[1] * N[2]])
    N0 = cross(N)
    N2 = cross([T[i] * N[i] for i in range(3)])
    M = [[Gauss(ZERO)] * 9 for _ in range(9)]
    G = [[ZERO] * 6 for _ in range(3)]
    for i in range(3):
        G[i][i], G[i][3 + i] = D[i], T[i] * D[i]
        for j in range(3):
            same = i == j
            M[i][j] = Gauss(T[i] * D[i] if same else ZERO, -s1 * N1[i][j])
            M[i][3 + j] = Gauss(ZERO, P * N0[i][j])
            M[3 + i][j] = Gauss(ZERO, N0[i][j])
            M[3 + i][3 + j] = Gauss(D[i] if same else ZERO, -s2 * N2[i][j])
    for i in range(3):
        for j in range(3):
            nn = N[i] * N[j]
            C = Gauss(first * nn, ZERO)
            if second:
                C = C + Gauss((ONE if i == j else ZERO) - nn, orient * N0[i][j])
            for col in (j, 3 + j):
                M[6 + i][col] = C * Gauss(G[j][col])
            M[6 + i][6 + j] = Gauss(Q if i == j else ZERO)
        for row in range(6):
            M[row][6 + i] = Gauss((P if row < 3 else ONE) * G[i][row])
    value = det(M)
    assert reduce_sphere(value.im) == 0
    return reduce_sphere(value.re)


def main():
    r = [x * x for x in N]
    t1, t2, t3 = T
    form = {(-1, 1): (t1 * t2) ** 2 * (1 - r[2]) + (t1 * t3) ** 2 * (1 - r[1]) + (t2 * t3) ** 2 * (1 - r[0])
            + 2 * P * (t1 * r[0] + t2 * r[1] + t3 * r[2]),
            (1, -1): t1 ** 2 * (1 - r[0]) + t2 ** 2 * (1 - r[1]) + t3 ** 2 * (1 - r[2])
            + 2 * (t1 * t2 * r[2] + t1 * t3 * r[1] + t2 * t3 * r[0])}
    square = {(-1, 1): t1 * (1 - r[0]) + t2 * (1 - r[1]) + t3 * (1 - r[2]),
              (1, -1): t2 * t3 * (1 - r[0]) + t1 * t3 * (1 - r[1]) + t1 * t2 * (1 - r[2])}
    for s in ((1, 1), (-1, 1), (1, -1), (-1, -1)):
        m, one, two = bordered(*s, 0, 0), bordered(*s, 1, 0), bordered(*s, 1, 1)
        assert m != 0
        if s == (1, 1):
            other = bordered(*s, 0, 1)
            ok = one == 0 and other == 0 and two == 0
            wrong = bordered(*s, 1, 1, orient=-1)
        elif s == (-1, -1):
            ok = reduce_sphere(Q * one - 4 * P * m) == 0 and reduce_sphere(Q * Q * two - 16 * P * P * m) == 0
        else:
            ok = one == reduce_sphere(4 * Q * Q * P ** 2 * form[s] * square[s] ** 2) and two == 0
        assert ok, s
        print("  signs", s, ": identities hold")
    assert wrong != 0
    print("  control ([n] replaced by -[n]): the determinant does not vanish, as it must")


if __name__ == "__main__":
    main()
