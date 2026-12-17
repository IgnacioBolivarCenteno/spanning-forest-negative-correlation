"""Symbolic verification (sympy) of the coefficient formulas (2), (3), (4) of the note.

The 15 partitions of the terminals {0,1,2,3} are generated here; each gets a symbolic weight,
the discrete partition has weight 1.  Then
    calR(S) = sum_pi W_pi det(I + B_pi^T S B_pi)
is expanded at the two shifts of Sections 3 and 4, and the results are compared with the
displayed formulas.  Usage: python3 identities.py   (about 1 minute)
"""
import sys
import sympy as sp


def set_partitions(s):
    if not s:
        yield []
        return
    first, rest = s[0], s[1:]
    for p in set_partitions(rest):
        for k in range(len(p)):
            yield p[:k] + [[first] + p[k]] + p[k + 1:]
        yield [[first]] + p


def key(p):
    return tuple(sorted(tuple(sorted(b)) for b in p))


parts = [key(p) for p in set_partitions([0, 1, 2, 3])]
assert len(parts) == 15
n, A, B, u, z, d, I, T, W5, X, Y, c02, c12, r0, m, L, al, t, v = sp.symbols(
    'n A B u z d I T W5 X Y c02 c12 r0 m L alpha t v')
# free weights; the others are eliminated in favour of n, A, B, u, r0
W = {key([[0, 1, 2], [3]]): I, key([[0, 2, 3], [1]]): T,
     key([[0, 1, 3], [2]]): B - u - z - I - X - Y, key([[1, 2, 3], [0]]): A - u - d - T - X - Y,
     key([[0, 1], [2, 3]]): W5, key([[0, 2], [1, 3]]): X, key([[0, 3], [1, 2]]): Y,
     key([[0, 1], [2], [3]]): z, key([[2, 3], [0], [1]]): d,
     key([[0, 2], [1], [3]]): c02, key([[0, 3], [1], [2]]): r0 - c02,
     key([[1, 2], [0], [3]]): c12, key([[1, 3], [0], [2]]): u - 1 - r0 - c12,
     key([[0], [1], [2], [3]]): sp.Integer(1)}
W[key([[0, 1, 2, 3]])] = n - sum(W.values())


def sep(p, x, y):
    return not any(x in blk and y in blk for blk in p)


def both(p):          # e = 01 can be added, and after the merge f = 23 can be added
    lab = {x: k for k, blk in enumerate(p) for x in blk}
    if lab[0] == lab[1]:
        return False
    merged = {x: (lab[0] if lab[x] == lab[1] else lab[x]) for x in range(4)}
    return merged[2] != merged[3]


assert sp.expand(sum(W[p] for p in parts if sep(p, 0, 1)) - A) == 0
assert sp.expand(sum(W[p] for p in parts if sep(p, 2, 3)) - B) == 0
assert sp.expand(sum(W[p] for p in parts if both(p)) - u) == 0
print('A, B, u: definitions consistent')


def calR(S):
    tot = 0
    for p in parts:
        Bm = sp.zeros(4, len(p))
        for k, blk in enumerate(p):
            for x in blk:
                Bm[x, k] = 1
        tot += W[p] * (sp.eye(len(p)) + Bm.T * S * Bm).det()
    return sp.expand(tot)


h = sp.Matrix([1, -1, 0, 0])
k = sp.Matrix([0, 0, 1, -1])
s_, t_ = sp.symbols('s_ t_')


def coefficients(S):
    P = sp.Poly(calR(S + s_ * h * h.T + t_ * k * k.T), s_, t_)
    return [P.coeff_monomial(mon) for mon in (1, s_, t_, s_ * t_)]


def split_affine(e, var):
    e = sp.expand(e)
    e0 = e.subs(var, 0)
    e1 = sp.expand((e - e0) / var)
    assert sp.expand(e - e0 - e1 * var) == 0
    return e0, e1


# Section 3: S = diag(-x,-y,0,0) + tau V V^T, tau = m/(1+mL), coefficients times (1+mL)
x, y = sp.symbols('x y')
Lx = x + y - 2
V = sp.Matrix([-x, -y, 1, 1])
cs = []
for co in coefficients(sp.diag(-x, -y, 0, 0) + t * V * V.T):
    e0, e1 = split_affine(co, t)
    cs.append(sp.expand(e0 * (1 + m * Lx) + e1 * m))
J = x * y
Phi = (u + 1) * J - (u - r0) * x - (1 + r0) * y - z * (Lx + 2)
claimed = [A * J - n * (Lx + 1 + m * Lx) + m * (B * Lx - Phi),
           -A * Lx + m * (4 * d + (u + 1) * Lx + u + 3),
           -B * Lx + (1 - 2 * m) * Phi + m * (u - 1) * J,
           -(u + 1) * Lx + u - 1 + m * ((u + 3) * Lx + 8)]
ok2 = all(sp.expand(p - q) == 0 for p, q in zip(cs, claimed))
print('(2):', ok2)

# (3): the L^2 coefficient after x = alpha(L+2), y = (1-alpha)(L+2)
RD = sp.Poly(sp.expand((cs[1] * cs[2] - cs[0] * cs[3]).subs({x: al * (L + 2), y: (1 - al) * (L + 2)})), L)
Dl = u + 1 - m * (u + 3)
Qc = (1 - 2 * m) * A + m ** 2 * (u - 1)
P0 = (1 - u - 8 * m) * A + 4 * d * m * Dl + 2 * m * (u + 1) ** 2 - m ** 2 * (u - 1) ** 2
gap3 = (B * (A - m ** 2 * (u + 3)) + Qc * (z + (u - r0) * al + (1 + r0) * (1 - al))
        + P0 * al * (1 - al) - n * (1 + m) * Dl)
ok3 = RD.degree() == 2 and sp.expand(RD.coeff_monomial(L ** 2) - gap3) == 0
print('(3): degree in L =', RD.degree(), '; L^2 coefficient equals RHS - LHS of (3):', ok3)

# Section 4: S = t 11^T with t = -1/v, coefficients times v
one = sp.Matrix([1, 1, 1, 1])
cs4 = []
for co in coefficients(t * one * one.T):
    e0, e1 = split_affine(co, t)
    cs4.append(sp.expand(v * e0 - e1))
claimed4 = [(v - 16) * n + 6 * (A + B) + 4 * (d + z) + 8 * W5 - 4 * (X + Y) + 2 - 2 * u,
            (2 * v - 16) * A + 4 * d + 5 * u + 3,
            (2 * v - 16) * B + 4 * z + 5 * u + 3,
            (3 * u + 1) * v - 16 * u]
ok4 = all(sp.expand(p - q) == 0 for p, q in zip(cs4, claimed4))
print('(4):', ok4)
sys.exit(0 if ok2 and ok3 and ok4 else 1)
