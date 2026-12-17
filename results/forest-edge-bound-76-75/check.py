"""Checker for certificate.txt (Python standard library only).

Proves: the leaves listed in the certificate tile [1,3]x[0,1]x[0,1] in (u,a,b), and for every leaf the
polynomial P of equation (6) in the note is nonnegative at the 64 vertices in (a,b,i,j,eta,theta), for
all u in the leaf's interval and the leaf's parameters (m, Z, v, lambda). Since P is affine in each of
a, b, i, j, eta, theta (Section 8 of the note; checked symbolically by check_flint.py), this gives P >= 0
on the whole box, which is what the note needs.

Usage:  python3 check.py [certificate.txt]
Exit code 0 and the line "CERTIFICATE OK" on success; exit code 1 otherwise.
"""
import sys
from fractions import Fraction as Fr
from itertools import product
from math import comb

# ---------------------------------------------------------------------------
# Polynomials in u: lists of Fractions, index = power of u.
def padd(*ps):
    out = [Fr(0)] * max(len(p) for p in ps)
    for p in ps:
        for k, c in enumerate(p):
            out[k] += c
    return out

def pmul(*ps):
    out = [Fr(1)]
    for p in ps:
        new = [Fr(0)] * (len(out) + len(p) - 1)
        for i, x in enumerate(out):
            if x:
                for j, y in enumerate(p):
                    new[i + j] += x * y
        out = new
    return out

def c(x):            # constant polynomial
    return [Fr(x)]

U = [Fr(0), Fr(1)]   # the polynomial u

def lin(x, y):       # x + y*u
    return [Fr(x), Fr(y)]

# ---------------------------------------------------------------------------
# Equation (6) of the note, with denominators already cleared.
def T1(a, b, i, j, eta, th, m, Z, R):
    """u^2 P_i P_j F(xi, zeta, h, d, i), see Section 7 of the note."""
    d2 = pmul(lin(-1, 1), lin(-1, 1))                        # (u-1)^2
    Pi = padd(pmul(lin(1, 1), lin(1, 1)), pmul(c(-i), d2))  # (u+1)^2 - i (u-1)^2
    Pj = padd(pmul(lin(1, 1), lin(1, 1)), pmul(c(-j), d2))
    Dl = lin(1 - 3 * m, 1 - m)                                # Delta = u+1-m(u+3)
    ci = padd(lin(Fr(1, 2), Fr(1, 2)), pmul(c(-Z * i), d2))   # (u+1)/2 - Z i (u-1)^2
    ei = padd(c(Fr(1, 4)), pmul(c(-Z * Z * i), d2))           # 1/4 - Z^2 i (u-1)^2
    k = padd(pmul(c(2 * m), lin(1, 1), lin(1, 1)), pmul(c(-m * m), d2))  # 2m(u+1)^2 - m^2(u-1)^2
    qPj = padd(pmul(c(1 - 2 * m), Pj), pmul(c(4 * m * m * a), lin(-1, 1)))  # (1-2m)P_j + 4m^2(u-1)a
    s1 = pmul(U, padd(Pj, pmul(c(-4 * m * m * a), lin(3, 1))))             # u[P_j - 4m^2(u+3)a]
    s2 = pmul(c(eta * (1 - b)), qPj)
    s3 = pmul(U, ci, qPj)
    s4 = pmul(ei, padd(pmul(U, lin(1 - 8 * m, -1), Pj),
                       pmul(c(4 * m * th * (1 - a)), Dl, Pj),
                       pmul(c(4 * a), U, k)))
    U2 = pmul(U, U)
    return padd(pmul(U2, Pi, padd(s1, s2)),
                pmul(c(4 * b), U2, padd(s3, s4)),
                pmul(c(-R * (1 + m)), Dl, U2, Pi, Pj))

def T3(a, b, i, j, eta, th, v, R):
    """u^2 P_i P_j G(R), see Section 7 of the note."""
    d2 = pmul(lin(-1, 1), lin(-1, 1))
    Pi = padd(pmul(lin(1, 1), lin(1, 1)), pmul(c(-i), d2))
    Pj = padd(pmul(lin(1, 1), lin(1, 1)), pmul(c(-j), d2))
    w = lin(0, 2 * v - 16)                                    # u(2v-16)
    q5 = pmul(U, lin(3, 5))                                   # u(5u+3)
    uPjH0 = padd(pmul(Pj, padd(w, c(4 * th * (1 - a)))), pmul(c(4 * a), q5))
    uPiK0 = padd(pmul(Pi, padd(w, c(4 * eta * (1 - b)))), pmul(c(4 * b), q5))
    U2 = pmul(U, U)
    G0 = padd(pmul(c((v - 16) * R), U, Pi, Pj),
              pmul(c(24), U2, padd(pmul(c(a), Pi), pmul(c(b), Pj))),
              pmul(c(16), U, padd(pmul(c(th * (1 - a) * b), Pj), pmul(c(eta * (1 - b) * a), Pi))),
              pmul(c(8 * th * eta * (1 - a) * (1 - b)), Pi, Pj),
              pmul(c(32 * a * b), U2, lin(1, -1)))
    Vp = lin(0, 3 * v - 16)                                   # V' = (3u+1)v - 16u
    Vp[0] = Fr(v)
    return padd(pmul(uPjH0, uPiK0), pmul(c(-1), Vp, G0))

def bigP(a, b, i, j, eta, th, m, Z, v, lam, R):
    t1 = T1(a, b, i, j, eta, th, m, Z, R)
    t2 = T1(b, a, j, i, th, eta, m, Z, R)                     # the swapped orientation
    t3 = T3(a, b, i, j, eta, th, v, R)
    return pmul(c(-1), padd(t1, t2, pmul(c(lam), t3)))

# ---------------------------------------------------------------------------
# Nonnegativity on [l, h] by the Bernstein coefficients of degree 8 (P has degree <= 8 in u).
def bernstein_nonneg(p, l, h):
    # coefficients of q(s) = p(l + (h-l) s), s in [0, 1]
    q = [Fr(0)]
    for coef in reversed(p):                                  # Horner in the polynomial ring
        q = padd(pmul(q, lin(l, h - l)), c(coef))
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    n = len(q) - 1
    if n > 8:
        return False
    # Bernstein coefficient k of q in degree 8 is sum_t C(k,t)/C(8,t) q_t; all >= 0 implies q >= 0 on [0,1]
    return all(sum(Fr(comb(k, t), comb(8, t)) * q[t] for t in range(min(k, n) + 1)) >= 0 for k in range(9))

# ---------------------------------------------------------------------------
def require(cond, msg):
    if not cond:
        print('FAIL:', msg)
        sys.exit(1)

def main(path):
    data = [ln.split() for ln in open(path) if ln.strip() and not ln.startswith('#')]
    R = Fr(data[0][0])
    # Section 7 of the note covers u >= 3 only with a constant 78/77, so the target must be at least that.
    require(R >= Fr(78, 77), 'target below 78/77, the constant of the branch u >= 3')
    leaves = {}
    for row in data[1:]:
        require(len(row) == 5 and row[0] and set(row[0]) <= set('01'), 'bad row %s' % row)
        require(row[0] not in leaves, 'duplicate leaf ' + row[0])
        leaves[row[0]] = (Fr(int(row[1]), 100), Fr(int(row[2]), 100),
                          Fr(int(row[3]), 100), Fr(int(row[4]), 1000))
    used = set()
    count = [0, 0]

    def visit(path, box):
        if path in leaves:
            used.add(path)
            m, Z, v, lam = leaves[path]
            # admissible parameters (Section 6 of the note)
            require(0 <= m <= Fr(35, 100), 'm out of range at ' + path)
            require(Z >= 0 and lam >= 0, 'Z or lambda negative at ' + path)
            require(lam == 0 or 0 < v <= 2, 'v out of range at ' + path)
            (ul, uh), (al, ah), (bl, bh) = box
            for a, b, i, j, eta, th in product((al, ah), (bl, bh), *[(Fr(0), Fr(1))] * 4):
                if not bernstein_nonneg(bigP(a, b, i, j, eta, th, m, Z, v, lam, R), ul, uh):
                    print('FAIL at leaf', path, 'corner', (a, b, i, j, eta, th))
                    sys.exit(1)
                count[1] += 1
            count[0] += 1
            return
        if len(path) > 60:
            print('FAIL: the leaves do not cover the box near', path)
            sys.exit(1)
        k = len(path) % 3                                     # coordinate to halve: u, a, b, u, ...
        lo, hi = box[k]
        mid = (lo + hi) / 2
        for bit, half in (('0', (lo, mid)), ('1', (mid, hi))):
            visit(path + bit, box[:k] + (half,) + box[k + 1:])

    visit('', ((Fr(1), Fr(3)), (Fr(0), Fr(1)), (Fr(0), Fr(1))))
    if used != set(leaves):
        require(False, 'rows that are not leaves of the subdivision: %s' % sorted(set(leaves) - used))
    print('target R =', R)
    print('leaves', count[0], 'corner polynomials', count[1])
    print('CERTIFICATE OK')

if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else 'certificate.txt')
