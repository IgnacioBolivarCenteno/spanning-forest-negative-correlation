"""Second, independent checker for certificate.txt (needs python-flint).

Differences from check.py, on purpose:
  * the polynomial P of (5) is built from the uncleared definitions of Section 6 of the note
    (F, the swapped F, G), with symbolic m, Z, v, lambda, R, by exact multivariate division;
    the checker proves that the result is a polynomial, that it is affine in each of
    a, b, i, j, eta, theta, and that it equals the cleared formula (6) of the note;
  * the subdivision is checked as a prefix code (prefix-free, Kraft sum exactly 1);
  * nonnegativity on [l, h] is proved by factoring over Q and Sturm sequences,
    not by Bernstein coefficients.

Usage:  python3 check_flint.py [certificate.txt]
"""
import sys
from fractions import Fraction as Fr
from itertools import product
import flint

Q = flint.fmpq
names = ('u', 'a', 'b', 'i', 'j', 'eta', 'th', 'm', 'Z', 'v', 'lam', 'R')
ctx = flint.fmpq_mpoly_ctx.get(names, 'lex')
u, a, b, i, j, eta, th, m, Z, v, lam, R = ctx.gens()


def fail(msg):
    print('FAIL:', msg)
    sys.exit(1)

# ---------------------------------------------------------------------------
# Rational functions as (numerator, denominator) pairs of fmpq_mpoly.
def fr(n, d=None):
    return (n, d if d is not None else ctx.from_dict({(0,) * 12: 1}))

def add(*xs):
    n, d = xs[0]
    for n2, d2 in xs[1:]:
        n, d = n * d2 + n2 * d, d * d2
    return (n, d)

def mul(*xs):
    n, d = xs[0]
    for n2, d2 in xs[1:]:
        n, d = n * n2, d * d2
    return (n, d)

one = ctx.from_dict({(0,) * 12: 1})
Pi = (u + 1) ** 2 - i * (u - 1) ** 2
Pj = (u + 1) ** 2 - j * (u - 1) ** 2
Dl = u + 1 - m * (u + 3)
xi, zeta = fr(4 * a, Pj), fr(4 * b, Pi)          # 1/A and 1/B
hs, ds = fr(eta * (1 - b), u), fr(th * (1 - a), u)  # z/B and d/A


def F(xi, zeta, hs, ds, ii):
    """F(xi, zeta, h, d, i) of Section 6, as a rational function."""
    d2 = (u - 1) ** 2
    p = add(fr(1 - u - 8 * m), mul(fr(4 * m * Dl), ds), mul(xi, fr(2 * m * (u + 1) ** 2 - m ** 2 * d2)))
    q = add(fr(1 - 2 * m), mul(xi, fr(m ** 2 * (u - 1))))
    inner = add(fr(one), mul(fr(-m ** 2 * (u + 3)), xi),
                mul(q, add(hs, mul(zeta, fr((u + 1) * Q(1, 2) - Z * ii * d2)))),
                mul(p, zeta, fr(Q(1, 4) - Z ** 2 * ii * d2)))
    return add(mul(fr(u), inner), fr(-R * (1 + m) * Dl))


H0 = add(fr(2 * v - 16), mul(fr(4 * one), ds), mul(fr(5 * u + 3), xi))
K0 = add(fr(2 * v - 16), mul(fr(4 * one), hs), mul(fr(5 * u + 3), zeta))
G0 = add(fr((v - 16) * R, u), mul(fr(6 * one), add(xi, zeta)),
         mul(fr(4 * one), add(mul(ds, zeta), mul(hs, xi))), mul(fr(8 * one), ds, hs),
         mul(fr(2 - 2 * u), xi, zeta))
Vp = (3 * u + 1) * v - 16 * u
G = add(mul(H0, K0), mul(fr(-Vp), G0))
tot = add(F(xi, zeta, hs, ds, i), F(zeta, xi, ds, hs, j), mul(fr(lam), G))
num = -(u ** 2) * Pi * Pj * tot[0]
q, r = divmod(num, tot[1])
if not r.is_zero():
    fail('P is not a polynomial')
P = q
degs = P.degrees()
print('P built: %d terms, degree in u %d, degrees in a,b,i,j,eta,theta %s'
      % (len(P.coeffs()), degs[0], degs[1:7]))
if max(degs[1:7]) > 1:
    fail('P is not affine in each of a, b, i, j, eta, theta')

# Cleared formula (6) of the note, transcribed separately and compared exactly.
def T1(a, b, i, j, eta, th):
    Pi = (u + 1) ** 2 - i * (u - 1) ** 2
    Pj = (u + 1) ** 2 - j * (u - 1) ** 2
    ci = (u + 1) * Q(1, 2) - Z * i * (u - 1) ** 2
    ei = Q(1, 4) - Z ** 2 * i * (u - 1) ** 2
    k = 2 * m * (u + 1) ** 2 - m ** 2 * (u - 1) ** 2
    qP = (1 - 2 * m) * Pj + 4 * m ** 2 * (u - 1) * a
    return (u ** 2 * Pi * (u * (Pj - 4 * m ** 2 * (u + 3) * a) + eta * (1 - b) * qP)
            + 4 * b * u ** 2 * (u * ci * qP + ei * (u * (1 - u - 8 * m) * Pj + 4 * m * Dl * th * (1 - a) * Pj + 4 * u * k * a))
            - R * (1 + m) * Dl * u ** 2 * Pi * Pj)

uPjH0 = Pj * (u * (2 * v - 16) + 4 * th * (1 - a)) + 4 * u * (5 * u + 3) * a
uPiK0 = Pi * (u * (2 * v - 16) + 4 * eta * (1 - b)) + 4 * u * (5 * u + 3) * b
G06 = ((v - 16) * R * u * Pi * Pj + 24 * u ** 2 * (a * Pi + b * Pj)
       + 16 * u * (th * (1 - a) * b * Pj + eta * (1 - b) * a * Pi)
       + 8 * th * eta * (1 - a) * (1 - b) * Pi * Pj + 32 * (1 - u) * u ** 2 * a * b)
P6 = -(T1(a, b, i, j, eta, th) + T1(b, a, j, i, th, eta) + lam * (uPjH0 * uPiK0 - Vp * G06))
if not (P - P6).is_zero():
    fail('P differs from the cleared formula (6)')
print('P equals formula (6) of the note')

# ---------------------------------------------------------------------------
def nonneg_on(p, l, h):
    """Exact proof that the univariate fmpq_poly p is >= 0 on [l, h]."""
    if p.is_zero():
        return True
    content, factors = p.factor()
    for f, e in factors:
        if e % 2 == 0:
            continue                          # even multiplicity: no sign change
        if f.degree() == 1:                   # rational root
            root = -f[0] / f[1]
            if l < root < h:
                return False
            continue
        # irreducible of degree >= 2: no rational roots, so Sturm's theorem applies at l, h
        seq = [f, f.derivative()]
        while not seq[-1].is_zero() and seq[-1].degree() > 0:
            seq.append(-(seq[-2] % seq[-1]))
        seq = [s for s in seq if not s.is_zero()]

        def changes(x):
            vals = [s(x) for s in seq]
            vals = [w for w in vals if w != 0]
            return sum(1 for s1, s2 in zip(vals, vals[1:]) if (s1 > 0) != (s2 > 0))
        if changes(l) - changes(h) != 0:
            return False
    # no sign change inside (l, h): the sign is that of p at any non-root point
    for k in range(1, 50):
        x = l + (h - l) * Q(k, 50)
        val = p(x)
        if val != 0:
            return val > 0
    return False


def main(path):
    data = [ln.split() for ln in open(path) if ln.strip() and not ln.startswith('#')]
    Rv = Q(*[int(t) for t in data[0][0].split('/')]) if '/' in data[0][0] else Q(int(data[0][0]))
    if Rv < Q(78, 77):
        fail('target below 78/77, the constant of the branch u >= 3')
    rows = data[1:]
    paths = [r[0] for r in rows]
    if any(len(r) != 5 or not set(r[0]) <= set('01') or not r[0] for r in rows):
        fail('malformed row')
    if len(set(paths)) != len(paths):
        fail('duplicate path')
    pset = set(paths)
    if any(p[:k] in pset for p in paths for k in range(1, len(p))):
        fail('a path is a prefix of another (overlapping boxes)')
    if sum(Fr(1, 2 ** len(p)) for p in paths) != 1:
        fail('Kraft sum is not 1 (the boxes do not tile [1,3]x[0,1]^2)')
    corners = 0
    for r in rows:
        p = r[0]
        box = [[Q(1), Q(3)], [Q(0), Q(1)], [Q(0), Q(1)]]
        for depth, bit in enumerate(p):
            lo, hi = box[depth % 3]
            mid = (lo + hi) / 2
            box[depth % 3] = [lo, mid] if bit == '0' else [mid, hi]
        mv, Zv, vv, lv = Q(int(r[1]), 100), Q(int(r[2]), 100), Q(int(r[3]), 100), Q(int(r[4]), 1000)
        if not (0 <= mv <= Q(35, 100) and Zv >= 0 and lv >= 0 and (lv == 0 or 0 < vv <= 2)):
            fail('parameters out of range at ' + p)
        for av, bv, iv, jv, ev, tv in product(box[1], box[2], *[(Q(0), Q(1))] * 4):
            vals = [av, bv, iv, jv, ev, tv, mv, Zv, vv, lv, Rv]
            # substitute everything except u, then read off a univariate polynomial in u
            Pu = P.subs(dict(zip(names[1:], vals)))
            coeffs = [Q(0)] * (Pu.degrees()[0] + 1)
            for mon, cf in zip(Pu.monoms(), Pu.coeffs()):
                coeffs[mon[0]] += cf
            if not nonneg_on(flint.fmpq_poly(coeffs), box[0][0], box[0][1]):
                fail('negative value at leaf %s corner %s' % (p, (av, bv, iv, jv, ev, tv)))
            corners += 1
    print('target R =', Rv)
    print('leaves', len(rows), 'corner polynomials', corners)
    print('CERTIFICATE OK')


if __name__ == '__main__':
    main(sys.argv[1] if len(sys.argv) > 1 else 'certificate.txt')
