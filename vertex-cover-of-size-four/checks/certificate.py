"""Computer part 4 (Proposition 7.4): D((0, 1, 1), y; a, b, c) >= 0 for nonnegative y, a, b, c, the rows a, b, c of W.

The polynomial is taken from weights.py, so nothing is typed twice. Letters: al, be, ka are alpha, beta, gamma in the note, and the
index z is j there. Steps, as in the note:
  1. a_z = y_z al_z, b_z = y_z be_z, c_z = y_z ka_z; the factor (y1 y2 y3)^2 is removed; 12 symmetries.
  2. be = be' + t, ka = ka' + t gives P0 + t P1 + t^2 P2; then ka'_3 = 0.
  3. In each of 12 cases, given by comparisons v_i >= v_j, the substitution v_i -> v_i + v_j turns P_k into a sum of
     blocks m^T U^T X U m. The file certificate.json.gz contains m (exponents of square roots), U (integers), X (rationals).
Checked in exact arithmetic: the cases cover everything, every X is positive definite, and every sum of blocks equals the polynomial.
Variables of the cases, numbered from 0: al1 al2 al3 y1 y2 y3 be1 be2 be3 ka1 ka2.
"""
import gzip
import json
import os
from fractions import Fraction
from itertools import permutations

import flint

import weights

NAMES = ["al1", "al2", "al3", "y1", "y2", "y3", "be1", "be2", "be3", "ka1", "ka2", "ka3", "t"]
CTX = flint.fmpq_mpoly_ctx.get(NAMES, "lex")
GEN = CTX.gens()
MIRROR = {0: 1, 1: 0, 2: 2, 3: 4, 4: 3, 5: 5, 6: 7, 7: 6, 8: 8, 9: 10, 10: 9}


def polynomials(D):
    """P0, P1, P2 at ka3 = 0."""
    al, y, be, ka, t = GEN[:3], GEN[3:6], GEN[6:9], GEN[9:12], GEN[12]
    # evaluate D(0, 1, 1; ...) term by term at the new variables
    values = [0 * t, 0 * t + 1, 0 * t + 1, *y] + [p * q for column in (al, be, ka) for p, q in zip(column, y)]
    source = flint.fmpq_mpoly_ctx.get(weights.NAMES, "lex")
    lifted = source.from_dict({m: flint.fmpq(int(c)) for m, c in D.to_dict().items()})
    dense, rest = divmod(lifted.compose(*values, ctx=CTX), (y[0] * y[1] * y[2])**2)
    assert rest == 0 and len(dense) == 231
    for s in permutations(range(3)):
        for first, second in ((be, ka), (ka, be)):
            image = [v[i] for v in (al, y, first, second) for i in s] + [t]
            assert dense.compose(*image, ctx=CTX) == dense
    shifted = dense.compose(*al, *y, *[v + t for v in be], *[v + t for v in ka], t, ctx=CTX)
    parts = {}
    for m, c in shifted.to_dict().items():
        if m[11] == 0:
            parts.setdefault(m[12], {})[m[:12] + (0,)] = c
    assert {m[12] for m in shifted.to_dict()} == {0, 1, 2}
    result = [CTX.from_dict(parts[k]) for k in range(3)]
    image = [GEN[MIRROR[i]] for i in range(11)] + list(GEN[11:])
    assert all(p.compose(*image, ctx=CTX) == p for p in result)          # exchange of the indices 1 and 2
    return result


def complete(cases, prefix):
    """Do the cases that start with this prefix form a complete binary tree of comparisons?"""
    below = [c for c in cases if c[:len(prefix)] == prefix]
    if below == [prefix]:
        return True
    following = {c[len(prefix)] for c in below if len(c) > len(prefix)}
    if prefix in below or len(following) != 2:
        return False
    (i, j), other = sorted(following)
    return other == (j, i) and all(complete(cases, prefix + (q,)) for q in following)


def cover(certificate):
    cases = {k: [tuple(map(tuple, c["path"])) for c in certificate if c["part"] == k] for k in range(3)}
    be1, be2, be3 = 6, 7, 8
    first, second = ((be3, be1),), ((be1, be3), (be2, be3), (0, 1))
    return (complete(cases[2], ()) and complete(cases[1], ()) and complete(cases[0], first) and complete(cases[0], second)
            and all(c[:1] == first or c[:3] == second for c in cases[0]))


def block_sum(blocks):
    """The polynomial sum of m^T U^T X U m; also checks that each X is positive definite (positive pivots)."""
    total, squares = {}, 0
    for block in blocks:
        m, U, lower = block["m"], block["U"], block["X"]
        n = len(U)
        X = [[Fraction(lower[max(i, j)][min(i, j)]) for j in range(n)] for i in range(n)]
        G = [[sum(U[i][p] * X[i][j] * U[j][q] for i in range(n) for j in range(n) if U[i][p] and U[j][q])
              for q in range(len(m))] for p in range(len(m))]
        for i in range(n):
            if X[i][i] <= 0:
                return None, 0
            for j in range(i + 1, n):
                f = X[j][i] / X[i][i]
                X[j] = [x - f * z for x, z in zip(X[j], X[i])]
        squares += n
        for p, mp in enumerate(m):
            for q, mq in enumerate(m):
                if G[p][q]:
                    assert min(mp) >= 0 and all((e + f) % 2 == 0 for e, f in zip(mp, mq))
                    key = tuple((e + f) // 2 for e, f in zip(mp, mq)) + (0, 0)
                    total[key] = total.get(key, 0) + G[p][q]
    return CTX.from_dict({k: flint.fmpq(v.numerator, v.denominator) for k, v in total.items() if v}), squares


def verify(P, certificate):
    blocks = squares = 0
    for case in certificate:
        p = P[case["part"]]
        for i, j in case["path"]:
            image = list(GEN)
            image[i] = GEN[i] + GEN[j]
            p = p.compose(*image, ctx=CTX)
        total, n = block_sum(case["blocks"])
        if total is None or total != p:
            return None
        blocks, squares = blocks + len(case["blocks"]), squares + n
    return blocks, squares


def main():
    matchings, squares, cubes = weights.build_D()
    P = polynomials(matchings + squares + 4 * cubes)
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "certificate.json.gz")
    with gzip.open(path, "rt") as handle:
        certificate = json.load(handle)
    assert len(certificate) == 12 and cover(certificate)
    assert verify(P, certificate) == (1078, 2167)
    print("  12 cases cover everything; 12 identities, 1078 positive definite blocks, 2167 squares")
    # controls: a case removed; a changed matrix; an indefinite matrix; a polynomial with one changed coefficient
    assert not any(cover(certificate[:i] + certificate[i + 1:]) for i in range(1, 12))
    first = certificate[:1]
    keep = first[0]["blocks"][0]["X"][0][0]
    first[0]["blocks"][0]["X"][0][0] = str(Fraction(keep) + Fraction(1, 1000))
    assert verify(P, first) is None
    first[0]["blocks"][0]["X"][0][0] = "-1"
    assert verify(P, first) is None
    first[0]["blocks"][0]["X"][0][0] = keep
    assert verify(P, first) is not None
    wrong = list(P)
    wrong[2] = P[2] + GEN[0] * GEN[1] * GEN[2] * GEN[3]
    assert verify(wrong, first) is None
    print("  controls fail: a case removed, a changed or indefinite matrix, a changed coefficient")


if __name__ == "__main__":
    main()
