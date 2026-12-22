"""Computer step 1: Phi is a polynomial of degree 5 in the 15 entries, and adding a terminal edge changes it affinely.

Adding an edge of weight w on the pair e replaces T by T + w * M_e T with M_e linear and M_e^2 = 0. Hence
Phi(T (+) w e) = sum_k w^k d_e^k Phi / k!, where d_e is the derivation of the polynomial ring of the 15 entries that
sends the variable T(pi) to the entry (M_e T)(pi). The program proves, for free entries,

    total divides total^6 * Omega,    d_e d_e Phi = 0 for the six pairs e,    d_01 d_02 d_03 d_12 d_13 d_23 Phi = 4 T(0|1|2|3)^5,
    Phi has derivative 0 in the direction J, and Phi is unchanged by the 24 permutations of the labels,
    Phi(U + t V + t^2 S) = O(t^4) if U is supported on the partitions with 0 ~ 1, and V is antisymmetric and S symmetric
    under the exchange of 0 and 1.

Control: the derivation with one term of M_01 dropped does not satisfy d d Phi = 0.
"""
from itertools import permutations

import flint

from tables import DISCRETE, PAIRS, PARTITIONS, add_edge, canon, scaled_omega

CTX = flint.fmpq_mpoly_ctx.get(tuple("T" + "".join(map(str, p)) for p in PARTITIONS), "lex")
FREE = dict(zip(PARTITIONS, CTX.gens()))
# J: +1 on the four partitions with one triple, -1 on the three splits into two pairs, -1 on the full partition.
J = {(0, 1, 1, 1): 1, (0, 1, 0, 0): 1, (0, 0, 1, 0): 1, (0, 0, 0, 1): 1,
     (0, 0, 1, 1): -1, (0, 1, 0, 1): -1, (0, 1, 1, 0): -1, (0, 0, 0, 0): -1}


def phi_polynomial():
    total, sextic = scaled_omega(FREE)
    quotient, rest = divmod(sextic, total)
    assert rest == 0
    return quotient


def derive(poly, image):
    out = CTX.from_dict({})
    for k, p in enumerate(PARTITIONS):
        if p in image:
            out += image[p] * poly.derivative(k)
    return out


def edge_image(e):
    grown = add_edge(FREE, *e, 1)
    return {p: grown[p] - FREE[p] for p in PARTITIONS if grown[p] != FREE[p]}


def order_at_joined(phi, broken=False):
    """Least power of t in Phi(U + t V + t^2 S), with U, V, S free. For a pair of partitions (p, p') exchanged by 0 <-> 1 the
    entries are s + v and s - v, where s has weight 2 and v has weight 1. Entries with 0 ~ 1 are free of weight 0: a
    contribution of S to them can be absorbed in U."""
    swap = lambda p: canon((p[1], p[0]) + p[2:])
    images, weight = [], []
    for k, p in enumerate(PARTITIONS):
        x, q = CTX.gens()[k], swap(p)
        if q == p:
            images.append(x)
            weight.append(0 if p[0] == p[1] else 1 if broken else 2)
        else:
            y = FREE[q]
            images.append(x + y if p < q else y - x)
            weight.append(2 if p < q else 1)
    return min(sum(a * b for a, b in zip(m, weight)) for m in phi.compose(*images, ctx=CTX).monoms())


def main():
    phi = phi_polynomial()
    assert {sum(m) for m in phi.monoms()} == {5}
    print("  Phi is a homogeneous quintic with %d terms" % len(phi))
    top = phi
    for e in PAIRS:
        once = derive(phi, edge_image(e))
        assert once != 0 and derive(once, edge_image(e)) == 0
        top = derive(top, edge_image(e))
    print("  Phi(T (+) w) is affine in each of the six weights")
    assert top == 4 * FREE[DISCRETE] ** 5
    print("  the coefficient of w01 w02 w03 w12 w13 w23 is 4 T(0|1|2|3)^5")
    assert derive(phi, {p: CTX.from_dict({}) + c for p, c in J.items()}) == 0
    print("  Phi(T + s J) = Phi(T)")
    for g in permutations(range(4)):
        moved = {canon(tuple(p[g[i]] for i in range(4))): FREE[p] for p in PARTITIONS}
        total, sextic = scaled_omega(moved)
        assert sextic == phi * total
    print("  Phi is invariant under the 24 permutations of the labels")
    assert order_at_joined(phi) == 4
    print("  Phi(U + t V + t^2 S) = O(t^4)")
    assert order_at_joined(phi, broken=True) < 4
    print("  control (a symmetric part of order t allowed): the order drops below 4, as it must")
    broken = edge_image((0, 1))
    del broken[0, 0, 0, 0]
    assert derive(derive(phi, broken), broken) != 0
    print("  control (one term of M_01 dropped): the second derivative is not 0, as it must be")


if __name__ == "__main__":
    main()
