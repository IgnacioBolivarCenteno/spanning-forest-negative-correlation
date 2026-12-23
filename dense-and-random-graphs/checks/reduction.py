"""Section 10: forests of complete graphs (Lemma 10.1) and the graphs in which each vertex is replaced by a complete graph (Lemma 10.2)."""
from fractions import Fraction
from itertools import combinations
from math import comb, factorial

from engine import enumerate_forests


def forests_of_complete_graphs(size):
    """F_0, ..., F_size: the numbers of forests on 0, ..., size vertices, by the tree of the first vertex."""
    F = [1]
    for n in range(1, size + 1):
        F.append(sum(comb(n - 1, k - 1) * (k ** (k - 2) if k > 1 else 1) * F[n - k] for k in range(1, n + 1)))
    return F


def separated(N, F):
    """Probability that two given vertices of K_N are in different trees."""
    total = sum(comb(N - 1, i) * ((N - i) ** (N - i - 2) if N - i > 1 else 1) * F[i] * i for i in range(1, N))
    return Fraction(total, (N - 1) * F[N])


def acyclic(S):
    label = list(range(4))
    for i, j in S:
        if label[i] == label[j]:
            return False
        label = [label[i] if x == label[j] else x for x in label]
    return True


def main():
    F = forests_of_complete_graphs(160)
    assert F[:6] == [1, 1, 2, 7, 38, 291]
    assert all(F[i] * i <= 3 * i ** (i - 1) for i in range(1, 161))
    assert any(F[i] * i > Fraction(8, 5) * i ** (i - 1) for i in range(1, 161))
    values = [float(N * separated(N, F)) for N in (10, 20, 40, 80, 160)]
    assert max(values) < 2.1 and values[-1] - values[-2] < 0.05
    print("  forests of K_i: at most 3 i^(i-2) for i <= 160, control with 1.6 in place of 3 fails; N P(different trees) = %s for N = 10 to 160" % ", ".join("%.3f" % x for x in values))

    # a triangle with weights; the only set S of edges with a cycle consists of all three
    w = [Fraction(3), Fraction(1, 2), Fraction(5, 3)]

    def joint(miss):
        """P(e in F), P(e, f in F) if S = all edges is acyclic with probability miss, e and f the first two edges."""
        weight = lambda S: (miss if len(S) == 3 else 1) * product_of(S)
        subsets = [S for k in range(4) for S in combinations(range(3), k)]
        Z = sum(weight(S) for S in subsets)
        return sum(weight(S) for S in subsets if 0 in S) / Z, sum(weight(S) for S in subsets if 0 in S and 1 in S) / Z

    def product_of(S):
        value = Fraction(1)
        for i in S:
            value *= w[i]
        return value

    for N in (2, 3):
        clique = [(c * N + i, c * N + j, Fraction(1)) for c in range(3) for i, j in combinations(range(N), 2)]
        links = [(0, N), (N + 1, 2 * N), (2 * N + 1, 1)]
        parts = {S: enumerate_forests(3 * N, clique + [(*links[i], w[i]) for i in S]) for S in [(0, 1, 2), (1, 2), (0, 2), (2,)]}
        Z, no_e, no_f, neither = parts[0, 1, 2], parts[1, 2], parts[0, 2], parts[2,]
        miss = 1 - (1 - separated(N, F)) ** 3
        assert joint(miss) == ((Z - no_e) / Z, (Z - no_e - no_f + neither) / Z)
    limit = joint(0)
    errors = [float(N * abs(joint(1 - (1 - separated(N, F)) ** 3)[1] - limit[1])) for N in (20, 40, 80, 160)]
    paths = [float(N * abs(joint(1 - Fraction(1, 2) ** 3)[1] - limit[1])) for N in (20, 40, 80, 160)]
    assert max(errors) < 1.5 * errors[0] and paths[-1] > 7 * paths[0]
    print("  vertices replaced by K_N, triangle with weights: exact for N = 2, 3 by enumeration; N times the error of P(e, f) = %s for N = 20 to 160"
          % ", ".join("%.2f" % x for x in errors))
    print("    control, vertices replaced by paths with N vertices: %s" % ", ".join("%.1f" % x for x in paths))


if __name__ == "__main__":
    main()
