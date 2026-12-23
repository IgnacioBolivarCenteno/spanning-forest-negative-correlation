"""The expansion of Section 8 in exact arithmetic: signs, marks and kinds of sets, and the two paths of Lemma 8.4.

If all weights are multiplied by s, each marked diagram is a constant times s^-(2 + mu + r'), where r' is the number of singles, dimers and
copies in rings. So the coefficients of s^-3 and s^-4 in N/Z^2 are finite sums over diagrams. They are compared with the exact values,
which come from counting forests by their number of edges.
"""
import random
from fractions import Fraction
from itertools import combinations, permutations, product

from identities import green, laplacian, partitions, random_weights
from engine import det


def forest_polynomial(n, edges):
    """List of the sums over the forests with 0, 1, 2, ... edges."""
    def run(k, label, value, size, out):
        if k == len(edges):
            out[size] += value
            return
        i, j, w = edges[k]
        run(k + 1, label, value, size, out)
        if label[i] != label[j]:
            run(k + 1, [label[i] if x == label[j] else x for x in label], value * w, size + 1, out)
    result = [Fraction(0)] * n
    run(0, list(range(n)), Fraction(1), 0, result)
    return result


def times(p, q, length):
    out = [Fraction(0)] * length
    for i, x in enumerate(p[:length]):
        for j, y in enumerate(q[:length - i]):
            out[i + j] += x * y
    return out


def exact_coefficients(n, w, e, f, length=5):
    """Coefficients of s^0, s^-1, ..., s^-(length - 1) in N/Z^2 for the weights s w, where e and f have the fixed weight 1."""
    edges = [(i, j, w[i][j]) for i, j in combinations(range(n), 2) if w[i][j]]

    def series(extra):
        """Forests of the graph with the edges in extra glued (contracted), as a series in 1/s relative to s^(n - 1)."""
        label = list(range(n))
        for i, j in extra:
            label = [label[i] if x == label[j] else x for x in label]
        names = {x: k for k, x in enumerate(sorted(set(label)))}
        glued = [(names[label[i]], names[label[j]], x) for i, j, x in edges if label[i] != label[j]]
        p = forest_polynomial(len(names), glued)
        full = [Fraction(0)] * (n - len(p)) + p[::-1]
        return (full + [Fraction(0)] * length)[:length]
    z00, z10, z01, z11 = series([]), series([e]), series([f]), series([e, f])
    top = [x - y for x, y in zip(times(z10, z01, length), times(z00, z11, length))]
    bottom = times(z00, z00, length)
    out = []
    for k in range(length):
        out.append((top[k] - sum(out[i] * bottom[k - i] for i in range(k))) / bottom[0])
    return out


def sign(pi):
    seen, value = set(), 1
    for x in range(len(pi)):
        length = 0
        while x not in seen:
            seen.add(x)
            x = pi[x]
            length += 1
        if length and length % 2 == 0:
            value = -value
    return value


def connects(pi, owner, m):
    group = list(range(m))
    for x, y in enumerate(pi):
        i, j = group[owner[x]], group[owner[y]]
        group = [i if k == j else k for k in group]
    return len(set(group)) == 1


def diagram_coefficients(n, w, e, f, wrong=None):
    """The coefficients of s^-3 and s^-4 as sums over diagrams. wrong: a term that is changed for the control."""
    g = green(w)
    a, b = e
    al, be = [g[i][a] - g[i][b] for i in range(n)], [g[i][f[0]] - g[i][f[1]] for i in range(n)]
    K = al[f[0]] - al[f[1]]
    dimers = [((i, j), -w[i][j]) for i, j in combinations(range(n), 2) if w[i][j]]
    rings = [((i, j), Fraction(2, n * n)) for i, j in combinations(range(n), 2)]
    singles = [((i,), Fraction(1)) for i in range(n)]
    extra_singles = [((i,), Fraction(2, n)) for i in range(n)]
    if wrong == "no rings":
        rings = []
    marked_e, marked_f = [(tuple(sorted(e)), Fraction(1))], [(tuple(sorted(f)), Fraction(1))]

    def total(families, multiplicity, mark_e, mark_f, K_term=False):
        """Sum over one set of each family; e and f mark lines if mark_e, mark_f hold."""
        result = Fraction(0)
        for sets in product(*families):
            owner = [i for i, (A, _) in enumerate(sets) for _ in A]
            at = [x for A, _ in sets for x in A]
            value = Fraction(multiplicity)
            for _, J in sets:
                value *= J
            size = range(len(at))
            for pi in permutations(size):
                if len(sets) > 1 and not connects(pi, owner, len(sets)):
                    continue
                factor = [g[at[x]][at[pi[x]]] for x in size]
                part = Fraction(0)
                for x in size:
                    if K_term:
                        choices = [((x,), al[at[x]] * be[at[pi[x]]] + be[at[x]] * al[at[pi[x]]])]
                    elif mark_e and mark_f:
                        choices = [((x, y), al[at[x]] * al[at[pi[x]]] * be[at[y]] * be[at[pi[y]]]) for y in size if y != x]
                    else:
                        v = al if mark_e else be
                        choices = [((x,), v[at[x]] * v[at[pi[x]]])]
                    for used, value_here in choices:
                        for y in size:
                            if y not in used:
                                value_here *= factor[y]
                        part += value_here
                result += sign(pi) * value * part
        return result
    half = Fraction(1, 2)
    # singles have the factor 1 + 2/n: the part 2/n belongs to a power of 1/s like the part 1, since both have one copy
    one = [(A, x + y) for (A, x), (_, y) in zip(singles, extra_singles)]
    unmarked = [[(1, [dimers]), (1, [one])],
                [(1, [rings]), (half, [dimers, dimers]), (1, [dimers, one]), (half, [one, one])]]
    if wrong == "dimer sign":
        unmarked[1][1] = (-half, [dimers, dimers])
    out = []
    for order in (0, 1):
        value = Fraction(0)
        for c, families in unmarked[order]:
            value -= total(families, c, True, True) + K * total(families, c, False, False, K_term=True)
        if order == 0:
            value -= total([marked_e], 1, False, True) + total([marked_f], 1, True, False)
        else:
            for c, families in unmarked[0]:
                value -= total([marked_e, *families], c, False, True) + total([marked_f, *families], c, True, False)
            M = [[g[i][j] for j in (*sorted(e), *sorted(f))] for i in (*sorted(e), *sorted(f))]
            value -= det(M) - det([row[:2] for row in M[:2]]) * det([row[2:] for row in M[2:]])
        out.append(value)
    return [K * K, *out]


def expansion(rng):
    good, bad = 0, {"no rings": 0, "dimer sign": 0}
    for trial in range(4):
        n = 5
        e, f = ((0, 1), (2, 3)) if trial < 3 else ((0, 1), (0, 2))
        w = random_weights(rng, n, absent=(e, f))
        exact = exact_coefficients(n, w, e, f)
        good += exact[:2] == [0, 0] and exact[2:] == diagram_coefficients(n, w, e, f)
        for name in bad:
            bad[name] += exact[2:] == diagram_coefficients(n, w, e, f, name)
    assert good == 4 and not any(bad.values()), (good, bad)
    print("  N/Z^2 to the order 1/(degree)^4 as a sum over diagrams (Lemma 8.2, (8.5)): 4 of 4; controls without rings, and with the other sign for two dimers: 0 and 0 of 4")


def flow(links, source, sink, dimer_capacity):
    """Maximal flow in an undirected graph given by links (x, y, is_dimer)."""
    capacity = {}
    for x, y, dimer in links:
        c = dimer_capacity if dimer else 1
        capacity[x, y] = capacity.get((x, y), 0) + c
        capacity[y, x] = capacity.get((y, x), 0) + c
    strength = 0
    while True:
        parent, queue = {source: None}, [source]
        for x in queue:
            for (p, q), c in capacity.items():
                if p == x and c and q not in parent:
                    parent[q] = x
                    queue.append(q)
        if sink not in parent:
            return strength
        x = sink
        while parent[x] is not None:
            capacity[parent[x], x] -= 1
            capacity[x, parent[x]] += 1
            x = parent[x]
        strength += 1


def two_paths():
    """All marked diagrams with at most four copies: a flow of strength 2 exists, and the diagrams in which every dimer is needed twice are the chains."""
    count = thin = 0
    chains = {1: 0, 2: 0}
    for kinds in [(k,) for k in "sdr"] + [k for k in product("sdr", repeat=2)] + [("s",) * 3, ("d", "s", "s"), ("s", "d", "s"), ("s", "s", "d")]:
        sizes = [1 if k == "s" else 2 for k in kinds]
        owner = [i for i, size in enumerate(sizes) for _ in range(size)]
        inner = []
        for i, k in enumerate(kinds):
            copies = [x for x, o in enumerate(owner) if o == i]
            inner += {"s": [], "d": [(*copies, True)], "r": [(*copies, False)] * 2}[k]
        size = range(len(owner))
        for pi in permutations(size):
            if not connects(pi, owner, len(kinds)):
                continue
            for x, y in permutations(size, 2):
                links = inner + [(z, pi[z], False) for z in size if z not in (x, y)]
                links += [(x, "e", False), ("e", pi[x], False), (y, "f", False), ("f", pi[y], False)]
                links = [link for link in links if link[0] != link[1]]
                count += 1
                assert flow(links, "e", "f", 2) >= 2
                thin += flow(links, "e", "f", 1) < 2
                if set(kinds) == {"d"}:
                    needed = all(flow([l for l in links if l != d], "e", "f", 2) < 2 for d in inner)
                    alone = needed and all(flow([(*l[:2], False) if l == d else l for l in links], "e", "f", 2) < 2 for d in inner)
                    if alone:
                        chains[len(kinds)] += 1
                        assert sign(pi) * (-1) ** len(kinds) == -1
    assert thin and chains == {1: 2, 2: 8}, (thin, chains)
    print("  two paths (Lemma 8.4): all %d marked diagrams with at most 4 copies; control with capacity 1 for dimers: %d fail; chains: 1!*2 and 2!*4, all with the sign of (8.9)" % (count, thin))


def logarithm(rng):
    """Lemma 8.2: the coefficients of z, ..., z^4 in the logarithm. Control: all permutations in place of those that connect the sets."""
    good = bad = 0
    for _ in range(3):
        n = 4
        w = random_weights(rng, n)
        g = green(w)

        def J(A):
            k = len(A)
            value = Fraction(2 * [1, 1, 2, 6][k - 1], n ** k)
            return value + (1 if k == 1 else -w[A[0]][A[1]] if k == 2 else 0)
        minors = {S: det([[g[i][j] for j in S] for i in S]) for k in range(1, n + 1) for S in combinations(range(n), k)}
        xi = [Fraction(1)] + [Fraction(0)] * n
        for S, minor in minors.items():
            c = Fraction(0)
            for p in partitions(list(S)):
                value = Fraction(1)
                for A in p:
                    value *= J(A)
                c += value
            xi[len(S)] += c * minor
        log = [Fraction(0)] * (n + 1)
        for q in range(1, n + 1):
            log[q] = xi[q] - sum(Fraction(k, q) * log[k] * xi[q - k] for k in range(1, q))
        for connected in (True, False):
            total = [Fraction(0)] * (n + 1)
            for m, factorial in ((1, 1), (2, 2), (3, 6), (4, 24)):
                for sets in product(minors, repeat=m):
                    at = [x for A in sets for x in A]
                    if len(at) > n or (not connected and m == 1 and len(at) == 0):
                        continue
                    owner = [i for i, A in enumerate(sets) for _ in A]
                    value = Fraction(1, factorial)
                    for A in sets:
                        value *= J(A)
                    part = Fraction(0)
                    for pi in permutations(range(len(at))):
                        if not connected or connects(pi, owner, m):
                            term = Fraction(sign(pi))
                            for x, y in enumerate(pi):
                                term *= g[at[x]][at[y]]
                            part += term
                    total[len(at)] += value * part
            if connected:
                good += total == log
            else:
                bad += total == log
    assert (good, bad) == (3, 0), (good, bad)
    print("  logarithm of the forest sum (Lemma 8.2), up to 4 copies: 3 of 3; control with all permutations: 0 of 3")


def polymers(rng):
    """(8.4): the sum of the absolute weights of all polymers that contain a vertex is at most b + b^2 + ..., b the largest sum of |J_A| a^|A|
    over the sets at one vertex, a the largest row sum of |g|. This holds for arbitrary numbers g_xy and J_A, and it is tested for random ones.
    Control: the largest entry of g in place of a."""
    good = bad = 0
    for _ in range(6):
        n = 5
        g = [[Fraction(1, 50) if i == j else Fraction(rng.randint(190, 205), 1000) for j in range(n)] for i in range(n)]
        table = {A: Fraction(1) if len(A) == 1 else Fraction(rng.randint(0, 20), 1000 * len(A) ** 2) for k in range(1, n + 1) for A in combinations(range(n), k)}
        J = table.get
        sets = [A for k in range(1, n + 1) for A in combinations(range(n), k)]
        total = Fraction(0)
        for X in sets:
            if X[0] != 0:
                continue
            for p in partitions(list(X)):
                owner = [next(i for i, A in enumerate(p) if x in A) for x in X]
                value = Fraction(1)
                for A in p:
                    value *= J(tuple(sorted(A)))
                for pi in permutations(range(len(X))):
                    if connects(pi, owner, len(p)):
                        term = value
                        for x, y in enumerate(pi):
                            term *= abs(g[X[x]][X[y]])
                        total += term

        def bound(a):
            b = max(sum(J(A) * a ** len(A) for A in sets if i in A) for i in range(n))
            return b / (1 - b) if b < 1 else None
        rows, entry = bound(max(sum(map(abs, row)) for row in g)), bound(max(abs(x) for row in g for x in row))
        good += rows is not None and total <= rows
        bad += entry is None or total <= entry
    assert good == 6 and bad == 0, (good, bad)
    print("  sum of all polymers at a vertex (8.4): 6 of 6 below the bound; control with the largest entry in place of the row sum: 0 of 6")


def one_set(rng):
    """(8.10): the diagrams with one set are E' up to terms with K. Control: one of the two brackets left out."""
    good = bad = 0
    for _ in range(12):
        n = rng.choice((6, 7, 8))
        w = random_weights(rng, n, absent=((0, 1), (2, 3)))
        g = green(w)
        al, be = [g[i][0] - g[i][1] for i in range(n)], [g[i][2] - g[i][3] for i in range(n)]
        K, s, t = al[2] - al[3], be[0], al[2]
        energy = lambda x, y: sum(w[i][j] * (x[i] * y[j] - x[j] * y[i]) ** 2 for i, j in combinations(range(n), 2))
        first = be[0] ** 2 * g[1][1] + be[1] ** 2 * g[0][0] - 2 * be[0] * be[1] * g[0][1]
        second = al[2] ** 2 * g[3][3] + al[3] ** 2 * g[2][2] - 2 * al[2] * al[3] * g[2][3]
        rest = energy(al, be) - first - second - energy([x - t for x in al], [x - s for x in be])
        terms = K * (-2 * s * t + 2 * s * (K + al[1] - t) + 2 * t * (K + be[3] - s) + 2 * s * al[0] + 2 * t * be[2] - K * (g[0][0] + g[2][2]))
        good += rest == terms
        bad += rest + second == terms
    assert (good, bad) == (12, 0)
    print("  diagrams with one set (8.10): 12 of 12; control without the second bracket: 0 of 12")


def next_coefficient():
    """A path with three vertices, each replaced by k independent vertices; e in the first set, f in the last. There K = E' = 0, and the
    coefficient of s^-4 in N/Z^2 is (k - 1)/k times S_2. Control: rho_j in place of rho_j^2 in S_2."""
    for k in (2, 3):
        n = 3 * k
        w = [[Fraction(int(abs(i // k - j // k) == 1)) for j in range(n)] for i in range(n)]
        rho = [1 / sum(row) for row in w]
        sums = [sum(rho[i] ** 2 * rho[l] ** 2 * w[i][j] * w[j][l] * rho[j] ** p for i in (0, 1) for l in (2 * k, 2 * k + 1) for j in range(n)) for p in (2, 1)]
        exact = exact_coefficients(n, w, (0, 1), (2 * k, 2 * k + 1))
        assert exact[:4] == [0] * 4 and exact[4] == Fraction(k - 1, k) * sums[0] != Fraction(k - 1, k) * sums[1]
    print("  the coefficient after K^2 and E' is (k-1)/k times S_2 for the path with 3 vertices replaced by k = 2, 3 vertices each; control with rho_j: different")


def main():
    rng = random.Random(20261223)
    next_coefficient()
    logarithm(rng)
    expansion(rng)
    one_set(rng)
    polymers(rng)
    two_paths()


if __name__ == "__main__":
    main()
