"""Exact checks of the theorem on small graphs. Python standard library only, rational arithmetic, no rounding.

A forest is listed by going through all sets of edges, and everything is computed from the list by the definitions:
P(i ~ j) from the trees of F, and "both new edges can be added" by adding them and looking for a cycle.
"""
import itertools
import random
import sys
import time
from fractions import Fraction as Q

PAIRINGS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))      # the vertices a, b, c, d are 0, 1, 2, 3


def join(label, i, j):
    """Labels of the trees after an edge ij, or None if the edge closes a cycle."""
    if label[i] == label[j]:
        return None
    return tuple(label[i] if x == label[j] else x for x in label)


def forests(n, edges):
    """All forests as (set of edge numbers, tree labels of the vertices)."""
    out = [((), tuple(range(n)))]
    for k, (i, j) in enumerate(edges):
        out += [(s + (k,), new) for s, lab in out if (new := join(lab, i, j)) is not None]
    return out


def law(n, edges, weights):
    """Total weight Z and the weight of every partition of the n vertices into trees."""
    table = {}
    for s, lab in forests(n, edges):
        x = Q(1)
        for k in s:
            x *= weights[k]
        table[lab] = table.get(lab, 0) + x
    return table


def prob(table, event):
    return Q(sum(x for lab, x in table.items() if event(lab))) / sum(table.values())


def both_can_be_added(lab, e, f):
    new = join(lab, *e)
    return new is not None and join(new, *f) is not None


def gap(table, e, f):
    apart = lambda p: prob(table, lambda lab: lab[p[0]] != lab[p[1]])
    return apart(e) * apart(f) - prob(table, lambda lab: both_can_be_added(lab, e, f))


def products(table):
    """u^2, v^2, w^2"""
    p = lambda e: prob(table, lambda lab: lab[e[0]] == lab[e[1]])
    return [p(e) * p(f) for e, f in PAIRINGS]


def compare(total, squares):
    """Sign of total - [(u-v)^2 + (v-w)^2 + (w-u)^2], decided without square roots.

    With e1 = u^2+v^2+w^2, e2 = u^2v^2+v^2w^2+w^2u^2, e3 = u^2v^2w^2 the sign is that of 2(uv+vw+wu) - sigma,
    sigma = 2 e1 - total. As (uv+vw+wu)^2 = e2 + 2uvw(u+v+w), it is negative exactly if sigma > 0, sigma^2 > 4 e2 and
    (sigma^2 - 4 e2)^2 > 64 e3 (sigma + e1), and 0 if the last > in these is = and the others hold with >=.
    """
    a, b, c = squares
    e1, e2, e3 = a + b + c, a * b + b * c + c * a, a * b * c
    sigma = 2 * e1 - total
    if sigma < 0:
        return 1
    rest = sigma * sigma - 4 * e2
    if rest < 0:
        return 1
    d = rest * rest - 64 * e3 * (sigma + e1)
    return -1 if d > 0 else 0 if d == 0 else 1


def slack_sign(table):
    return compare(sum(gap(table, e, f) for e, f in PAIRINGS), products(table))


def random_weight():
    return Q(random.randint(1, 30), random.randint(1, 30)) if random.random() < 0.7 else Q(random.choice([1, 500]), random.choice([1, 500]))


def blocks(n, edges):
    """Vertex sets of the blocks: two edges are in one block if they lie on a common cycle."""
    def connected(i, j, avoid_edges, avoid_vertex):
        seen, todo = {i}, [i]
        while todo:
            x = todo.pop()
            for k, (p, q) in enumerate(edges):
                if k not in avoid_edges and x in (p, q):
                    y = q if x == p else p
                    if y != avoid_vertex and y not in seen:
                        seen.add(y)
                        todo.append(y)
        return j in seen
    parent = list(range(len(edges)))
    def find(k):
        while parent[k] != k:
            k = parent[k]
        return k
    for k, l in itertools.combinations(range(len(edges)), 2):
        common = set(edges[k]) & set(edges[l])
        if len(common) == 2:
            parent[find(k)] = find(l)
        elif len(common) == 1:                                        # xy and xz are in one block if y ~ z without x
            x = common.pop()
            y, z = sum(edges[k]) - x, sum(edges[l]) - x
            if connected(y, z, (), x):
                parent[find(k)] = find(l)
    out = {}
    for k in range(len(edges)):
        out.setdefault(find(k), set()).update(edges[k])
    return list(out.values()), connected


def tree_like(n, edges):
    """True if every block has at most two vertices that are marks or lead to a mark outside the block."""
    vertex_sets, connected = blocks(n, edges)
    for block in vertex_sets:
        inside = tuple(k for k, e in enumerate(edges) if set(e) <= block)
        if sum(any(connected(x, m, inside, None) for m in range(4)) for x in block) > 2:
            return False
    return True


def equality_expected(n, edges, table):
    """The two cases of Proposition 7; all weights are positive."""
    alone = any(all(prob(table, lambda lab: lab[i] == lab[j]) == 0 for j in range(4) if j != i) for i in range(4))
    return alone or tree_like(n, edges)


def main():
    random.seed(2026)
    start = time.time()

    # 1. random weighted graphs, edges of weight 0 and parallel edges included
    signs = {-1: 0, 0: 0, 1: 0}
    control = 0
    for _ in range(600):
        n = random.choice([4, 5, 5, 6, 6, 7])
        possible = list(itertools.combinations(range(n), 2))
        edges = [random.choice(possible) for _ in range(random.randint(n - 1, 10))]
        weights = [random_weight() if random.random() < 0.95 else Q(0) for _ in edges]
        table = law(n, edges, weights)
        total, squares = sum(gap(table, e, f) for e, f in PAIRINGS), products(table)
        signs[compare(total, squares)] += 1
        positive = [e for e, x in zip(edges, weights) if x > 0]
        assert (compare(total, squares) == 0) == equality_expected(n, positive, table)
        control += compare(total * Q(99, 100), squares) < 0
    assert signs[-1] == 0 and control > 0
    print("1. 600 random weighted graphs, 4 to 7 vertices: strict %d, equality %d, violated 0" % (signs[1], signs[0]))
    print("   control: with 99/100 of the sum on the left the inequality fails in %d of them" % control)

    # 2. every graph on 4, 5 and 6 vertices, weights 1, up to a renaming of the marks and of the others; the equality cases
    count = equal = 0
    for n in (4, 5, 6):
        possible = list(itertools.combinations(range(n), 2))
        number = {e: k for k, e in enumerate(possible)}
        moves = [[1 << number[tuple(sorted((p[i], p[j])))] for i, j in possible]
                 for m in itertools.permutations(range(4)) for r in itertools.permutations(range(4, n)) for p in (m + r,)]
        seen = bytearray(1 << len(possible))
        for code in range(1 << len(possible)):
            if seen[code]:
                continue
            chosen = [k for k in range(len(possible)) if code >> k & 1]
            for move in moves:
                seen[sum(move[k] for k in chosen)] = 1
            edges = [possible[k] for k in chosen]
            table = law(n, edges, [1] * len(edges))
            sign = slack_sign(table)
            assert sign >= 0
            assert (sign == 0) == equality_expected(n, edges, table), (n, edges)
            count += 1
            equal += sign == 0
    print("2. all graphs with 4, 5 and 6 vertices, weights 1 (%d after renaming): never violated; equality in %d," % (count, equal))
    print("   exactly in the cases of Proposition 7; the same holds in 1")

    # 3. forests with random weights: equality
    for _ in range(150):
        n = random.choice([4, 5, 6, 7])
        names = random.sample(range(n), n)
        edges = [(names[random.randrange(i)], names[i]) for i in range(1, n) if random.random() < 0.93]
        assert slack_sign(law(n, edges, [random_weight() for _ in edges])) == 0
    print("3. 150 random forests with random weights: equality in all")

    # 4. the meaning for edges of the graph, straight from the sets of edges
    for _ in range(40):
        n = random.choice([4, 5])
        edges = [e for pairing in PAIRINGS for e in pairing] + [(random.randrange(4), 4) for _ in range(2 if n == 5 else 0)]
        weights = [random_weight() for _ in edges]
        listed = []
        for s, lab in forests(n, edges):
            x = Q(1)
            for k in s:
                x *= weights[k]
            listed.append((set(s), x))
        z = sum(x for _, x in listed)
        p = lambda *ks: sum(x for s, x in listed if s.issuperset(ks)) / z
        table = law(n, edges, weights)
        for i, (e, f) in enumerate(PAIRINGS):
            assert p(2 * i) * p(2 * i + 1) - p(2 * i, 2 * i + 1) == weights[2 * i] * weights[2 * i + 1] * gap(table, e, f)
    print("4. P(e)P(f) - P(e,f) = w_e w_f gap: 40 weighted graphs, 120 pairs of edges")

    # 5. symmetry of order three (Corollary 4), then new weights on the edges ad and bc
    moved = 0
    for _ in range(25):
        orbit = {0: 1, 1: 2, 2: 0, 3: 3, 4: 5, 5: 6, 6: 4}
        edges, weights = [], []
        for first in random.sample([(0, 1), (0, 3), (0, 4), (0, 5), (3, 4), (4, 5)], 3) + [(0, 3)]:
            x = random_weight()
            for _ in range(3):
                edges.append(first)
                weights.append(x)
                first = (orbit[first[0]], orbit[first[1]])
        table = law(7, edges, weights)
        g = [gap(table, e, f) for e, f in PAIRINGS]
        assert g[0] == g[1] == g[2] >= 0
        changed = [random_weight() if set(e) in ({0, 3}, {1, 2}) else x for e, x in zip(edges, weights)]
        other = law(7, edges, changed)
        assert gap(other, (0, 3), (1, 2)) * sum(other.values()) ** 2 == g[2] * sum(table.values()) ** 2
        moved += gap(other, (0, 1), (2, 3)) != gap(other, (0, 3), (1, 2))
    print("5. 25 graphs with a symmetry a -> b -> c -> a: gap(ad|bc) >= 0, also after a change of the weights of ad and bc")

    # 6. the law of Section 4: the polynomial is a determinant, but one gap is negative
    k = [[Q(4), Q(2), Q(1), Q(1)], [Q(2), Q(4), Q(1), Q(1)], [Q(1), Q(1), Q(4), Q(2)], [Q(1), Q(1), Q(2), Q(4)]]
    k = [[x / 4 for x in row] for row in k]
    table = {(0, 1, 2, 3): 16, (0, 0, 2, 3): 4, (0, 1, 2, 2): 4, (0, 0, 2, 2): 3, (0, 0, 0, 0): 1,
             (0, 1, 0, 3): 1, (0, 1, 2, 0): 1, (0, 1, 1, 3): 1, (0, 1, 2, 1): 1}
    def det(m):
        return Q(1) if not m else sum((-1) ** j * m[0][j] * det([row[:j] + row[j + 1:] for row in m[1:]]) for j in range(len(m)))
    assert sum(table.values()) == 32
    for size in range(5):
        for marks in itertools.combinations(range(4), size):
            minor = det([[k[i][j] for j in marks] for i in marks])
            assert minor > 0 and minor == prob(table, lambda lab: len({lab[i] for i in marks}) == size)
    g = [gap(table, e, f) for e, f in PAIRINGS]
    assert g == [Q(-1, 16), Q(17, 256), Q(17, 256)] and slack_sign(table) == 0
    print("6. the law of Section 4: N_A = det K[A] > 0 for all A, gaps", *g)

    # 7. the inequality for six vertices (Section 4, remark (b)), tested only
    for _ in range(40):
        n = random.choice([6, 7])
        possible = list(itertools.combinations(range(n), 2))
        edges = random.sample(possible, random.randint(n - 1, 9))
        table = law(n, edges, [random_weight() for _ in edges])
        apart = {m: prob(table, lambda lab: len({lab[i] for i in m}) == len(m)) for r in range(7) for m in itertools.combinations(range(6), r)}
        rest = lambda m: tuple(i for i in range(6) if i not in m)
        assert -sum((-1) ** len(m) * x * apart[rest(m)] for m, x in apart.items()) >= 0
    print("7. the inequality for six vertices on 40 weighted graphs: never violated")
    print("ALL CHECKS PASSED (%.0f s)" % (time.time() - start))


if __name__ == "__main__":
    sys.exit(main())
