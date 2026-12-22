"""Double check, not part of the proof: the two theorems on random weighted graphs, in exact arithmetic.

For random graphs whose components after deleting 0, 1, 2, 3 have at most three vertices, all 64 coefficients are computed,
and P(e, f) <= P(e) P(f) is compared for e = 01, f = 23 with the four partition functions obtained from the table.
The same for graphs that have, in addition, one component of five or six vertices joined to at most three of 0, 1, 2, 3.
Also the two graphs worked out in the note. Control: a signed table that is not good is recognised as such.
"""
import random
from fractions import Fraction as Q

from tables import DISCRETE, PARTITIONS, glue, graph_table, is_good, isolate_first


def excess(table, r=1, s=1):
    """(P(e) P(f) - P(e, f)) * (partition function)^2, with weights r on 01 and s on 23."""
    neither = sum(table.values())
    e = r * sum(x for p, x in table.items() if p[0] != p[1])
    f = s * sum(x for p, x in table.items() if p[2] != p[3])
    joined = {}
    for p, x in table.items():
        if p[0] != p[1]:
            q = tuple(p[0] if b == p[1] else b for b in p)
            joined[q] = joined.get(q, 0) + r * x
    both = s * sum(x for q, x in joined.items() if q[2] != q[3])
    total = neither + e + f + both
    return (e + both) * (f + both) - both * total, (e + both, f + both, both, total)


def count_forests(n, edges):
    """Forests with the edge number 0, with number 1, with both, and all, by listing the subsets of edges."""
    out = [0, 0, 0, 0]
    for mask in range(1 << len(edges)):
        label, forest = list(range(n)), True
        for b, (x, y) in enumerate(edges):
            if mask >> b & 1:
                if label[x] == label[y]:
                    forest = False
                    break
                old, new = label[x], label[y]
                label = [new if a == old else a for a in label]
        if forest:
            e, f = mask & 1, mask >> 1 & 1
            out = [out[0] + e, out[1] + f, out[2] + (e & f), out[3] + 1]
    return tuple(out)


def random_piece(rng):
    size = rng.randint(1, 3)
    weight = lambda: rng.choice([0, 1, Q(1, rng.randint(1, 50)), rng.randint(1, 50)])
    names = range(4, 4 + size)
    edges = [(x, y, weight()) for x in range(4) for y in names] + [(x, y, weight()) for x in names for y in names if x < y]
    return graph_table(4 + size, edges, list(names))


def large_piece(rng):
    """A component of five or six vertices that misses at least one terminal."""
    size, missed = rng.randint(5, 6), rng.sample(range(4), rng.choice([1, 1, 1, 2]))
    weight = lambda: rng.choice([0, 1, 1, Q(1, rng.randint(1, 50)), rng.randint(1, 50)])
    names = range(4, 4 + size)
    path = [(x, x + 1, rng.randint(1, 9)) for x in names[:-1]]
    edges = path + [(x, y, weight()) for x in names for y in names if x + 1 < y]
    return graph_table(4 + size, edges + [(x, y, weight()) for x in range(4) if x not in missed for y in names], list(names))


def main():
    rng = random.Random(20261222)
    for _ in range(150):
        table = {DISCRETE: 1}
        for _ in range(rng.randint(1, 3)):
            table = glue(table, random_piece(rng))
        assert is_good(table) and excess(table)[0] >= 0
    print("  150 random graphs with 1 to 3 components of 1 to 3 vertices: all 64 coefficients and the correlation agree")
    for _ in range(20):
        table = large_piece(rng)
        assert is_good(table)
        for _ in range(rng.randint(1, 2)):
            table = glue(table, random_piece(rng))
        assert is_good(table) and excess(table)[0] >= 0
    print("  20 random graphs with a further component of 5 or 6 vertices joined to at most three ends: the same")
    k4 = graph_table(4, [(0, 2, 1), (0, 3, 1), (1, 2, 1), (1, 3, 1)], [])
    print("  K4, unit weights: forests with e, with f, with both, all =", excess(k4)[1])
    assert excess(k4)[1] == (14, 14, 5, 38)
    first = [(0, 4), (1, 5), (2, 5), (3, 6), (4, 5), (5, 6), (4, 6)]
    second = [(0, 4), (2, 4), (1, 5), (3, 6), (1, 6), (4, 5), (5, 6)]
    unit = lambda pairs: graph_table(7, [(x, y, 1) for x, y in pairs], [4, 5, 6])
    gap, counts = excess(glue(unit(first), unit(second)))
    moved = [(x + 3 * (x > 3), y + 3 * (y > 3)) for x, y in second]
    assert counts == count_forests(10, [(0, 1), (2, 3)] + first + moved)
    print("  the graph of Figure 1, unit weights: forests with e, with f, with both, all =", tuple(map(int, counts)))
    assert gap > 0
    t = random_piece(random.Random(3))
    e = isolate_first(t)
    signed = {p: e.get(p, 0) - Q(1, 2) * t.get(p, 0) for p in PARTITIONS}
    assert signed[DISCRETE] > 0 and not is_good(signed)
    print("  control (a pendant edge of weight -1/2): the table is not good, as it must be")


if __name__ == "__main__":
    main()
