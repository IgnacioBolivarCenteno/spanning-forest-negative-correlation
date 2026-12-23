"""Double check, not part of the proof: the theorems on random weighted graphs, in integers.

(1) All pairs of edges of graphs with 8 to 10 vertices and a vertex cover of size at most 4; zero weights and parallel edges occur.
(2) Pairs e, f as in Theorem 1.2: G - e - f has a vertex cover of size 4 that contains an end of e, and f joins two vertices
    outside the cover. (3) The graph of the figure, counted in two ways.
Control: with one additional term that joins three vertices at once, which is not a graph, the inequality fails for some pairs.
"""
import random
from itertools import combinations

from forests import add_edge, add_triple, add_vertex, discrete

FIGURE = ([("1", "x"), ("2", "y")] + [(t, "x") for t in "34"] + [(t, "y") for t in "34"] + [(t, "u") for t in "123"]
          + [(t, "v") for t in "124"] + [(t, "s") for t in "134"] + [(t, "t") for t in "234"])


def total(cover, others, edges, triple=0):
    """Sum over all forests. edges: list of (i, j, w); i, j < cover are terminals; at most one end outside the first `cover`."""
    table = discrete(cover)
    if triple:
        table = add_triple(table, 0, 1, 2, triple)
    star = {u: [0] * cover for u in others}
    for i, j, w in edges:
        if j < cover:
            table = add_edge(table, i, j, w)
        else:
            star[j][i] += w
    for u in others:
        table = add_vertex(table, star[u])
    return sum(table.values())


def difference(count, edges, e, f):
    """Z10 Z01 - Z00 Z11, where the first index refers to the edge number e and the second to f, both with weight 1."""
    def with_weights(we, wf):
        return count([(i, j, we if n == e else wf if n == f else w) for n, (i, j, w) in enumerate(edges)])
    z00, s10, s01, s11 = with_weights(0, 0), with_weights(1, 0), with_weights(0, 1), with_weights(1, 1)
    z10, z01 = s10 - z00, s01 - z00
    z11 = s11 - s10 - z01
    return z10 * z01 - z00 * z11, (z00, z10, z01, z11)


def random_graph(rng, n, cover):
    span = rng.choice([0, 3, 12, 40])
    weight = lambda: 0 if rng.random() < 0.05 else rng.randint(1, 9) << rng.randint(0, span)
    inner, outer = rng.choice([0, 0.5, 1]), rng.choice([0.5, 0.75, 1])
    edges = [(i, j, weight()) for i, j in combinations(range(cover), 2) if rng.random() < inner]
    edges += [(i, u, weight()) for u in range(cover, n) for i in range(cover) if rng.random() < outer]
    return edges + [(i, j, weight()) for i, j, _ in rng.sample(edges, min(len(edges), rng.randint(0, 2)))]


def main():
    rng = random.Random(20261222)
    pairs = 0
    for _ in range(12):
        n, cover = rng.randint(8, 10), rng.choice([4, 4, 4, 3, 2])
        edges = random_graph(rng, n, cover)
        for e, f in combinations(range(len(edges)), 2):
            pairs += 1
            assert difference(lambda g: total(cover, range(cover, n), g), edges, e, f)[0] >= 0
    print("  cover of size at most 4: %d pairs of edges in 12 graphs, no violation" % pairs)
    pairs = 0
    for _ in range(40):
        n = rng.randint(8, 10)                       # 0..3 the cover, f joins the vertices 4 and 5, which are kept as terminals
        edges = random_graph(rng, n, 4)
        fnumber = len(edges)
        edges.append((4, 5, 1))
        for e in rng.sample(range(fnumber), min(fnumber, 8)):
            pairs += 1
            assert difference(lambda g: total(6, range(6, n), g), edges, e, fnumber)[0] >= 0
    print("  f between two vertices outside the cover: %d pairs, no violation" % pairs)
    failures = 0
    for _ in range(6):
        edges, triple = [(i, j, w) for i, j, w in random_graph(rng, 8, 4) if w], 1 << rng.choice([2, 6])
        for e, f in combinations(range(len(edges)), 2):
            failures += difference(lambda g: total(4, range(4, 8), g, triple=triple), edges, e, f)[0] < 0
    assert failures > 0
    print("  control with a three-vertex term: %d violated pairs" % failures)
    names = "1234xyuvst"
    edges = [(names.index(a), names.index(b), 1) for a, b in FIGURE]
    first = difference(lambda g: total(4, range(4, 10), g), edges, 0, 1)
    second = difference(lambda g: total(10, (), g), edges, 0, 1)
    assert first == second
    z00, z10, z01, z11 = first[1]
    numbers = (z00 + z10 + z01 + z11, z10 + z11, z01 + z11, z11)
    print("  figure: %d forests; with e %d, with f %d, with both %d" % numbers)
    assert numbers == FIGURE_NUMBERS and numbers[0] * numbers[3] < numbers[1] * numbers[2]


FIGURE_NUMBERS = (88576, 34784, 34784, 13536)

if __name__ == "__main__":
    main()
