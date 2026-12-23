"""Double check, not part of the proof: the moves of Lemma 4.2, one by one, where the defect is not zero.

Delta0 = sum of U X X' over pairs of c-d paths, minus R, without the cube term. The proofs of the moves do not use the vertex cover
except for the cubes and to have separable patterns; so for Delta0 they can be tested on graphs with other covers. The graphs are the
cube without the edge cd with one vertex split, one edge subdivided, or one vertex added, and random weights, masses and chords.
Parts (a) and (b) of the lemma and the cube term are not tested here.
"""
import random
from fractions import Fraction as Q

from forests import add_edge, discrete
from identity_test import R_of, classes, rule

CUBE = [(a, a ^ 1 << k) for a in range(8) for k in range(3) if a < a ^ 1 << k]      # c = 0, d = 1


def forest_sums(vertices, edges):
    """Table on all vertices in the list; edges: dict frozenset -> weight, with edges that leave the list ignored."""
    place = {v: i for i, v in enumerate(vertices)}
    t = discrete(len(vertices))
    for e, w in edges.items():
        a, b = tuple(e)
        if a in place and b in place:
            t = add_edge(t, place[a], place[b], w)
    return t


def merge(edges, new):
    for e, w in new:
        if len(e) == 2 and w:
            edges[e] = edges.get(e, 0) + w
    return edges


def defect(edges, c=0, d=1):
    """Masses are edges to 'g'. Returns Delta0, or None if a pattern is not separable."""
    edges = {e: w for e, w in edges.items() if w and e not in (frozenset((c, "g")), frozenset((d, "g")))}
    vertices = sorted({v for e in edges for v in e if v != "g"} | {c, d})
    table = classes(forest_sums(vertices + ["g"], edges), vertices.index(c), vertices.index(d), len(vertices))
    paths = []

    def extend(p):
        if p[-1] == d:
            paths.append(p)
            return
        for v in vertices:
            if v not in p and frozenset((p[-1], v)) in edges:
                extend(p + [v])

    extend([c])
    data = []
    for p in paths:
        own = [frozenset(e) for e in zip(p, p[1:])]
        x = Q(1)
        for e in own:
            x *= edges[e]
        rest = [v for v in vertices if v not in p]
        rooted = merge({}, ((frozenset("g" if v in p else v for v in e), w) for e, w in edges.items()))
        data.append((x * sum(forest_sums(rest + ["g"], rooted).values()),
                     {e: (n, 1 if a < b else -1) for n, (e, a, b) in enumerate(zip(own, p, p[1:]))}))
    assert sum(x for x, _ in data) == table["A"]
    total = -R_of(table)
    for x, s in data:
        for y, t in data:
            try:
                u = rule([(s[e][1] * t[e][1], t[e][0], 1 + Q(1) / edges[e]) for e in s if e in t])
            except AssertionError:
                return None
            total += u * x * y
    return total


def square_coefficient(edges, e):
    values = [defect({**edges, e: Q(k)}) for k in (0, 1, -1)]
    return None if None in values else (values[1] + values[2] - 2 * values[0]) / 2


def contracted(edges, u, v):
    """v is identified with u."""
    return merge({}, ((frozenset(u if x == v else x for x in e), w) for e, w in edges.items() if e != frozenset((u, v))))


def main():
    rng = random.Random(4)
    number = lambda: Q(rng.randint(1, 9), rng.randint(1, 4))
    tested, nonzero = {}, {}

    def compare(name, left, right):
        if left is None or right is None:
            return
        assert left == right, name
        tested[name] = tested.get(name, 0) + 1
        nonzero[name] = nonzero.get(name, 0) + (right != 0)

    for trial in range(24):
        base = {frozenset(e): number() for e in CUBE if e != (0, 1)}
        if trial % 3 == 0:
            base[frozenset((rng.randint(2, 7), "g"))] = number() - 3 or Q(1)
        compare("edge cd", defect({**base, frozenset((0, 1)): number()}), defect(base))
        y = number()
        compare("pendant vertex", defect({**base, frozenset((1, 8)): y}, 0, 8), (y + y * y) * defect(base))
        # split a vertex u into u and 8, joined by a new edge; its other edges go to u, to 8, or to both
        u = rng.choice([0, 1, 2, 3, 4, 5, 6, 7])
        split = {}
        for e, w in base.items():
            if u in e:
                other, = e - {u}
                where = rng.choice([(u,), (8,), (u, 8)])
                for x in where:
                    split[frozenset((x, other))] = number()
            else:
                split[e] = w
        e = frozenset((u, 8))
        compare("contraction", square_coefficient(split, e), defect(contracted(split, u, 8)))
        # a vertex 8 with a mass and one to three neighbours
        extra = dict(base)
        for x in rng.sample(range(2, 8), rng.randint(1, 3)):
            extra[frozenset((x, 8))] = number()
        removed = {e: w for e, w in extra.items() if 8 not in e}
        merge(removed, ((frozenset("g" if x == 8 else x for x in e), w) for e, w in extra.items() if 8 in e))
        compare("mass", square_coefficient(extra, frozenset((8, "g"))), defect(removed))
        # a vertex 8 with two edges to p and q
        p, q = rng.choice([tuple(rng.choice(list(base))), tuple(rng.sample(range(2, 8), 2)), (rng.randint(2, 7), "g")])
        a, b = number(), number()
        s = 1 + a + b
        shorter = merge(dict(base), [(frozenset((p, q)), a * b / s)])
        longer = {**base, frozenset((p, 8)): a, frozenset((8, q)): b}
        other = defect(shorter)
        compare("two edges", defect(longer), None if other is None else s * s * other)
    assert set(tested) == {"edge cd", "pendant vertex", "contraction", "mass", "two edges"} and all(v >= 5 for v in nonzero.values())
    print("  " + "; ".join("%s: %d tests, %d with nonzero defect" % (k, tested[k], nonzero[k]) for k in tested))


if __name__ == "__main__":
    main()
