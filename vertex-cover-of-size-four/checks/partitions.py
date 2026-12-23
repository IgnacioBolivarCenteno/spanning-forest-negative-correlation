"""Computer part 2 (Lemma 5.2): the row sums of the second path identity, by set partitions of the vertices of one path.

A path has the positions 0, ..., k-1 (0 = c, k-1 = d). For a set partition s of the positions with 0 and k-1 in different blocks,
Sigma(s) is the sum of eps(S) over the sets S of steps that form a simple path from [0] to [k-1] after each block of s has been
contracted to a point. The signs eps(S) are computed from the rule in the note. Checked: Sigma = 1 for all partitions with k <= 7,
and for all but four with k = 8; what the four are; and the count of cubes. Control: with all signs +1 the claim fails.
Letters: k and s are n and sigma in the note.
"""
from itertools import combinations, permutations


def set_partitions(k, prefix=(), blocks=0):
    if len(prefix) == k:
        yield prefix
        return
    for b in range(blocks + 1):
        yield from set_partitions(k, prefix + (b,), max(blocks, b + 1))


def sign(pattern):
    """eps for a list of (direction, rank), in the order of the first path."""
    if len(pattern) == 1:
        return pattern[0][0]
    for s in range(1, len(pattern)):
        left, right = pattern[:s], pattern[s:]
        ranks, others = [r for _, r in left], [r for _, r in right]
        if max(ranks) < min(others):
            return sign(left) * sign(right)
        if min(ranks) > max(others):
            return -sign(left) * sign(right)
    raise AssertionError("pattern not separable")


def traversal(k, label, steps):
    """The steps in the order and direction in which they are used from [0] to [k-1], or None."""
    at = {}
    for i in steps:
        a, b = label[i], label[i + 1]
        if a == b:
            return None
        at.setdefault(a, []).append((i, b, 1))
        at.setdefault(b, []).append((i, a, -1))
    here, last, seen, order = label[0], None, {label[0]}, []
    while here != label[k - 1]:
        onward = [s for s in at.get(here, []) if s[0] != last]
        if len(onward) != 1 or onward[0][1] in seen:
            return None
        last, here, direction = onward[0]
        seen.add(here)
        order.append((last, direction))
    return order if len(order) == len(steps) else None


def row_sum(k, label, signed=True):
    total = 0
    for size in range(1, k):
        for steps in combinations(range(k - 1), size):
            order = traversal(k, label, steps)
            if order:
                place = {i: (direction, rank) for rank, (i, direction) in enumerate(order)}
                total += sign([place[i] for i in steps]) if signed else 1
    return total


def is_cube(edges):
    """Bipartite, 8 vertices, 12 edges, 3-regular, and any two vertices have 0 or 2 common neighbours."""
    near = {}
    for a, b in edges:
        near.setdefault(a, set()).add(b)
        near.setdefault(b, set()).add(a)
    return (len(near) == 8 and len(set(map(frozenset, edges))) == 12 and all(len(s) == 3 for s in near.values())
            and all(len(near[a] & near[b]) in (0, 2) for a in near for b in near if a != b))


def main():
    exceptions, counts, unsigned = [], [], 0
    for k in range(2, 9):
        n = 0
        for label in set_partitions(k):
            if label[0] != label[-1]:
                n += 1
                value = row_sum(k, label)
                if value != 1:
                    assert k == 8
                    exceptions.append((label, value))
                if k <= 5:
                    unsigned += row_sum(k, label, signed=False) != 1
        counts.append(n)
    assert counts == [1, 3, 10, 37, 151, 674, 3263]
    assert unsigned > 0, "the control did not fail"
    assert len(exceptions) == 4
    special = []
    for label, value in exceptions:
        blocks = [[i for i in range(8) if label[i] == b] for b in range(max(label) + 1)]
        assert all(len(b) == 2 for b in blocks)
        if any(i % 2 == 1 and j % 2 == 1 for i, j in blocks):
            print("  exception", blocks, "Sigma =", value, "(a block of two odd positions)")
        else:
            print("  exception", blocks, "Sigma =", value, "(the cube)")
            special.append((blocks, value))
    assert len(special) == 1 and special[0][1] == -1
    chords = special[0][0]
    # every cube Q + cd on {c, z1, z2, z3} and {a1, a2, a3, d} arises from exactly two alternating paths
    found = {}
    for a in permutations(("a1", "a2", "a3")):
        for z in permutations(("z1", "z2", "z3")):
            path = ["c", a[0], z[0], a[1], z[1], a[2], z[2], "d"]
            q = [(path[i], path[i + 1]) for i in range(7)] + [(path[i], path[j]) for i, j in chords]
            assert is_cube(q + [("c", "d")])
            key = frozenset(map(frozenset, q))
            found[key] = found.get(key, 0) + 1
    assert len(found) == 18 and set(found.values()) == {2}
    print("  %d partitions, Sigma = 1 except for the four above; 18 cubes, each from two paths" % sum(counts))


if __name__ == "__main__":
    main()
