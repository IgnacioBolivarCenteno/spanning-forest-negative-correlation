"""Weighted sums over forests, sorted by the partition that the forest induces on a list of terminals. Exact, any numbers."""


def canonical(label):
    first = {}
    return tuple(first.setdefault(x, len(first)) for x in label)


def discrete(k):
    return {tuple(range(k)): 1}


def add_edge(table, i, j, w):
    out = dict(table)
    if w:
        for label, v in table.items():
            if label[i] != label[j]:
                q = canonical([label[i] if x == label[j] else x for x in label])
                out[q] = out.get(q, 0) + v * w
    return out


def add_triple(table, i, j, k, w):
    """Joins three terminals at once. This is not a graph operation; it serves as a control."""
    out = dict(table)
    for label, v in table.items():
        three = {label[i], label[j], label[k]}
        if len(three) == 3:
            q = canonical([label[i] if x in three else x for x in label])
            out[q] = out.get(q, 0) + v * w
    return out


def add_vertex(table, w):
    """A new vertex, not a terminal, with an edge of weight w[i] to the terminal i."""
    out = {}
    for label, v in table.items():
        weight = [0] * (max(label) + 1)
        for x, y in zip(label, w):
            weight[x] += y
        chosen = [(v, ())]
        for b, s in enumerate(weight):
            if s:
                chosen += [(f * s, blocks + (b,)) for f, blocks in chosen]
        for f, blocks in chosen:
            q = canonical([blocks[0] if x in blocks else x for x in label]) if len(blocks) > 1 else label
            out[q] = out.get(q, 0) + f
    return out


def table_of(terminals, others, weight):
    """weight(u, v) for any two vertices; no edges between two of the others."""
    t = discrete(len(terminals))
    for i, u in enumerate(terminals):
        for j in range(i):
            t = add_edge(t, i, j, weight(u, terminals[j]))
    for u in others:
        t = add_vertex(t, [weight(u, v) for v in terminals])
    return t
