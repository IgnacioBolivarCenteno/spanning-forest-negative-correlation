"""Computer step 4: Phi does not vanish identically on the faces used in the assembly.

Each face is a family of graphs with inner vertices u, h, v = 4, 5, 6 and terminals 0, 1, 2, 3, given by its inner edges and by
the spokes that are absent. Phi is a polynomial in the weights, so one nonzero value shows that it is not the zero
polynomial. Every edge between two terminals has weight 0 (also 23), every other edge that is not absent has weight 1. The
values are exact and are compared with the table in Lemma 9.2 of the note.
Control: with terminals 0 and 1 both attached only to u, Phi is 0.
"""
from tables import DISCRETE, coefficients, graph_table, phi

U, H, V = 4, 5, 6
PATH = [(U, H), (H, V)]
TRIANGLE = PATH + [(U, V)]
FACES = [("path, 0 misses h, 1 misses u", PATH, [(0, H), (1, U)], 4256000),
         ("path, 0 and 1 miss h", PATH, [(0, H), (1, H)], 1748640),
         ("path, 0 misses u", PATH, [(0, U)], 10881536),
         ("path, 0 misses h", PATH, [(0, H)], 10790784),
         ("triangle, 0 misses u", TRIANGLE, [(0, U)], 19286784)]


def table(inner_edges, absent):
    spokes = [(x, y) for x in range(4) for y in (U, H, V) if (x, y) not in absent]
    return graph_table(7, [(i, j, 1) for i, j in spokes + inner_edges], [U, H, V])


def main():
    for name, inner_edges, absent, printed in FACES:
        t = table(inner_edges, absent)
        value = phi(t)
        assert value == printed != 0, (name, value)
        # Not needed for the proof: the theorem says that these tables are good.
        assert t[DISCRETE] > 0 and min(coefficients(t)) >= 0
        print("  Phi = %d on the face: %s" % (value, name))
    assert phi(table(TRIANGLE, [(x, y) for x in (0, 1) for y in (H, V)])) == 0
    print("  control (0 and 1 attached only to u): Phi = 0, as it must be")


if __name__ == "__main__":
    main()
