# Negative correlation in random spanning forests

Partial results on the Kahn-Grimmett-Winkler conjecture.

Take a finite graph with nonnegative edge weights and choose a spanning forest F with probability proportional to the
product of its edge weights. The conjecture says that any two distinct edges e and f are negatively correlated:

```math
\Pr(e,f\in F)\le\Pr(e\in F)\,\Pr(f\in F).
```

**The conjecture is open**, and nothing here has been refereed by a journal.

| Result | Proof | Lean | Outside review |
|---|---|---|---|
| [The inequality holds with an extra factor 76/75](forest-edge-bound-76-75/) for every graph, all weights and any two distinct edges (2026-12-17, [doi:10.5281/zenodo.25341014](https://doi.org/10.5281/zenodo.25341014)). A better constant, 81/80, is due to [Bado](https://github.com/Hokma-edtech/correlation-negative-conjecture) (2026-12-20) | Written, with an exact computer certificate | [Complete](forest-edge-bound-76-75/lean/) | None |
| [The inequality holds for two edges ab and cd without a common end](components-of-at-most-three-vertices/) if every component of G - {a, b, c, d} that is adjacent to all four ends has at most three vertices; all weights (2026-12-22, [doi:10.5281/zenodo.25544843](https://doi.org/10.5281/zenodo.25544843)) | Written, with four exact computer calculations | [Complete](components-of-at-most-three-vertices/lean/) | None |
| [The inequality holds for any two distinct edges of a graph with a vertex cover of size at most four](vertex-cover-of-size-four/), that is, if some four vertices touch every edge; any number of vertices, all weights (2026-12-23, [doi:10.5281/zenodo.25550625](https://doi.org/10.5281/zenodo.25550625)) | Written, with four exact computer calculations | [Complete](vertex-cover-of-size-four/lean/) | None |
| [The inequality holds, with <, for all pairs of edges in several classes of large dense graphs and in random graphs](dense-and-random-graphs/): for instance if every vertex is joined to at least a fixed proportion larger than 1/2 of all vertices, and with probability tending to 1 for G(n, p) with p >= n^(a-1), a > 0; weights between two fixed positive bounds, number of vertices above a bound that is not computed (2026-12-23, [doi:10.5281/zenodo.25574124](https://doi.org/10.5281/zenodo.25574124)) | Written | [Partial](dense-and-random-graphs/lean/): with <, the graphs in which any two vertices have at least delta n common neighbours (for instance, every vertex has at least (1/2 + delta) n neighbours) and a criterion for one pair of edges; not the other classes of dense graphs, the random graphs and the asymptotic formula | None |
| [The inequality holds on average over the three ways to split four vertices into two pairs](four-vertices-three-pairings/), in every graph and with all weights: the three differences P(e in F) P(f in F) - P(e, f in F), each divided by the two edge weights, have a nonnegative sum, with an explicit lower bound. This says nothing about one given pair of edges (2026-12-24, [doi:10.5281/zenodo.25617393](https://doi.org/10.5281/zenodo.25617393)) | Written | [Complete](four-vertices-three-pairings/lean/) for this inequality; the cases of equality are not in Lean | None |
| [The inequality holds for two edges ab and cd without a common end](stars-and-triangles/) if no component of G - {a, b, c, d} that is adjacent to all four ends contains two disjoint edges, that is, if each such component is a star or a triangle; all weights, any number of components (2026-12-24, [doi:10.5281/zenodo.25617788](https://doi.org/10.5281/zenodo.25617788)). One star or triangle with single vertices is due to [Bado](https://github.com/Hokma-edtech/correlation-negative-conjecture) (2026-12-21) | Written, with three exact computer calculations | [Complete](stars-and-triangles/lean/) | None |

Each result has its own folder with the exact statement, the proof, what has been checked and by whom, the credits, and the
programs to check it yourself.

- **Proof** is *Written* when a complete argument is in the folder, and names any computer calculation it depends on.
- **Lean** is *Complete* only when the stated theorem compiles with no unproved assumption and uses only the standard axioms
  `propext`, `Classical.choice` and `Quot.sound`. It is *Partial* when this is true only for the statements that the table names.
- **Outside review** names people or groups outside this project who have checked the result.

## Corrections

If you find an error or an earlier source, please open an issue. Corrections are recorded on the page of the result.

## Use of AI

The proofs, programs and text were produced largely with AI models, directed by Ignacio Bolívar Centeno. The page of each
result says which model did what.

## Licence

Text and data: [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Programs and Lean code: [Apache 2.0](LICENSE-APACHE-2.0.txt).
