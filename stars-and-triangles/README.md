# Negative correlation in random spanning forests when the rest of the graph falls into stars and triangles

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25617788.svg)](https://doi.org/10.5281/zenodo.25617788)

**Theorem.** Let F be a random spanning forest of a finite graph G with nonnegative edge weights, chosen with probability
proportional to the product of its edge weights. Let e = ab and f = cd be edges with four distinct ends. If no connected
component of G - {a, b, c, d} that has neighbours at all four of a, b, c, d contains two disjoint edges, then

```math
\Pr(e,f\in F)\le\Pr(e\in F)\,\Pr(f\in F).
```

A connected graph without two disjoint edges is a star (a hub with any number of leaves; a single vertex and an edge are
included) or a triangle. The number of components and the weights are arbitrary, components that miss one of the four ends may be
any graphs, and edges between the four ends are allowed.

The Kahn-Grimmett-Winkler conjecture says that the inequality holds for every pair of edges of every finite graph. It stays open.

## Status (2026-12-24)

| | |
|---|---|
| Original problem | Open. This is a partial result: a component that is adjacent to all four ends and contains a path on four vertices is not covered |
| Proof | Written: [note.pdf](note.pdf), source [note.tex](note.tex), 10 pages. In the note the theorem has the number 1.1 |
| Depends on | Standard facts of linear algebra and one inequality for three vertices of a random forest, used only for components that miss an end: Lemma 2.1 of [Schubr](https://zenodo.org/records/25518439), proved also as Lemma 10.2 of our [note on components with at most three vertices](https://doi.org/10.5281/zenodo.25544843) |
| Computer part | Three exact computations, about 20 seconds in all: an identity for the gap of a table; the formula for stars with any number of leaves; the formula for the triangle, with six polynomials that have positive coefficients only |
| Lean | Complete: the theorem, in [lean](lean/), with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Nothing is quoted there, not even the inequality for three vertices. The theorem on components with at most three vertices is derived as a special case. The route differs from the note in part (another class of tables, induction on the number of leaves), so Lean confirms the theorem, not every step of the note |
| Review | No human expert has refereed the proof or the note. Two AI agents (Claude) that had not found the proof each redid a proof of the theorem from working notes, with programs of their own; the two proofs differ, and the note follows the first one. Another agent (Claude) then checked every step of the proof in the note by hand, and its formulas with a program of its own on graphs with at most seven vertices. A further agent (Claude) compared the statement in Lean with the theorem and read the section on Lean and the credits; it compared those to Bado with his text. None of them found an error in the theorem |
| Earlier sources | Single vertices only: [Chen](https://github.com/OpenRSI-Foundation/physics-commons/issues/782) (2026-12-13). One star or triangle plus single vertices: [Bado](https://github.com/Hokma-edtech/correlation-negative-conjecture) (2026-12-21, Theorem 1.3 of the paper on cycle bounds, with a stronger conclusion). Any number of components of certain sparse kinds: [Titov](https://github.com/OpenRSI-Foundation/physics-commons/issues/1068) (2026-12-15) and Bado (Theorem 5.1 of ForestCorrelations.pdf in the same repository); we have not checked these two proofs. No component adjacent to all four ends: [Titov](https://github.com/OpenRSI-Foundation/physics-commons/issues/1032), also [Schubr](https://zenodo.org/records/25518439). Components with at most three vertices: our earlier note, [doi 10.5281/zenodo.25544843](https://doi.org/10.5281/zenodo.25544843). Apart from these cases we did not find the statement (search of 2026-12-24) |

What this adds to the earlier note on components with at most three vertices: stars with three or more leaves, in any number and
mixed with the other components. The earlier note is not contained in this one, because it proves another property of each
component. The smallest graph that no source above covers has ten vertices: the four ends, a star with three leaves, and an edge.

## Idea of the proof

Remove e and f. What matters about the rest of the graph is a table of 15 numbers: how much weight falls on each way in which
a, b, c, d can be connected. The inequality says that a quadratic expression in the table, its gap, is not negative.

1. Extend the gap to a function of a real 2 x 2 matrix E and write it explicitly. Two symmetric matrices, of size 4 and 5, occur
   in it. A table is called good if both are positive semidefinite. A good table has a nonnegative gap.
2. Gluing two good tables at a, b, c, d gives a good table, so the components can be treated one at a time.
3. A component that misses an end has a good table, by the inequality for three vertices.
4. For a star or a triangle the extended gap is the mean of a sum of squares: replace the weight of each edge to an end by an
   independent random number whose mean and variance are that weight. The formula gives the 5 x 5 matrix directly, and the 4 x 4
   matrix after an application of the Cauchy-Schwarz inequality and a short estimate.

## Check it yourself

The programs were tested with Python 3.12 and need two packages:

```bash
cd checks && python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
```

```bash
.venv/bin/python run_all.py
```

The last line should be `ALL CHECKS PASSED`; the run takes about 30 seconds and less than 1 GB of memory.

| Program | What it does |
|---|---|
| `gap_form.py` | proves the explicit form of the gap (Proposition 2.3) |
| `star.py` | proves the formula for stars with any number of leaves (Proposition 6.1) |
| `triangle.py` | proves the statements on triangles (Proposition 7.1) |
| `double_check.py` | tests statements that the note proves by hand; the proof does not need it |
| `tables.py` | tables and their product, used by the others |

Each of the first four programs contains a control, a changed statement that has to fail. No test uses a graph with more than seven
vertices, so no program here tests the theorem on the graphs for which it is new. The Lean proof does not use the programs; how to
build it is described in [lean/README.md](lean/README.md).

## Credit and use of AI

The case of one star or triangle with single vertices is due to Bado, and the case in which no component is adjacent to all four ends
to Titov. The product of tables occurs in work of Chen
([physics-commons, issue 782](https://github.com/OpenRSI-Foundation/physics-commons/issues/782)), Titov and Schubr, and the coordinates
used here in work of Titov and Schubr. The inequality for three vertices is Schubr's; it rests on the stability of the forest
polynomial, shown by [Chen, Zhan, Wang and Tang](https://doi.org/10.5281/zenodo.23181238) and, in forms with a matrix, by
[Purbhoo](https://arxiv.org/abs/2612.21051) (Lemma 5.1) and [Kortchemski et al.](https://hexagonmath.org/abs/2612.02026v1). The Lean proof uses the library of definitions and general facts on
forests that accompanies the paper of Kortchemski et al. ([forest-correlations](https://github.com/igor-kortchemski/forest-correlations)).

The plan, to find a property of tables that survives gluing and to prove it for one component at a time, is that of our note on
components with at most three vertices; its gluing theorem, for a different property, came from sessions with OpenAI's GPT-6.3 Astra.
Titov (issue 1068) used a different test on single components that survives gluing before that.

The theorem and its proof were found by agents running Anthropic's Claude Opus 5.6, which also wrote the programs, the Lean proof and
the text; the authors of the older Lean files that the proof uses are named in [lean/README.md](lean/README.md). The project was directed by the author, Ignacio Bolívar Centeno.

Licence: text and data CC BY 4.0, programs and Lean files Apache 2.0.
