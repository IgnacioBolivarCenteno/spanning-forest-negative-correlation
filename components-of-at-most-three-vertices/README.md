# Negative correlation in random spanning forests when the rest of the graph falls into small pieces

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25544843.svg)](https://doi.org/10.5281/zenodo.25544843)

**Theorem 1.** Let F be a random spanning forest of a finite graph G with positive edge weights, chosen with probability
proportional to the product of its edge weights. Let e = ab and f = cd be edges with four distinct ends. If every connected
component of G - {a, b, c, d} has at most three vertices, then

```math
\Pr(e,f\in F)\le\Pr(e\in F)\,\Pr(f\in F).
```

**Theorem 2.** The same inequality holds if only the components that are adjacent to all four of a, b, c, d have at most three
vertices. Components adjacent to at most three of them may have any size.

The Kahn-Grimmett-Winkler conjecture says that the inequality holds for every pair of edges of every finite graph. The theorems
prove it for the pairs whose four ends cut the graph into pieces that are small or miss one of the ends. The number of pieces,
the way they are joined to the four ends, and the weights are arbitrary.

## Status (2026-12-22)

| | |
|---|---|
| Original problem | Open. This is a partial result: components with four or more vertices that are adjacent to all four ends are not covered |
| Proof | Written: [note.pdf](note.pdf), source [note.tex](note.tex), 28 pages. In the note the theorems have the numbers 1.1 and 1.2 |
| Depends on | Nothing outside the note except standard facts of linear algebra, real algebraic geometry and elementary complex analysis. Theorem 2 needs, besides the proof of Theorem 1, an inequality for three vertices of a graph of any size; it is known (Schubr, by a stability argument whose main step is due to Kortchemski), and Section 10 of the note contains a proof. Theorem 1 does not depend on it |
| Computer part | Four exact computations (identities for a polynomial of degree 5, its normal form, determinants of size 6, five integers), a few seconds in all. Theorem 2 adds none |
| Lean | Complete: both theorems, in [lean](lean/), with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The route differs from the note in two places (gluing, and pieces with three inner vertices), so Lean confirms the theorems, not every argument of the note |
| Review | No human referee. AI agents of two model families checked a longer, unpublished version of the proof. Four further AI agents (Claude), given only the text and its programs, examined an earlier version, one in full, two one half each, and one trying to break the statements, and found no error in the proof; one more checked the changes made since. Theorem 2 (Section 10) was added after that; one further AI agent (Claude) re-derived it, another proved its two lemmas independently, and both found no error. Section 11 of the note says which steps are shorter here and what the programs cover |
| Earlier sources | We have not found Theorem 1 or Theorem 2 in the literature (search of 2026-12-22). Known before, for disjoint edges: at most seven vertices in all (Erickson, 2008); a vertex cover of size at most three ([Schubr](https://doi.org/10.5281/zenodo.25314130)); every component a single vertex ([Chen](https://github.com/OpenRSI-Foundation/physics-commons/issues/782), also [in Lean](https://github.com/OpenRSI-Foundation/physics-commons/issues/1016)); every component joined to all four ends has a vertex that separates its connections to a, b from those to c, d ([Titov](https://github.com/OpenRSI-Foundation/physics-commons/issues/1032)), or forms a tree with its edges to the four ends ([Titov](https://github.com/OpenRSI-Foundation/physics-commons/issues/1068)); two-vertex components with equal weights at each vertex ([Zhang and Cui](https://github.com/OpenRSI-Foundation/physics-commons/issues/2143)). For a graph of any size behind the ends, joined to them by weights whose matrix has rank at most one, the inequality is stated by [Titov](https://github.com/OpenRSI-Foundation/physics-commons/issues/5208) (2026-12-22, not checked by us). For two edges in a common block of at most nine vertices, and for graphs of any size in which no two disjoint edges are left after deleting the ends of the two edges, the inequality is stated by [Bado](https://github.com/Hokma-edtech/correlation-negative-conjecture) (2026-12-21, not checked in full by us). Bado also states it for several classes with any number of components (Theorems 5.1, 9.4, 10.1 and 16.6 of ForestCorrelations.pdf in the same repository), and a different inequality under the hypothesis of Theorem 2 (Theorem 8.1 of Submission.pdf there). The results of Titov are not contained in Theorem 2, because such components may be large. The first of them contains the case of Theorem 2 in which no component is adjacent to all four ends. [Schubr](https://zenodo.org/records/25518439) (Section 25, Question 1) asks about graphs with components adjacent to all four ends; Theorem 2 answers this if they have at most three vertices. The note gives the full comparison |

## Idea of the proof

Remove e and f. What matters about the rest of the graph is a table of 15 numbers: how much weight falls on each way in
which a, b, c, d can be connected. A polynomial of degree 5 in these numbers has 64 coefficients once edges between the four
vertices are added; a table is called good if all of them are nonnegative and the weight of "nothing connected" is positive.

1. Gluing two good tables at a, b, c, d gives a good table, so the components can be treated one at a time.
2. If the table of the rest of the graph is good, the inequality holds. The reason is that a certain Hermitian 3 x 3 matrix is positive definite.
3. Three tools produce good tables: moving one of the four vertices to a new pendant vertex; joining two of them to the same
   two or three vertices; and a reduction of a graph with an edge between two inner vertices to three graphs without that
   edge or with fewer inner vertices. They reach every component with at most three vertices.

For three vertices the second tool is a theorem about a cube: if the tables on the boundary of the cube are good, and
the polynomial does not vanish identically on any face, then the tables inside are good.

For Theorem 2 one more fact is needed: the table of a component that misses one of a, b, c, d is good at any size. For such a
table the polynomial is a simple product, and its sign is the inequality P(1, 2, 3 connected)^2 <= P(1, 2 connected) P(1, 3 connected) P(2, 3 connected)
for three vertices 1, 2, 3 of a random forest.

## Check it yourself

The programs were tested with Python 3.12 and need one package:

```bash
cd checks && python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
```

```bash
.venv/bin/python run_all.py
```

The last line should be `ALL CHECKS PASSED`; the run takes about 15 seconds. The first four steps are the computations the
proof uses. The last three test many of the statements derived by hand, Theorem 1 on 150 random graphs and Theorem 2 on 20; the proofs do not
need them. Every step contains a control, a changed statement that has to fail.

## Credit and use of AI

The case of at most seven vertices is due to [Erickson](https://hdl.handle.net/10012/4165). The product of tables occurs in
work of Chen ([physics-commons, issue 782](https://github.com/OpenRSI-Foundation/physics-commons/issues/782)), Titov and Schubr. A different test
that survives gluing, for one fixed pairing of the four vertices, is due to Titov ([issue 1068](https://github.com/OpenRSI-Foundation/physics-commons/issues/1068))
and was sharpened by Zhang and Cui ([issue 2143](https://github.com/OpenRSI-Foundation/physics-commons/issues/2143)). The coordinates
used here occur in work of Titov and [Schubr](https://zenodo.org/records/25314800). The idea that
positivity propagates along positive shifts is from [Fang and Ma](https://arxiv.org/abs/2604.27755). The reduction of an edge between two inner
vertices uses the limit q to 0 of the series reduction of [Sokal](https://arxiv.org/abs/math/0503607), Section 4.5, equations
(4.23) and (4.24). The form of the inequality in connection probabilities is from
[Çiçeksiz and Ravichandran](https://arxiv.org/abs/2610.00549). Titov (physics-commons, issue 4507, 2026-12-21) proved a
different inequality, for connection events, on components of at most four vertices.

The gluing theorem and the Hermitian matrix come from sessions with OpenAI's GPT-6.3 Astra. The cube theorem and the removal
of edges were found by agents running Anthropic's Claude Opus 5.6, which also wrote the note, the programs and the Lean proof, except for a few early Lean files by Claude Opus 5.5 and Google's Gemini 4 Neon.
