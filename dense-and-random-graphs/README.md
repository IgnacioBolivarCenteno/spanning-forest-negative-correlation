# Negative correlation of edges in random spanning forests of dense graphs and random graphs

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25574124.svg)](https://doi.org/10.5281/zenodo.25574124)

Let F be a random spanning forest of a finite graph G with positive edge weights, chosen with probability proportional to the
product of its edge weights. The Kahn-Grimmett-Winkler conjecture says that any two edges e and f are negatively correlated:

```math
\Pr(e,f\in F)\le\Pr(e\in F)\,\Pr(f\in F).
```

**Theorem (dense graphs).** Fix delta > 0 and 0 < m <= M. There is a number n_0, which depends only on delta, m and M, such that the
inequality holds, with <, for any two distinct edges of G, if G has n >= n_0 vertices, all weights lie in [m, M], and one of the following holds:

- any two vertices have at least delta n common neighbours (for instance, every vertex has at least (1/2 + delta/2) n neighbours);
- G is complete multipartite, with any number of classes, each of at most (1 - delta) n vertices;
- any two disjoint edges are joined by an edge, and the spectral gap of G with weights 1 is at least delta n;
- G is bipartite with two sides of n/2 vertices, and every vertex has at least (1/2 + delta) n/2 neighbours.

**Theorem (random graphs).** Fix a > 0 and 0 < m <= M, and let p >= n^(a-1). With probability tending to 1 as n grows, the random graph
G(n, p) has this property for all choices of weights in [m, M] and all pairs of edges at once.

Both theorems remain true if the edges are replaced by paths of bounded length; n is then the number of vertices before the replacement, and n_0 depends on the bound for the length too.

**Theorem (large degree alone does not help).** If the inequality holds for all graphs with weights 1 in which every vertex has at
least D neighbours, for one single number D, then it holds for all finite weighted graphs.

The first two theorems are asymptotic: n_0 is not computed, so they settle no single graph, and the conjecture stays open.

## Status (2026-12-23)

| | |
|---|---|
| Original problem | Open. This is a partial result, for some classes of large graphs, all with a large spectral gap before edges are replaced by paths |
| Proof | Written: [note.pdf](note.pdf), source [note.tex](note.tex). The theorems above are Theorems 1.1, 1.2 and 1.4 and Corollary 1.3 of the note. Theorems 2.1 and 2.3 are criteria for a single pair of edges, Theorem 2.2 is an asymptotic formula |
| Depends on | Linear algebra (with the matrix tree theorem), calculus, Cayley's formula, Bernstein's inequality and the theorem of Ford and Fulkerson on flows |
| Computer part | None in the proof. The programs test the formulas |
| Lean | Partial: the first case of the theorem on dense graphs (Theorem 1.1 (a), any two vertices have at least delta n common neighbours) and the criterion of Theorem 2.1, both with <, are proved in [lean](lean/), as they are stated in the note, with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`, and by a different argument. Not proved in Lean: the other three cases of the theorem on dense graphs (Theorem 1.1 (b), (c), (d)), the subdivided graphs (Corollary 1.3), the asymptotic formula (Theorem 2.2), and Theorems 1.2, 1.4 and 2.3 |
| Review | The proofs were written and checked by AI agents (Claude); no human expert has refereed the proof or the note yet. Agents that had not found the proofs examined them in the form of working notes, and two further agents then refereed the text of the note, with programs of their own; they confirmed all proofs. The additions and changes of wording that they proposed were made afterwards; one more agent has read the complete text with them, but nobody has refereed it again. Section 11 of the note gives the details |
| Earlier sources | We have not found the theorems in the literature (search of 2026-12-23; there was no separate search for the third one, on large degree). Closest: [Tang and Zhang](https://arxiv.org/abs/2609.11578) prove an analogous theorem for the random cluster model with a fixed edge parameter, on regular graphs; it does not contain the case of forests. Two of the three main terms of the formula are known from Burton and Pemantle and from [Ciceksiz and Ravichandran](https://arxiv.org/abs/2610.00549), and an expansion like the one used here is in a [preprint of Kortchemski and co-authors](https://hexagonmath.org/2612.02155v1). The complete graphs with weights 1 are due to Stark (large n) and [Gupta](https://arxiv.org/abs/2609.26134) (every n). The note gives the comparison |

## Idea of the proof

1. The forest sum is Z = T xi, where T is the sum over spanning trees and xi is an explicit finite sum over subsets of the vertices
   in terms of the pseudoinverse of the Laplace matrix. If the spectral gap is of the order of the degree, this pseudoinverse is close to a diagonal matrix.
2. The difference P(e)P(f) - P(e,f) is a second derivative of -log Z. The factor T gives the square K^2 known from spanning trees. The other
   terms come from an expansion of log xi in the inverse of the degree.
3. In dense graphs the terms of leading order are computed. The negative ones are cancelled exactly by a change of the constants in two electric
   potentials. What remains is K^2 + E' + S_2 with a smaller error; E' is a sum of squares over the edges, S_2 a sum over the paths of length two between e and f.
4. In sparser graphs each term of the expansion is a product along two paths from e to f. The terms in which the two paths share all their
   edges of G are positive, and they dominate if e and f are joined by enough short paths, as in a random graph.

## Check it yourself

The programs need Python 3 and no package (tested with Python 3.12 on macOS):

```bash
python3 checks/run_all.py
```

The last line should be `ALL CHECKS PASSED`; the run takes about ten seconds. The proof does not depend on it. Each step contains controls,
wrong statements that the program has to reject.

| Program | What it does |
|---|---|
| `engine.py` | exact forest sums of graphs whose vertices fall into a few classes |
| `gap_formula.py` | Theorem 2.2: exact values against K^2 + E' + S_2 on nine families of graphs, up to 124 vertices; controls with a term omitted or doubled |
| `identities.py` | Lemmas 4.1, 6.2 and 7.2, in exact arithmetic on small random graphs |
| `other_statements.py` | Proposition 6.3 and Lemma 7.1(a) |
| `diagrams.py` | Lemmas 8.2 and 8.4 and the formulas (8.4), (8.5), (8.9) and (8.10), in exact arithmetic on small cases |
| `reduction.py` | Lemmas 10.1 and 10.2 on examples |

## Credit and use of AI

The first main term belongs to the transfer current theorem of Burton and Pemantle; the second was found by Ciceksiz and Ravichandran
for large weights on a fixed graph. For the third, S_2, a recursion of Kortchemski and co-authors gives the corresponding coefficient at
large weights if the first two vanish. To read off the sign from the leading term of an expansion on graphs of large degree is the approach
of Tang and Zhang for the random cluster model, and so is the remark that large degree alone does not help. The formula for the forest sum
is the symmetric form of one by Kortchemski and co-authors; its ingredients are older. The general statements in Lean use the
definitions of the random forest from their Lean library, and the case of two edges with a common end uses an inequality proved there. Bencs and Csikvari have
[announced](https://arxiv.org/abs/2609.18611) the leading order of the ratio of forests to trees on dense graphs.

The theorems and proofs were found and checked by agents running Anthropic's Claude Opus 5.6, which also wrote the note, the programs and the Lean proof.
The project was directed by the author.
