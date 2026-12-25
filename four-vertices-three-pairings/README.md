# Four vertices of a random spanning forest: negative correlation on average over the three pairings

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25617393.svg)](https://doi.org/10.5281/zenodo.25617393)

Let F be a random spanning forest of a finite graph with nonnegative edge weights, chosen with probability proportional to the
product of its edge weights. Write i ~ j if i and j lie in the same tree of F. For four distinct vertices let

```math
\mathrm{gap}(ij|kl)=\Pr(i\not\sim j)\,\Pr(k\not\sim l)-\Pr(\text{new edges } ij \text{ and } kl \text{ can both be added to } F \text{ without a cycle}).
```

If e = ij and f = kl are edges of the graph, this is (P(e in F) P(f in F) - P(e and f in F)) / (w_e w_f).

**Theorem.** For every finite graph, all weights and any four distinct vertices a, b, c, d,

```math
\mathrm{gap}(ab|cd)+\mathrm{gap}(ac|bd)+\mathrm{gap}(ad|bc)\ \ge\ (u-v)^2+(v-w)^2+(w-u)^2\ \ge\ 0,
```

```math
u=\sqrt{\Pr(a\sim b)\Pr(c\sim d)},\quad v=\sqrt{\Pr(a\sim c)\Pr(b\sim d)},\quad w=\sqrt{\Pr(a\sim d)\Pr(b\sim c)}.
```

The first inequality is an equality if the graph is a forest.

The Kahn-Grimmett-Winkler conjecture says that each single gap is nonnegative. It stays open.

## What it means, and what it does not give

- Four vertices form two pairs in three ways. If one of the three pairs of edges were positively correlated, the other two would
  make up for it. In particular at least one of the three is not positively correlated.
- With equal products of weights, negative correlation holds on average over the three pairings, with constant 1.
- If a symmetry of the weighted graph fixes d and rotates a, b, c, then the edges ad and bc are negatively correlated, also after any
  change of their own two weights.
- **It says nothing about one given pair.** Two edges with a common end are known to be negatively correlated. The best constants
  for two edges without a common end (81/80 by
  [Bado](https://github.com/Hokma-edtech/correlation-negative-conjecture), 76/75 in our
  [earlier note](https://doi.org/10.5281/zenodo.25341014)) are not improved.
- **The method cannot prove the conjecture.** The proof uses one property of the graph, that a certain polynomial in four variables
  has no zeros with positive imaginary parts. Section 4 of the note has a law on the partitions of four points, with probabilities
  in 32nds, that has this property and a negative gap of -1/16.

## Status (2026-12-24)

| | |
|---|---|
| Original problem | Open. This is a statement about the sum over three pairs of edges, not about one pair |
| Proof | Written: [note.pdf](note.pdf), source [note.tex](note.tex), 7 pages, complete and self-contained except for the matrix-tree theorem |
| Computer part | None in the proof. One program tests the statements exactly |
| Lean | The inequality with the square roots, its version for edges of the graph, and the three corollaries, in [lean](lean/), with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Not in Lean: the cases of equality and the example of Section 4 |
| Review | No human referee. An AI agent (Claude) that had not taken part in finding the proof derived it again from working notes, tested it with its own programs, and found it correct. Another AI agent (Claude) checked the note line by line, compared the statements in Lean with it and compiled the Lean files again |
| Earlier sources | If all permutations of the four vertices preserve the weights, the inequality is due to [Chen, Zhan, Wang and Tang](https://zenodo.org/records/23181238) (2026-10-10). The absence of zeros is also in that record, for simple graphs, and, in forms with a matrix, in [Purbhoo](https://arxiv.org/abs/2612.21051) (2026-12-13) and [Kortchemski et al.](https://hexagonmath.org/abs/2612.02026v1) (2026-12-14). That it does not settle one pair is also shown, by other examples, in Theorem 4.1 of Bado's text. In searches on 2026-12-24 we did not find either inequality of the theorem for arbitrary graphs |

## Check it yourself

The program needs only Python (tested with 3.12):

```bash
python3 checks/check.py
```

It takes a few seconds and ends with `ALL CHECKS PASSED`. All arithmetic is rational, and the square roots are eliminated, so no
rounding is involved. It tests the theorem on 600 random weighted graphs with at most seven vertices, with a control that has to
fail, and on all simple graphs with four to six vertices and weights 1. Equality occurs exactly in the cases named in Proposition 7 of the
note. It also tests the formula for edges of the graph, the corollary on symmetric graphs, the example of Section 4, and an
inequality for six vertices that the note mentions without proof.

For the Lean proof see [lean/README.md](lean/README.md).

## Credit and use of AI

The proof follows known steps up to its last part: the operator that creates no zeros is a case of a theorem of Borcea and Brändén,
and the passage from "no zeros" to an inequality for two variables is due to Brändén. Section 5 of the note gives the sources.

The theorem, the proofs, the program, the Lean files and the text were produced by agents running Anthropic's Claude Opus 5.6. The
Lean proof uses 19 files of the library of Kortchemski et al. The project was directed by the author, Ignacio Bolívar Centeno.

Licence: text CC BY 4.0, programs and Lean code Apache 2.0.
