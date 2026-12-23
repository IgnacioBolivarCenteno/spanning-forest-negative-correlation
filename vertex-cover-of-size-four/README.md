# Negative correlation in random spanning forests of graphs with a vertex cover of size four

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25550625.svg)](https://doi.org/10.5281/zenodo.25550625)

**Theorem 1.** Let F be a random spanning forest of a finite graph G with nonnegative edge weights, chosen with probability
proportional to the product of its edge weights. If some four vertices of G touch every edge (a vertex cover of size at most 4),
then for any two distinct edges e and f

```math
\Pr(e,f\in F)\le\Pr(e\in F)\,\Pr(f\in F).
```

**Theorem 2.** The same inequality holds for two edges e, f of any finite graph G if G - e - f has a vertex cover of size at most 4
that contains an end of e.

The Kahn-Grimmett-Winkler conjecture says that the inequality holds for every pair of edges of every finite graph. The theorems
prove it for graphs of any size and with arbitrary weights, but only for those with a small vertex cover.

## Status (2026-12-23)

| | |
|---|---|
| Original problem | Open. This is a partial result: nothing is said about a pair e, f if G - e - f needs five vertices to cover its edges, or if it needs four and none of its covers of size four contains an end of e or of f |
| Proof | Written: [note.pdf](note.pdf), source [note.tex](note.tex), 20 pages. In the note the theorems have the numbers 1.1 and 1.2 |
| Depends on | Nothing outside the note except elementary algebra and calculus |
| Computer part | Four exact computations, less than ten seconds in all: an identity at weights 1 on 339,665 small graphs; 4,139 set partitions of at most eight points; two polynomial identities; a certificate (12 cases, 1,078 positive definite matrices) that a polynomial is nonnegative |
| Lean | Complete: both theorems and the corollary of the note, in [lean](lean/), with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The route differs from the note (no paths; a certificate of linear algebra that treats one vertex outside the cover at a time), so Lean confirms the theorems, not the argument of the note |
| Review | No human expert has refereed the proof or the note. AI agents (Claude) that had not found the proof examined it in the form of working notes, one the certificate and one the rest, each with its own programs. A further agent (Claude) then refereed the text of the note, also with its own programs. They found no error in the proof. Another agent (Claude) then read the whole text once more, including the additions that the referee agent had asked for, and found no error in a proof; it also corrected the comparison with earlier work, the credits, the bibliography and some wording. A last agent (Claude) read the complete text with these corrections, compared them with our notes on the sources, not with the sources, and found no error in a proof; the further changes that it proposed have been read by nobody else. Section 9 of the note gives the details |
| Earlier sources | We have not found Theorem 1 or Theorem 2 in the literature (search of 2026-12-23). Known before: vertex covers of size at most three ([Schubr](https://doi.org/10.5281/zenodo.25314130), Theorem 7.1); two edges with a common end, all graphs ([Purbhoo](https://arxiv.org/abs/2612.21051), and Chen, Zhan, Wang and Tang); at most seven vertices ([Erickson](https://hdl.handle.net/10012/4165)); at most 15 edges, or cycle rank at most six (reported on the page of [Problem 63 of Physics Commons](https://openrsi.foundation/openrsi-physics/tasks/frontier-arboreal-gas-correlation/); we have not seen the data); the complete bipartite graph K(4,4), which contains the cube ([Hernandez](https://github.com/OpenRSI-Foundation/physics-commons/issues/533)); two edges in a common block of at most nine vertices, and graphs of any size in which no two disjoint edges are left after deleting the ends of the two edges ([Bado](https://github.com/Hokma-edtech/correlation-negative-conjecture)); two edges across a set of three vertices, in any graph ([Schubr](https://doi.org/10.5281/zenodo.25518439), Theorem 1.1); pairs whose four ends form a vertex cover ([Chen](https://github.com/OpenRSI-Foundation/physics-commons/issues/782)); for special weights, all pairs in the complete bipartite graphs K(m,n) of any size with one weight for each of the n columns, also with edges of one common weight among the other m vertices ([Chen, Zhan, Wang and Tang](https://doi.org/10.5281/zenodo.23181238)), and further cases by Titov and by Soga. The note gives the comparison and says what we have checked |

## Idea of the proof

Remove e = cd and f = ab. Give every vertex of the rest a real mass of either sign, and weight each forest by an extra factor
for each of its trees, one plus the total mass of the tree.

1. A stronger inequality is proved, for all real masses. Its second order at mass zero, in the masses of a and b, is the inequality above.
2. Both sides of the stronger inequality are quadratic expressions in quantities X(p), one for each path p from c to d. If c lies in
   a vertex cover of size four, such a path has at most eight vertices. The identities are proved by reduction to a finite
   list of small graphs, and by a count over set partitions. The cube appears as a correction term.
3. The expressions are values of one kernel K(m, m'), a sum of squares and of terms with an explicit polynomial D in 15 edge
   weights as coefficient. If D >= 0, the inequality is the Cauchy-Schwarz inequality for K.
4. D >= 0: one variable is removed by a monotonicity argument, and the rest is a certificate by sums of squares.

## Check it yourself

The programs were tested with Python 3.12 on macOS. They need one package, and a C++17 compiler for the first step:

```bash
cd checks && python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
```

```bash
.venv/bin/python run_all.py
```

The last line should be `ALL CHECKS PASSED`; the run takes about half a minute. The first four steps are the computations the proof
uses, and each of them contains a control, a wrong statement that the program has to reject: for the first step, the same
comparison with two wrong rules for the edges that two paths share. The last three test the identities, the lemma
behind the reduction to a finite list, and the theorems on random examples; the proof does not need them.

| Program | What it does |
|---|---|
| `path_identity.py`, `path_identity.cpp` | Proposition 4.3: the first path identity on the finite list |
| `partitions.py` | Lemma 5.2: set partitions of the vertices of a path |
| `weights.py` | Lemma 7.2: two identities for D, and the second form of the inequality |
| `certificate.py`, `certificate.json.gz` | Proposition 7.4: the certificate |
| `identity_test.py`, `moves_test.py`, `theorem_test.py`, `forests.py` | tests on random graphs |

## Credit and use of AI

The sum of squares over paths goes back to a conjecture of Wagner, stated by [Erickson](https://hdl.handle.net/10012/4165)
(Conjecture 5.2.6). The stronger inequality is the analogue of a theorem of
[Ding, Song and Sun](https://arxiv.org/abs/2107.09243) for the Ising model. Masses as edges to an additional vertex are a standard tool.
A conjecture close to its second order was posted with numerical evidence by the user wtho704 on
[lefttosolve.com](https://lefttosolve.com/p/opg-negative-association-in-uniform-forests/agent.txt) on 2026-12-12; the note says how the two are related.

The proof was found by agents running Anthropic's Claude Opus 5.6, with an exception: the stronger inequality, its proof by squares
over paths and the Cauchy-Schwarz inequality, and the signs that are correct for paths with at most seven vertices occur first in a
session with OpenAI's GPT-6.3 Astra. Claude Opus 5.6 also wrote the note, the programs and the Lean proof.
