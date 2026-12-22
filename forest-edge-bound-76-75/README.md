# A uniform constant 76/75 for edge correlations in random spanning forests

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25341014.svg)](https://doi.org/10.5281/zenodo.25341014)

**Theorem.** Let F be a random spanning forest of a finite graph with nonnegative edge weights, chosen with probability
proportional to the product of its edge weights. For any two distinct edges e and f,

```math
\Pr(e,f\in F)\le\tfrac{76}{75}\,\Pr(e\in F)\,\Pr(f\in F).
```

The Kahn-Grimmett-Winkler conjecture says that the constant is 1. The best constant published before was 1.018781
(Kortchemski et al., [hexagon:2612.02026](https://hexagonmath.org/2612.02026v1), 2026-12-14); 76/75 is 1.01333...
Since 2026-12-20 there is a better constant, 81/80 = 1.0125, by [Bado](https://github.com/Hokma-edtech/correlation-negative-conjecture)
(ForestCorrelations.pdf, Theorem 1.1; computer-assisted). An AI agent recomputed its certificate for us and found it correct.

## Status (2026-12-17)

| | |
|---|---|
| Original problem | Open. This is a better constant, not a solution, and the method cannot go much below 1.0124 (Section 11 of the note) |
| Proof | Written: [note.pdf](note.pdf), source [note.md](note.md) |
| Depends on | Four results of the preprint of Kortchemski et al., which has not been refereed (Section 2 of the note). Lean checks them too |
| Computer part | A finite certificate (74 cells), checked in exact arithmetic by two separate programs |
| Lean | Complete, in [lean/](lean/): no unproved assumption, only the axioms `propext`, `Classical.choice` and `Quot.sound`. Built on the Lean library of Kortchemski et al. |
| Review | No outside review yet. Checked by AI models other than the one that found the proof |
| Earlier sources | Searched on 2026-12-17; no smaller constant found |

## Idea of the proof

Kortchemski et al. show that a certain determinant attached to the forests of a graph satisfies an inequality for every real
symmetric matrix of shifts. The note applies it at two new shifts. Together with two inequalities from the same preprint
this bounds the ratio by a function on a bounded box, and the certificate shows that the ratio never exceeds 76/75 there.

## Check it yourself

The certificate needs only Python 3.8 or later:

```bash
python3 check.py certificate.txt
```

The last line should be `CERTIFICATE OK`. The second checker and the symbolic identities need two packages:

```bash
python3 -m venv .venv && .venv/bin/pip install -r requirements.txt
```

```bash
.venv/bin/python check_flint.py certificate.txt
```

```bash
.venv/bin/python identities.py
```

Section 9 of the note describes the certificate in enough detail to write a checker from scratch. The Lean proof is checked
separately: [lean/README.md](lean/README.md) gives the two statements and the commands.

## Credit and use of AI

The stability theorem, the three-point and pairing inequalities and the reduction are taken from Kortchemski et al.; the
three-point inequality was proved independently, three days earlier, by
[Basdekis](https://doi.org/10.6084/m9.figshare.35281558.v1). The two new shifts and the certificate were found by OpenAI's GPT-6.3 Astra, working from notes prepared with Anthropic's Claude.
Claude checked the argument, wrote the Lean proof on top of the
[library of Kortchemski et al.](https://github.com/igor-kortchemski/forest-correlations) and drafted the text.
