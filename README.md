# Negative correlation in random spanning forests

Results on the Kahn-Grimmett-Winkler conjecture, found and checked with AI systems and published by Ignacio Bolívar
Centeno.

Take a finite graph with nonnegative edge weights and choose a spanning forest F with probability proportional to the
product of its edge weights. The conjecture says that any two distinct edges e and f are negatively correlated:

```math
\Pr(e,f\in F)\le\Pr(e\in F)\,\Pr(f\in F).
```

**The conjecture is open.** This repository contains partial results. None has been refereed by a journal.

| Result | Proof | Lean | Outside review |
|---|---|---|---|
| [The inequality holds with an extra factor 76/75](forest-edge-bound-76-75/) for every graph, all weights and any two distinct edges (2026-12-17, [doi:10.5281/zenodo.25341014](https://doi.org/10.5281/zenodo.25341014)) | Written, with an exact computer certificate | [Complete](forest-edge-bound-76-75/lean/) | None |

Each result has its own folder with the exact statement, the proof, what has been checked and by whom, the credits, and the
programs to check it yourself.

- **Proof** is *Written* when a complete argument is in the folder, and names any computer calculation it depends on.
- **Lean** is *Complete* only when the stated theorem compiles with no unproved assumption and uses only the standard axioms
  `propext`, `Classical.choice` and `Quot.sound`.
- **Outside review** names people or groups who checked the result independently of the author and of the AI systems used here.

## Corrections

If you find an error or an earlier source, please open an issue. Corrections are recorded on the page of the result.

## Licence

Text and data: [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Programs and Lean code: [Apache 2.0](LICENSE-APACHE-2.0.txt).
