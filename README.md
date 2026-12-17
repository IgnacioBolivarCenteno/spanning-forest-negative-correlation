# Mathematical results

Results on open problems in mathematics, found and checked with AI systems and published by Ignacio Bolívar Centeno.
Each result has its own folder with the exact statement, the proof, what has been checked and by whom, and the programs to
check it yourself.

None of these results has been refereed by a journal. The status column says what stands behind each one.

| Result | Kind | Proof | Lean | Outside review |
|---|---|---|---|---|
| [A uniform constant 76/75 for edge correlations in random spanning forests](results/forest-edge-bound-76-75/) (2026-12-17) | Partial result on the Kahn-Grimmett-Winkler conjecture, which remains open | Written, with an exact computer certificate | [Complete](results/forest-edge-bound-76-75/lean/) | None |

Published elsewhere: [thirteen linear codes over GF(4)](https://github.com/IgnacioBolivarCenteno/linear-code-records)
above the lower bounds of codetables.de (2026-11-05).

## How to read the table

- **Kind** says whether the original problem is solved or only advanced. A partial result never counts as a solution.
- **Proof** is *Written* when a complete argument is in the folder, and names any computer calculation it depends on.
- **Lean** is *Complete* only when the stated theorem compiles with no unproved assumption and uses only the standard axioms
  `propext`, `Classical.choice` and `Quot.sound`.
- **Outside review** names people or groups who checked the result independently of the author and of the AI systems used here.

## Corrections

If you find an error or an earlier source, please open an issue. Corrections are recorded on the page of the result.

## Licence

Text and data: [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Programs and Lean code: [Apache 2.0](LICENSE-APACHE-2.0.txt).
