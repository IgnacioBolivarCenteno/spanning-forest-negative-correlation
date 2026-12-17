# Port of forest-correlations to Lean v4.36.0

`ForestCorrelations/` and `ForestCorrelations.lean` come from
[igor-kortchemski/forest-correlations](https://github.com/igor-kortchemski/forest-correlations), commit `44cb4121`
(Lean v4.35.0), Apache 2.0, licence in `ForestCorrelations/LICENSE`. Five files differ from the original, only as follows.

| File | Difference | Reason |
|---|---|---|
| `Pilots.lean`, `det_rank_one_affine` | in `prod`, `simp [mul_apply, vecMulVec_apply]; ring` is `rw [← vecMulVec_eq]; simp [vecMulVec_apply]` | the simp set of v4.36 does not unfold `replicateCol * replicateRow` entrywise |
| `Edge/Restriction.lean`, `terminalDirections_full` | `Function.swap` is in the final `simp` set | simp rewrites the transpose of `Matrix.of` to `Function.swap` |
| `Kernel/Choices/VertexRemoval.lean`, `starLabelUnion` | `Finset.instMax` instead of `Finset.instUnion` | in this Mathlib the union of finite sets is the lattice `max`; the value is the same |
| `Terminal/Induction.lean` (two places), `Kernel/ResponseSigns.lean` | the case name in `Nat.strong_induction_on` is `ind` instead of `h` | renamed in Lean core or Mathlib |

Each of the five starts with a one-line notice. `Model.lean` (the definitions) and `Statements.lean` are identical to the
original, and no statement differs.
