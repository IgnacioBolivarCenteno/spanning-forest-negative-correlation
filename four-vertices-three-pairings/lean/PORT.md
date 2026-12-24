# The files of forest-correlations in this folder

The 19 files in `ForestCorrelations/` come from
[igor-kortchemski/forest-correlations](https://github.com/igor-kortchemski/forest-correlations), commit `44cb4121`
(Lean v4.35.0), Apache 2.0, licence in `ForestCorrelations/LICENSE`. They are `Matrix/PolyStability.lean`, `Forest/Mass.lean`,
`Forest/MassInsertion.lean` and all files of the library that these import; the rest of the library is not needed here. One file
differs from the original, only as follows.

| File | Difference | Reason |
|---|---|---|
| `Pilots.lean`, `det_rank_one_affine` | in `prod`, `simp [mul_apply, vecMulVec_apply]; ring` is `rw [← vecMulVec_eq]; simp [vecMulVec_apply]` | the simp set of Lean v4.36.0 does not unfold `replicateCol * replicateRow` entrywise |

It starts with a one-line notice. `Model.lean` (the definitions) is identical to the original, and no statement differs.
