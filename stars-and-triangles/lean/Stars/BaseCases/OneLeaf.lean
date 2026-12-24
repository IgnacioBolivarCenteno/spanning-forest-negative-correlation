import Stars.BaseCases.OneLeafLists

/-!
# The base identity with one leaf, monomial by monomial in the bundles

The lists were written by a program; Lean checks every identity.
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem oneLeaf_coeff_0 (p q : Fin 4 → ℝ) : gapCoeff_0 (Z1 p q) = mv (oneLeafRight_0 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_0, gapCoeff_0, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_1 (p q : Fin 4 → ℝ) : gapCoeff_1 (Z1 p q) = mv (oneLeafRight_1 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_1, gapCoeff_1, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_2 (p q : Fin 4 → ℝ) : gapCoeff_2 (Z1 p q) = mv (oneLeafRight_2 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_2, gapCoeff_2, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_3 (p q : Fin 4 → ℝ) : gapCoeff_3 (Z1 p q) = mv (oneLeafRight_3 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_3, gapCoeff_3, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_4 (p q : Fin 4 → ℝ) : gapCoeff_4 (Z1 p q) = mv (oneLeafRight_4 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_4, gapCoeff_4, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_5 (p q : Fin 4 → ℝ) : gapCoeff_5 (Z1 p q) = mv (oneLeafRight_5 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_5, gapCoeff_5, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_6 (p q : Fin 4 → ℝ) : gapCoeff_6 (Z1 p q) = mv (oneLeafRight_6 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_6, gapCoeff_6, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_7 (p q : Fin 4 → ℝ) : gapCoeff_7 (Z1 p q) = mv (oneLeafRight_7 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_7, gapCoeff_7, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_8 (p q : Fin 4 → ℝ) : gapCoeff_8 (Z1 p q) = mv (oneLeafRight_8 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_8, gapCoeff_8, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_9 (p q : Fin 4 → ℝ) : gapCoeff_9 (Z1 p q) = mv (oneLeafRight_9 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_9, gapCoeff_9, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_10 (p q : Fin 4 → ℝ) : gapCoeff_10 (Z1 p q) = mv (oneLeafRight_10 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_10, gapCoeff_10, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_11 (p q : Fin 4 → ℝ) : gapCoeff_11 (Z1 p q) = mv (oneLeafRight_11 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_11, gapCoeff_11, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_12 (p q : Fin 4 → ℝ) : gapCoeff_12 (Z1 p q) = mv (oneLeafRight_12 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_12, gapCoeff_12, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_13 (p q : Fin 4 → ℝ) : gapCoeff_13 (Z1 p q) = mv (oneLeafRight_13 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_13, gapCoeff_13, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_14 (p q : Fin 4 → ℝ) : gapCoeff_14 (Z1 p q) = mv (oneLeafRight_14 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_14, gapCoeff_14, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_15 (p q : Fin 4 → ℝ) : gapCoeff_15 (Z1 p q) = mv (oneLeafRight_15 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_15, gapCoeff_15, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_16 (p q : Fin 4 → ℝ) : gapCoeff_16 (Z1 p q) = mv (oneLeafRight_16 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_16, gapCoeff_16, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_17 (p q : Fin 4 → ℝ) : gapCoeff_17 (Z1 p q) = mv (oneLeafRight_17 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_17, gapCoeff_17, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_18 (p q : Fin 4 → ℝ) : gapCoeff_18 (Z1 p q) = mv (oneLeafRight_18 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_18, gapCoeff_18, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_19 (p q : Fin 4 → ℝ) : gapCoeff_19 (Z1 p q) = mv (oneLeafRight_19 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_19, gapCoeff_19, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_20 (p q : Fin 4 → ℝ) : gapCoeff_20 (Z1 p q) = mv (oneLeafRight_20 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_20, gapCoeff_20, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_21 (p q : Fin 4 → ℝ) : gapCoeff_21 (Z1 p q) = mv (oneLeafRight_21 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_21, gapCoeff_21, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_22 (p q : Fin 4 → ℝ) : gapCoeff_22 (Z1 p q) = mv (oneLeafRight_22 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_22, gapCoeff_22, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_23 (p q : Fin 4 → ℝ) : gapCoeff_23 (Z1 p q) = mv (oneLeafRight_23 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_23, gapCoeff_23, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_24 (p q : Fin 4 → ℝ) : gapCoeff_24 (Z1 p q) = mv (oneLeafRight_24 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_24, gapCoeff_24, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff_25 (p q : Fin 4 → ℝ) : gapCoeff_25 (Z1 p q) = mv (oneLeafRight_25 (1 + tot q) (1 + tot p)) q p := by
  simp only [oneLeafRight_25, gapCoeff_25, mv, mo, Z1, tot, Matrix.cons_val]
  ring

theorem oneLeaf_coeff (E p q : Fin 4 → ℝ) : QE E (Z1 p q) = mvv (oneLeafRight E (1 + tot q) (1 + tot p)) q p := by
  rw [QE_split]
  simp only [oneLeafRight, mvv, oneLeaf_coeff_0, oneLeaf_coeff_1, oneLeaf_coeff_2, oneLeaf_coeff_3, oneLeaf_coeff_4, oneLeaf_coeff_5, oneLeaf_coeff_6, oneLeaf_coeff_7, oneLeaf_coeff_8, oneLeaf_coeff_9, oneLeaf_coeff_10,
      oneLeaf_coeff_11, oneLeaf_coeff_12, oneLeaf_coeff_13, oneLeaf_coeff_14, oneLeaf_coeff_15, oneLeaf_coeff_16, oneLeaf_coeff_17, oneLeaf_coeff_18, oneLeaf_coeff_19, oneLeaf_coeff_20, oneLeaf_coeff_21, oneLeaf_coeff_22,
      oneLeaf_coeff_23, oneLeaf_coeff_24, oneLeaf_coeff_25]
  ring

theorem base1_pf : base1_st := by
  intro p hp E q hq
  have hr := one_tot_ne hp
  have h : (fun a => valOp (([p] : List (Fin 4 → ℝ)).map Op.top) Psi (hub E q a)) = fun a =>
      mean p fun n => evv (oneLeafRight E (1 + tot q) (1 + tot p)) a n / (1 + tot p) ^ 2 := by
    funext a
    simp only [List.map_cons, List.map_nil, valOp, top1 E q a _ hr, oneLeafRight_eq]
  simp only [rhs, h, mean_div, mean_evv hq hp]
  rw [List.map_cons, List.map_nil, tabOp1 hr, poly_QE_smul, oneLeaf_coeff]
  field_simp

end Stars
