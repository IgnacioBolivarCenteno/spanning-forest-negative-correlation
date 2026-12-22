import ThreeVertices.GoodTables

/-! # The product of tables written out, and its algebra -/

open KGW KGW.PS

namespace Three

theorem tmul_eq (T S : Tab) : tmul T S = ![T 0 * S 14 + T 1 * S 11 + T 1 * S 12 + T 1 * S 13 + T 2 * S 7 + T 2 * S 10 + T 2 * S 13 + T 3 * S 7 + T 3 * S 10 + T 3 * S 11 + T 3 * S 12 + T 4 * S 5 + T 4 * S 6 + T 4 * S 8 + T 4 * S 9 + T 5 * S 4 + T 5 * S 10 + T 5 * S 12 + T 6 * S 4 + T 6 * S 10 + T 6 * S 11 + T 6 * S 13 + T 7 * S 2 + T 7 * S 3 + T 7 * S 8 + T 7 * S 9 + T 8 * S 4 + T 8 * S 7 + T 8 * S 12 + T 8 * S 13 + T 9 * S 4 + T 9 * S 7 + T 9 * S 11 + T 10 * S 2 + T 10 * S 3 + T 10 * S 5 + T 10 * S 6 + T 11 * S 1 + T 11 * S 3 + T 11 * S 6 + T 11 * S 9 + T 12 * S 1 + T 12 * S 3 + T 12 * S 5 + T 12 * S 8 + T 13 * S 1 + T 13 * S 2 + T 13 * S 6 + T 13 * S 8 + T 14 * S 0,
    T 1 * S 14 + T 4 * S 7 + T 4 * S 10 + T 7 * S 4 + T 7 * S 10 + T 10 * S 4 + T 10 * S 7 + T 14 * S 1,
    T 2 * S 14 + T 4 * S 11 + T 4 * S 12 + T 11 * S 4 + T 11 * S 12 + T 12 * S 4 + T 12 * S 11 + T 14 * S 2,
    T 3 * S 14 + T 4 * S 13 + T 13 * S 4 + T 14 * S 3,
    T 4 * S 14 + T 14 * S 4,
    T 5 * S 14 + T 7 * S 11 + T 7 * S 13 + T 11 * S 7 + T 11 * S 13 + T 13 * S 7 + T 13 * S 11 + T 14 * S 5,
    T 6 * S 14 + T 7 * S 12 + T 12 * S 7 + T 14 * S 6,
    T 7 * S 14 + T 14 * S 7,
    T 8 * S 14 + T 10 * S 11 + T 11 * S 10 + T 14 * S 8,
    T 9 * S 14 + T 10 * S 12 + T 10 * S 13 + T 12 * S 10 + T 12 * S 13 + T 13 * S 10 + T 13 * S 12 + T 14 * S 9,
    T 10 * S 14 + T 14 * S 10,
    T 11 * S 14 + T 14 * S 11,
    T 12 * S 14 + T 14 * S 12,
    T 13 * S 14 + T 14 * S 13,
    T 14 * S 14] := by
  funext k; fin_cases k <;> simp [tmul, mulList, at15] <;> ring

theorem tmul_ed0_right (w : ℝ) (T S : Tab) : tmul T (ed0 w S) = ed0 w (tmul T S) := by
  rw [tmul_eq, tmul_eq]; simp only [ed0, Matrix.cons_val]
  repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
  rfl

theorem tmul_ed1_right (w : ℝ) (T S : Tab) : tmul T (ed1 w S) = ed1 w (tmul T S) := by
  rw [tmul_eq, tmul_eq]; simp only [ed1, Matrix.cons_val]
  repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
  rfl

theorem tmul_ed2_right (w : ℝ) (T S : Tab) : tmul T (ed2 w S) = ed2 w (tmul T S) := by
  rw [tmul_eq, tmul_eq]; simp only [ed2, Matrix.cons_val]
  repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
  rfl

theorem tmul_ed3_right (w : ℝ) (T S : Tab) : tmul T (ed3 w S) = ed3 w (tmul T S) := by
  rw [tmul_eq, tmul_eq]; simp only [ed3, Matrix.cons_val]
  repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
  rfl

theorem tmul_ed4_right (w : ℝ) (T S : Tab) : tmul T (ed4 w S) = ed4 w (tmul T S) := by
  rw [tmul_eq, tmul_eq]; simp only [ed4, Matrix.cons_val]
  repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
  rfl

theorem tmul_ed5_right (w : ℝ) (T S : Tab) : tmul T (ed5 w S) = ed5 w (tmul T S) := by
  rw [tmul_eq, tmul_eq]; simp only [ed5, Matrix.cons_val]
  repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
  rfl

theorem tmul_ad (v : Fin 6 → ℝ) (T S : Tab) : tmul T (ad v S) = ad v (tmul T S) := by
  simp only [ad, edAll, tmul_ed0_right, tmul_ed1_right, tmul_ed2_right, tmul_ed3_right, tmul_ed4_right, tmul_ed5_right]

theorem tmul_comm' (T S : Tab) : tmul T S = tmul S T := by
  rw [tmul_eq, tmul_eq]
  repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
  rfl

theorem tmul_smul' (a b : ℝ) (T S : Tab) : tmul (a • T) (b • S) = (a * b) • tmul T S := by
  rw [tmul_eq, tmul_eq]; simp only [Matrix.smul_cons, Matrix.smul_empty, Pi.smul_apply, smul_eq_mul]
  repeat refine congrArg₂ Matrix.vecCons (by ring) ?_
  rfl

theorem tmul_14 (T S : Tab) : tmul T S 14 = T 14 * S 14 := by simp [tmul, mulList, at15]

end Three
