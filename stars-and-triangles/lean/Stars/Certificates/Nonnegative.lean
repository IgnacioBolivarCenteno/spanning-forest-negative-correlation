import Stars.Statements

/-!
# `sd` is nonnegative at positive semidefinite matrices
-/

open Finset Matrix
namespace Stars

/-- Cauchy's inequality for a positive semidefinite form given by its three values. -/
theorem sq_le_of_form {a b c : ℝ} (h : ∀ s t : ℝ, 0 ≤ a * s ^ 2 + 2 * b * s * t + c * t ^ 2) : b ^ 2 ≤ a * c := by
  have hd := discrim_le_zero (a := a) (b := 2 * b) (c := c) fun x => by have := h x 1; nlinarith
  unfold discrim at hd; nlinarith

theorem form_nonneg {V : Matrix (Fin 4) (Fin 4) ℝ} (hV : V.PosSemidef) (x : Fin 4 → ℝ) :
    0 ≤ ∑ i, ∑ j, x i * V i j * x j := by
  have h := hV.dotProduct_mulVec_nonneg x
  simp only [dotProduct, mulVec, star_trivial, mul_sum] at h
  simpa only [mul_assoc] using h

theorem sdet_nonneg {V : Matrix (Fin 4) (Fin 4) ℝ} (hV : V.PosSemidef) : 0 ≤ sdet V := by
  have sy : ∀ i j, V j i = V i j := fun i j => by simpa using hV.1.apply i j
  have h0 : 0 ≤ V 0 0 := hV.diag_nonneg
  have h1 : 0 ≤ V 1 1 := hV.diag_nonneg
  have h2 : 0 ≤ V 2 2 := hV.diag_nonneg
  have h3 : 0 ≤ V 3 3 := hV.diag_nonneg
  have hdet := (hV.submatrix ![(1 : Fin 4), 2, 3]).det_nonneg
  rw [det_fin_three] at hdet
  simp only [submatrix_apply, Matrix.cons_val, sy 1 2, sy 1 3, sy 2 3] at hdet
  set X := V 0 1 * V 2 3 + V 0 2 * V 1 3 - V 0 3 * V 1 2 with hX
  have hc : X ^ 2 ≤ V 0 0 * (V 1 1 * V 2 2 * V 3 3 - (V 1 1 * V 2 2 * V 3 3 - V 1 1 * V 2 3 * V 2 3 - V 1 2 * V 1 2 * V 3 3
      + V 1 2 * V 2 3 * V 1 3 + V 1 3 * V 1 2 * V 2 3 - V 1 3 * V 2 2 * V 1 3)) := by
    refine sq_le_of_form fun s t => ?_
    have h := form_nonneg hV ![s, t * V 2 3, t * V 1 3, -(t * V 1 2)]
    simp only [Fin.sum_univ_four, Matrix.cons_val, sy 0 1, sy 0 2, sy 0 3, sy 1 2, sy 1 3, sy 2 3] at h
    refine h.trans_eq ?_
    rw [hX]; ring
  have hb : X ^ 2 ≤ V 0 0 * (V 1 1 * V 2 2 * V 3 3) :=
    hc.trans (mul_le_mul_of_nonneg_left (by linarith) h0)
  have hs : (2 * X) ^ 2 ≤ (V 0 0 * V 3 3 + V 1 1 * V 2 2) ^ 2 := by
    nlinarith [sq_nonneg (V 0 0 * V 3 3 - V 1 1 * V 2 2)]
  have := abs_le_of_sq_le_sq hs (by positivity)
  unfold sdet
  linarith [le_of_abs_le this]

theorem sd_nonneg_pf : sd_nonneg_st := by
  intro w L hL
  have h : (vecMulVec w w).PosSemidef := by simpa using posSemidef_vecMulVec_self_star w
  exact sdet_nonneg (h.add hL)

end Stars
