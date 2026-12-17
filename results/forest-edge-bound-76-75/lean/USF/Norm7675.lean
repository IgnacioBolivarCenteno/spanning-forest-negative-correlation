import Mathlib
import USF.ShiftIneq3
import USF.Const7675

/-!
# From the homogeneous class inequalities to the 76/75 bound

`W : Finset (Fin 6) → ℝ` is any vector of class weights (pairs `ab, cd, ac, ad, bc, bd` = `0..5`)
with `D = W ∅ > 0`; `W'` is the same vector seen from the exchanged terminals `(c, d, a, b)`.
Dividing every homogeneous inequality by the right power of `D` gives the hypotheses of
`USF.C7675.const_7675` with `n = nW/D`, `A = AW/D`, `B = BW/D`, `u = uW/D`, `z = W{ab}/D`,
`d = W{cd}/D`, `r0, r1` the row sums and `s0, s1` the column sums of the cross singles,
`W5 = W{ab,cd}/D`, `X = W{ac,bd}/D`, `Y = W{ad,bc}/D`.
-/

namespace USF

theorem of_scaled {L R D : ℝ} (hD : 0 < D) (k : ℕ) (h : D ^ k * L ≤ D ^ k * R) : L ≤ R :=
  le_of_mul_le_mul_left h (pow_pos hD k)

set_option maxHeartbeats 4000000 in
theorem norm_7675 (W W' : Finset (Fin 6) → ℝ)
    (hD : 0 < W ∅) (hnn : ∀ S, 0 ≤ W S)
    (e_n : nW W' = nW W) (e_A : AW W' = BW W) (e_B : BW W' = AW W) (e_u : uW W' = uW W)
    (e_z : W' (insert 0 ∅) = W (insert 1 ∅)) (e_d : W' (insert 1 ∅) = W (insert 0 ∅))
    (e_r : W' (insert 2 ∅) + W' (insert 3 ∅) = W (insert 2 ∅) + W (insert 4 ∅))
    (e_D : W' ∅ = W ∅)
    (h1B : uW W * W (insert 0 ∅) + (W ∅ + (W (insert 2 ∅) + W (insert 3 ∅))) *
      (W ∅ + (W (insert 4 ∅) + W (insert 5 ∅))) ≤ BW W * W ∅)
    (h1A : uW W * W (insert 1 ∅) + (W ∅ + (W (insert 2 ∅) + W (insert 4 ∅))) *
      (W ∅ + (W (insert 3 ∅) + W (insert 5 ∅))) ≤ AW W * W ∅)
    (h3 : ∀ m α : ℝ, 0 ≤ m → lhs3 W m ≤ rhs3 W m α)
    (h3' : ∀ m α : ℝ, 0 ≤ m → lhs3 W' m ≤ rhs3 W' m α)
    (h4 : ∀ v : ℝ, 0 ≤ v → v ≤ 2 → g4 W v * V4 W v ≤ H4 W v * K4 W v)
    (hP : W (insert 0 (insert 1 ∅)) * W ∅ ≤ W (insert 0 ∅) * W (insert 1 ∅))
    (h41 : 4 * (uW W ^ 2 + uW W * W ∅ + W ∅ ^ 2) * (nW W * uW W - AW W * BW W) ≤
      nW W * (uW W - W ∅) * W ∅ ^ 2) :
    nW W * uW W ≤ 76 / 75 * AW W * BW W := by
  set D := W ∅ with hDdef
  have hD0 : D ≠ 0 := hD.ne'
  have huW : uW W = D + W (insert 2 ∅) + W (insert 3 ∅) + W (insert 4 ∅) + W (insert 5 ∅) := by
    unfold uW; ring
  have hnW : 0 ≤ nW W := by
    unfold nW
    linarith [hnn (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅)))))),
      hnn (insert 0 (insert 2 (insert 4 ∅))), hnn (insert 0 (insert 3 (insert 5 ∅))),
      hnn (insert 1 (insert 2 (insert 3 ∅))), hnn (insert 1 (insert 4 (insert 5 ∅))),
      hnn (insert 0 (insert 1 ∅)), hnn (insert 2 (insert 5 ∅)), hnn (insert 3 (insert 4 ∅)),
      hnn (insert 0 ∅), hnn (insert 2 ∅), hnn (insert 3 ∅), hnn (insert 4 ∅), hnn (insert 5 ∅),
      hnn (insert 1 ∅), hnn ∅]
  have hu0 : 0 ≤ uW W := by
    rw [huW]; linarith [hnn (insert 2 ∅), hnn (insert 3 ∅), hnn (insert 4 ∅), hnn (insert 5 ∅)]
  have key := USF.C7675.const_7675 (nW W / D) (AW W / D) (BW W / D) (uW W / D)
    (W (insert 0 ∅) / D) (W (insert 1 ∅) / D)
    ((W (insert 2 ∅) + W (insert 3 ∅)) / D) ((W (insert 4 ∅) + W (insert 5 ∅)) / D)
    ((W (insert 2 ∅) + W (insert 4 ∅)) / D) ((W (insert 3 ∅) + W (insert 5 ∅)) / D)
    (W (insert 0 (insert 1 ∅)) / D) (W (insert 2 (insert 5 ∅)) / D) (W (insert 3 (insert 4 ∅)) / D)
    (div_nonneg hnW hD.le) (div_nonneg (hnn _) hD.le) (div_nonneg (hnn _) hD.le)
    (div_nonneg (add_nonneg (hnn _) (hnn _)) hD.le) (div_nonneg (add_nonneg (hnn _) (hnn _)) hD.le)
    (div_nonneg (add_nonneg (hnn _) (hnn _)) hD.le) (div_nonneg (add_nonneg (hnn _) (hnn _)) hD.le)
    (div_nonneg (hnn _) hD.le) (div_nonneg (hnn _) hD.le)
    (by rw [huW]; field_simp; ring) (by rw [huW]; field_simp; ring)
    (by
      apply of_scaled hD 2
      rw [show D ^ 2 * (uW W / D * (W (insert 0 ∅) / D) + (1 + (W (insert 2 ∅) + W (insert 3 ∅)) / D) *
          (1 + (W (insert 4 ∅) + W (insert 5 ∅)) / D)) = uW W * W (insert 0 ∅) +
          (D + (W (insert 2 ∅) + W (insert 3 ∅))) * (D + (W (insert 4 ∅) + W (insert 5 ∅))) by
          field_simp,
        show D ^ 2 * (BW W / D) = BW W * D by field_simp]
      exact h1B)
    (by
      apply of_scaled hD 2
      rw [show D ^ 2 * (uW W / D * (W (insert 1 ∅) / D) + (1 + (W (insert 2 ∅) + W (insert 4 ∅)) / D) *
          (1 + (W (insert 3 ∅) + W (insert 5 ∅)) / D)) = uW W * W (insert 1 ∅) +
          (D + (W (insert 2 ∅) + W (insert 4 ∅))) * (D + (W (insert 3 ∅) + W (insert 5 ∅))) by
          field_simp,
        show D ^ 2 * (AW W / D) = AW W * D by field_simp]
      exact h1A)
    (by
      intro m α hm _ _ _
      apply of_scaled hD 2
      have h := h3 m α hm
      unfold lhs3 rhs3 Q3 P03 DD3 at h
      rw [← hDdef] at h
      have e1 : D ^ 2 * (nW W / D * (1 + m) * (uW W / D + 1 - m * (uW W / D + 3))) =
          nW W * (1 + m) * (uW W + D - m * (uW W + 3 * D)) := by field_simp
      rw [e1]
      refine le_of_le_of_eq h ?_
      field_simp
      ring)
    (by
      intro m α hm _ _ _
      apply of_scaled hD 2
      have h := h3' m α hm
      unfold lhs3 rhs3 Q3 P03 DD3 at h
      rw [e_n, e_A, e_B, e_u, e_z, e_d, e_r, e_D] at h
      have e1 : D ^ 2 * (nW W / D * (1 + m) * (uW W / D + 1 - m * (uW W / D + 3))) =
          nW W * (1 + m) * (uW W + D - m * (uW W + 3 * D)) := by field_simp
      rw [e1]
      refine le_of_le_of_eq h ?_
      rw [huW]
      field_simp
      ring)
    (by
      intro v hv0 hv2
      apply of_scaled hD 2
      rw [mul_zero]
      have h := h4 v hv0 hv2
      unfold g4 H4 K4 V4 at h
      rw [← hDdef] at h
      have e : D ^ 2 * (((2 * v - 16) * (AW W / D) + 4 * (W (insert 1 ∅) / D) + 5 * (uW W / D) + 3) *
          ((2 * v - 16) * (BW W / D) + 4 * (W (insert 0 ∅) / D) + 5 * (uW W / D) + 3) -
          ((v - 16) * (nW W / D) + 6 * (AW W / D + BW W / D) +
            4 * (W (insert 1 ∅) / D + W (insert 0 ∅) / D) + 8 * (W (insert 0 (insert 1 ∅)) / D) -
            4 * (W (insert 2 (insert 5 ∅)) / D + W (insert 3 (insert 4 ∅)) / D) + 2 - 2 * (uW W / D)) *
          ((3 * (uW W / D) + 1) * v - 16 * (uW W / D))) =
          ((2 * v - 16) * AW W + 4 * W (insert 1 ∅) + 5 * uW W + 3 * D) *
            ((2 * v - 16) * BW W + 4 * W (insert 0 ∅) + 5 * uW W + 3 * D) -
          ((v - 16) * nW W + 6 * (AW W + BW W) + 4 * (W (insert 1 ∅) + W (insert 0 ∅)) +
            8 * W (insert 0 (insert 1 ∅)) - 4 * (W (insert 2 (insert 5 ∅)) + W (insert 3 (insert 4 ∅)))
            + 2 * D - 2 * uW W) * ((3 * uW W + D) * v - 16 * uW W) := by
        field_simp
      rw [e]
      linarith)
    (by
      apply of_scaled hD 2
      rw [show D ^ 2 * (W (insert 0 (insert 1 ∅)) / D) = W (insert 0 (insert 1 ∅)) * D by field_simp,
        show D ^ 2 * (W (insert 0 ∅) / D * (W (insert 1 ∅) / D)) = W (insert 0 ∅) * W (insert 1 ∅) by
          field_simp]
      exact hP)
    (by
      intro _
      apply of_scaled hD 5
      have e1 : D ^ 5 * (4 * (uW W / D) * ((uW W / D) ^ 2 + uW W / D + 1) *
          (nW W / D * (uW W / D) - AW W / D * (BW W / D))) =
          uW W * (4 * (uW W ^ 2 + uW W * D + D ^ 2) * (nW W * uW W - AW W * BW W)) := by
        field_simp
      have e2 : D ^ 5 * ((uW W / D - 1) * (nW W / D * (uW W / D))) =
          uW W * (nW W * (uW W - D) * D ^ 2) := by
        field_simp
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left h41 hu0)
  have hfin : D ^ 2 * (nW W / D * (uW W / D)) ≤ D ^ 2 * (76 / 75 * (AW W / D) * (BW W / D)) :=
    mul_le_mul_of_nonneg_left key (sq_nonneg D)
  have l1 : D ^ 2 * (nW W / D * (uW W / D)) = nW W * uW W := by field_simp
  have l2 : D ^ 2 * (76 / 75 * (AW W / D) * (BW W / D)) = 76 / 75 * AW W * BW W := by field_simp
  linarith

end USF

#print axioms USF.norm_7675
