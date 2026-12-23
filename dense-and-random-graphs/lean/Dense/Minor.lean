import Mathlib

/-!
# Principal minors on a fixed index type

`pm A U` is the principal minor of `A` on `U`, written as a determinant over the whole index type: the rows outside `U` are unit rows.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix

namespace Dense
universe u
variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- `A` with unit rows outside `U`. -/
def mk (A : Matrix ι ι ℝ) (U : Finset ι) : Matrix ι ι ℝ := fun i j => if i ∈ U then A i j else (1 : Matrix ι ι ℝ) i j

/-- The principal minor of `A` on `U`. -/
def pm (A : Matrix ι ι ℝ) (U : Finset ι) : ℝ := (mk A U).det

theorem pm_congr {A B : Matrix ι ι ℝ} {U : Finset ι} (h : ∀ i ∈ U, ∀ j ∈ U, A i j = B i j) : pm A U = pm B U := by
  have h0 : ∀ (A : Matrix ι ι ℝ) i, ¬ i ∈ U → ∀ j, j ∈ U → mk A U i j = 0 := by
    intro A i hi j hj
    simp only [mk, if_neg hi]
    exact Matrix.one_apply_ne (fun h => hi (h ▸ hj))
  have h1 : (toSquareBlockProp (mk A U) fun i => ¬ i ∈ U) = toSquareBlockProp (mk B U) fun i => ¬ i ∈ U := by
    ext i j
    change mk A U i j = mk B U i j
    simp only [mk, if_neg i.2]
  have h2 : (toSquareBlockProp (mk A U) fun i => i ∈ U) = toSquareBlockProp (mk B U) fun i => i ∈ U := by
    ext i j
    change mk A U i j = mk B U i j
    simp only [mk, if_pos i.2]
    exact h i i.2 j j.2
  rw [pm, pm, Matrix.twoBlockTriangular_det (mk A U) (fun i => i ∈ U) (h0 A),
    Matrix.twoBlockTriangular_det (mk B U) (fun i => i ∈ U) (h0 B), h1, h2]

@[simp] theorem pm_empty (A : Matrix ι ι ℝ) : pm A ∅ = 1 := by
  have : mk A ∅ = 1 := by ext i j; simp [mk]
  rw [pm, this, det_one]

/-- One diagonal entry changed. -/
theorem pm_diag (A : Matrix ι ι ℝ) {U : Finset ι} {x : ι} (hx : x ∈ U) (w : ℝ) :
    pm (A + w • vecMulVec (Pi.single x 1) (Pi.single x 1)) U = pm A U + w * pm A (U.erase x) := by
  have h1 : mk (A + w • vecMulVec (Pi.single x 1) (Pi.single x 1)) U =
      (mk A U).updateRow x (mk A U x + w • Pi.single x 1) := by
    ext i j
    by_cases hi : i = x
    · subst hi; simp [mk, hx, vecMulVec_apply]
    · simp [mk, hi, vecMulVec_apply]
  have h2 : (mk A U).updateRow x (Pi.single x 1) = mk A (U.erase x) := by
    ext i j
    by_cases hi : i = x
    · subst hi; simp [mk, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [mk, hi]
  rw [pm, h1, det_updateRow_add, det_updateRow_smul, h2, Matrix.updateRow_eq_self]; rfl

/-- Row and column `b` added to row and column `a`. -/
def mrg (a b : ι) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ := transvection a b 1 * A * (transvection a b 1)ᵀ

theorem mrg_apply (a b : ι) (A : Matrix ι ι ℝ) (i j : ι) : mrg a b A i j =
    A i j + (if i = a then A b j else 0) + (if j = a then A i b else 0) + if i = a ∧ j = a then A b b else 0 := by
  simp only [mrg, transvection, transpose_add, transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.add_apply, transpose_single]
  by_cases hi : i = a <;> by_cases hj : j = a <;>
    simp [hi, hj, Matrix.single_mul_apply_same, Matrix.mul_single_apply_same, Matrix.single_mul_apply_of_ne, Matrix.mul_single_apply_of_ne] <;> ring

theorem mrg_add (a b : ι) (A B : Matrix ι ι ℝ) : mrg a b (A + B) = mrg a b A + mrg a b B := by
  simp [mrg, Matrix.mul_add, Matrix.add_mul]
theorem mrg_smul (a b : ι) (w : ℝ) (A : Matrix ι ι ℝ) : mrg a b (w • A) = w • mrg a b A := by
  simp [mrg]

/-- Merging two indices of `U` keeps the minor. -/
theorem pm_mrg (A : Matrix ι ι ℝ) {U : Finset ι} {a b : ι} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
    pm (mrg a b A) U = pm A U := by
  have h1 : mk (mrg a b A) U = transvection a b 1 * mk A U * (transvection a b 1)ᵀ := by
    ext i j
    change _ = mrg a b (mk A U) i j
    by_cases hi : i ∈ U
    · rw [mrg_apply]
      simp only [mk, hi, hb, ite_true, mrg_apply]
    · have hia : i ≠ a := fun h => hi (h ▸ ha)
      have hib : i ≠ b := fun h => hi (h ▸ hb)
      rw [mrg_apply]
      simp [mk, hi, hia, hib, Matrix.one_apply]
  rw [pm, h1, det_mul, det_mul, det_transpose, det_transvection_of_ne a b hab]
  simp [pm]

/-- The incidence vector `e_a - e_b`. -/
def bv (a b : ι) : ι → ℝ := Pi.single a 1 - Pi.single b 1

/-- An edge between two indices of `U`. -/
theorem pm_edge_both (A : Matrix ι ι ℝ) {U : Finset ι} {a b : ι} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) (w : ℝ) :
    pm (A + w • vecMulVec (bv a b) (bv a b)) U = pm A U + w * pm (mrg a b A) (U.erase b) := by
  have h1 : mrg a b (vecMulVec (bv a b) (bv a b)) = vecMulVec (Pi.single b 1) (Pi.single b 1) := by
    ext i j
    rw [mrg_apply]
    simp only [vecMulVec_apply, bv, Pi.sub_apply, Pi.single_apply]
    by_cases hi : i = a <;> by_cases hj : j = a <;> by_cases hi' : i = b <;> by_cases hj' : j = b <;>
      simp_all [Ne.symm hab]
  rw [← pm_mrg _ ha hb hab, mrg_add, mrg_smul, h1, pm_diag _ hb, pm_mrg _ ha hb hab]

theorem pm_edge_left (A : Matrix ι ι ℝ) {U : Finset ι} {a b : ι} (ha : a ∈ U) (hb : b ∉ U) (w : ℝ) :
    pm (A + w • vecMulVec (bv a b) (bv a b)) U = pm A U + w * pm A (U.erase a) := by
  rw [← pm_diag A ha]
  apply pm_congr
  intro i hi j hj
  have hib : i ≠ b := fun h => hb (h ▸ hi)
  have hjb : j ≠ b := fun h => hb (h ▸ hj)
  simp [vecMulVec_apply, bv, hib, hjb]

theorem pm_edge_right (A : Matrix ι ι ℝ) {U : Finset ι} {a b : ι} (ha : a ∉ U) (hb : b ∈ U) (w : ℝ) :
    pm (A + w • vecMulVec (bv a b) (bv a b)) U = pm A U + w * pm A (U.erase b) := by
  rw [← pm_diag A hb]
  apply pm_congr
  intro i hi j hj
  have hib : i ≠ a := fun h => ha (h ▸ hi)
  have hjb : j ≠ a := fun h => ha (h ▸ hj)
  simp [vecMulVec_apply, bv, hib, hjb]

theorem pm_edge_none (A : Matrix ι ι ℝ) {U : Finset ι} {a b : ι} (ha : a ∉ U) (hb : b ∉ U) (w : ℝ) :
    pm (A + w • vecMulVec (bv a b) (bv a b)) U = pm A U := by
  apply pm_congr
  intro i hi j hj
  have hia : i ≠ a := fun h => ha (h ▸ hi)
  have hib : i ≠ b := fun h => hb (h ▸ hi)
  simp [vecMulVec_apply, bv, hia, hib]

end Dense
