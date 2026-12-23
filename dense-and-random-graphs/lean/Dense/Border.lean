import Dense.Minor

/-!
# Bordered minors: Jacobi's identity and rank-two updates
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Finset Matrix

namespace Dense
universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {r : Type v} [Fintype r] [DecidableEq r]

/-- `A` bordered by the columns `B`, their transposes and the corner `C`. -/
def bord (A : Matrix ι ι ℝ) (B : Matrix ι r ℝ) (C : Matrix r r ℝ) : Matrix (ι ⊕ r) (ι ⊕ r) ℝ := fromBlocks A B Bᵀ C

@[simp] theorem bord_ll (A : Matrix ι ι ℝ) (B : Matrix ι r ℝ) (C : Matrix r r ℝ) (i j) : bord A B C (.inl i) (.inl j) = A i j := rfl
@[simp] theorem bord_lr (A : Matrix ι ι ℝ) (B : Matrix ι r ℝ) (C : Matrix r r ℝ) (i j) : bord A B C (.inl i) (.inr j) = B i j := rfl
@[simp] theorem bord_rl (A : Matrix ι ι ℝ) (B : Matrix ι r ℝ) (C : Matrix r r ℝ) (i j) : bord A B C (.inr i) (.inl j) = B j i := rfl
@[simp] theorem bord_rr (A : Matrix ι ι ℝ) (B : Matrix ι r ℝ) (C : Matrix r r ℝ) (i j) : bord A B C (.inr i) (.inr j) = C i j := rfl

theorem jacobi_aux {L h : Matrix ι ι ℝ} (hh : h * L = 1) (hL : Lᵀ = L) (hs : hᵀ = h) (B : Matrix ι r ℝ) (S : Finset ι)
    (R : Finset r) (hB : ∀ i, ∀ ρ, ρ ∉ R → B i ρ = 0) :
    h.det * pm (bord L B 0) (Sᶜ.disjSum R) = (-1) ^ R.card * pm (bord h (h * B) (Bᵀ * h * B)) (S.disjSum R) := by
  have hhL : ∀ i j, ∑ k, h i k * L j k = if i = j then 1 else 0 := by
    intro i j
    have := congrFun (congrFun hh i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← this]
    exact Finset.sum_congr rfl fun k _ => by rw [show L j k = L k j from congrFun (congrFun hL k) j]
  have hBhL : ∀ ρ j, ∑ k, (Bᵀ * h) ρ k * L j k = B j ρ := by
    intro ρ j
    have h1 : Bᵀ * h * L = Bᵀ := by rw [Matrix.mul_assoc, hh, Matrix.mul_one]
    have := congrFun (congrFun h1 ρ) j
    rw [Matrix.mul_apply] at this
    rw [← Matrix.transpose_apply B, ← this]
    exact Finset.sum_congr rfl fun k _ => by rw [show L j k = L k j from congrFun (congrFun hL k) j]
  have hBh : ∀ ρ, ρ ∉ R → ∀ k, (Bᵀ * h) ρ k = 0 := by
    intro ρ hρ k
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun i _ => by simp [hB i ρ hρ]
  have hBhB : ∀ ρ, ρ ∉ R → ∀ k, (Bᵀ * h * B) ρ k = 0 := by
    intro ρ hρ k
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun i _ => by simp [hBh ρ hρ i]
  have e1 : ∀ ρ i, (h * B) i ρ = (Bᵀ * h) ρ i := by
    intro ρ i
    have : (h * B)ᵀ = Bᵀ * h := by rw [transpose_mul, hs]
    rw [← this]; rfl
  have e2 : ∀ ρ σ, (Bᵀ * h * B) ρ σ = (Bᵀ * h * B) σ ρ := by
    intro ρ σ
    have : (Bᵀ * h * B)ᵀ = Bᵀ * h * B := by rw [transpose_mul, transpose_mul, hs, transpose_transpose, Matrix.mul_assoc]
    exact congrFun (congrFun this σ) ρ
  let H : Matrix (ι ⊕ r) (ι ⊕ r) ℝ := fromBlocks h 0 (-(Bᵀ * h)) 1
  let D : Matrix (ι ⊕ r) (ι ⊕ r) ℝ := diagonal (Sum.elim (fun _ => 1) fun ρ => if ρ ∈ R then -1 else 1)
  have key : H * (mk (bord L B 0) (Sᶜ.disjSum R))ᵀ = D * (mk (bord h (h * B) (Bᵀ * h * B)) (S.disjSum R))ᵀ := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply, Fintype.sum_sum_type]
    rcases j with j | σ
    · by_cases hj : j ∈ S
      · rcases i with i | ρ
        · simp [H, mk, bord, hj, Matrix.one_apply, show h j i = h i j from congrFun (congrFun hs i) j]
        · by_cases hρ : ρ ∈ R
          · simp [H, mk, bord, hj, hρ, Matrix.one_apply, e1]
          · simp [H, mk, bord, hj, hρ, Matrix.one_apply, e1, hBh ρ hρ]
      · rcases i with i | ρ
        · simp [H, mk, bord, hj, Matrix.one_apply, hhL, eq_comm]
        · simp [H, mk, bord, hj, Matrix.one_apply, hBhL]
    · by_cases hσ : σ ∈ R
      · rcases i with i | ρ
        · simp [H, mk, bord, hσ, Matrix.one_apply, ← Matrix.mul_apply]
          rw [hs]; exact e1 σ i
        · by_cases hρ : ρ ∈ R
          · simp [H, mk, bord, hσ, hρ, Matrix.one_apply, ← Matrix.mul_apply, e2 σ ρ]
          · simp [H, mk, bord, hσ, hρ, Matrix.one_apply, ← Matrix.mul_apply, e2 σ ρ, hBhB ρ hρ]
      · rcases i with i | ρ
        · simp [H, mk, bord, hσ, Matrix.one_apply]
        · by_cases hρ : ρ ∈ R
          · have : σ ≠ ρ := fun h => hσ (h ▸ hρ)
            simp [H, mk, bord, hσ, hρ, Matrix.one_apply, this, this.symm]
          · simp [H, mk, bord, hσ, hρ, Matrix.one_apply, eq_comm]
  have hdet := congrArg det key
  rw [det_mul, det_mul, det_transpose, det_transpose, det_fromBlocks_zero₁₂, det_one, mul_one, det_diagonal,
    Fintype.prod_sum_type] at hdet
  rw [pm, pm, hdet]
  simp [Finset.prod_ite]

/-- **Jacobi's identity with a border.** -/
theorem jacobi {L h : Matrix ι ι ℝ} (hh : h * L = 1) (hL : Lᵀ = L) (hs : hᵀ = h) (B : Matrix ι r ℝ) (S : Finset ι) (R : Finset r) :
    h.det * pm (bord L B 0) (Sᶜ.disjSum R) = (-1) ^ R.card * pm (bord h (h * B) (Bᵀ * h * B)) (S.disjSum R) := by
  obtain ⟨B', hB'⟩ : ∃ B' : Matrix ι r ℝ, ∀ i ρ, B' i ρ = if ρ ∈ R then B i ρ else 0 := ⟨fun i ρ => if ρ ∈ R then B i ρ else 0, fun _ _ => rfl⟩
  have h1 := jacobi_aux hh hL hs B' S R (fun i ρ hρ => by simp [hB', hρ])
  have h2 : pm (bord L B 0) (Sᶜ.disjSum R) = pm (bord L B' 0) (Sᶜ.disjSum R) := by
    apply pm_congr
    rintro (i | ρ) hi (j | σ) hj <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj <;> simp [hB', hi, hj]
  have h3 : pm (bord h (h * B) (Bᵀ * h * B)) (S.disjSum R) = pm (bord h (h * B') (B'ᵀ * h * B')) (S.disjSum R) := by
    apply pm_congr
    rintro (i | ρ) hi (j | σ) hj <;> simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hi hj <;>
      simp [hB', hi, hj, Matrix.mul_apply]
  rw [h2, h3, h1]

/-- Schur complement of the corner. -/
theorem pm_bord_diag (A : Matrix ι ι ℝ) (B : Matrix ι r ℝ) (c : r → ℝ) (hc : ∀ ρ, c ρ ≠ 0) (U : Finset ι) :
    pm (bord A B (diagonal c)) (U.disjSum univ) = (∏ ρ, c ρ) * pm (A - B * diagonal (fun ρ => (c ρ)⁻¹) * Bᵀ) U := by
  have h1 : mk (bord A B (diagonal c)) (U.disjSum univ) =
      fromBlocks (mk A U) (Matrix.of fun i ρ => if i ∈ U then B i ρ else 0) Bᵀ (diagonal c) := by
    ext i j
    rcases i with i | ρ <;> rcases j with j | σ <;> simp [mk, bord, Matrix.one_apply]
  have h2 : (diagonal c)⁻¹ = diagonal fun ρ => (c ρ)⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext ρ; exact inv_mul_cancel₀ (hc ρ)
  have : Invertible (diagonal c) := Matrix.invertibleOfIsUnitDet _ (by
    rw [det_diagonal]; exact (Finset.prod_ne_zero_iff.2 fun ρ _ => hc ρ).isUnit)
  rw [pm, h1, det_fromBlocks₂₂, det_diagonal, invOf_eq_nonsing_inv, h2]
  congr 2
  ext i j
  by_cases hi : i ∈ U
  · simp [mk, hi, Matrix.mul_apply, Matrix.sub_apply]
  · simp [mk, hi, Matrix.mul_apply, Matrix.sub_apply]

/-- Two rank-one updates. -/
theorem pm_two_updates (A : Matrix ι ι ℝ) (B : Matrix ι (Fin 2) ℝ) (U : Finset ι) {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    pm (A + x • vecMulVec (fun i => B i 0) (fun i => B i 0) + y • vecMulVec (fun i => B i 1) (fun i => B i 1)) U =
      pm (bord A B 0) (U.disjSum ∅) - x * pm (bord A B 0) (U.disjSum {0}) - y * pm (bord A B 0) (U.disjSum {1}) +
        x * y * pm (bord A B 0) (U.disjSum {0, 1}) := by
  have h1 := pm_bord_diag A B ![-x⁻¹, -y⁻¹] (by intro ρ; fin_cases ρ <;> simp [hx, hy]) U
  have h2 : A - B * diagonal (fun ρ => (![-x⁻¹, -y⁻¹] ρ)⁻¹) * Bᵀ =
      A + x • vecMulVec (fun i => B i 0) (fun i => B i 0) + y • vecMulVec (fun i => B i 1) (fun i => B i 1) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.sub_apply, vecMulVec_apply, Fin.sum_univ_two, diagonal_apply]
    ring
  have h3 : bord A B (diagonal ![-x⁻¹, -y⁻¹]) = bord A B 0 + (-x⁻¹) • vecMulVec (Pi.single (Sum.inr 0) 1) (Pi.single (Sum.inr 0) 1) +
      (-y⁻¹) • vecMulVec (Pi.single (Sum.inr 1) 1) (Pi.single (Sum.inr 1) 1) := by
    ext i j
    rcases i with i | ρ <;> rcases j with j | σ <;> simp [bord, vecMulVec_apply, Pi.single_apply, diagonal_apply]
    fin_cases ρ <;> fin_cases σ <;> simp
  have s0 : (U.disjSum (univ : Finset (Fin 2))).erase (Sum.inr 1) = U.disjSum {0} := by
    ext z; rcases z with i | ρ
    · simp
    · fin_cases ρ <;> simp
  have s1 : (U.disjSum (univ : Finset (Fin 2))).erase (Sum.inr 0) = U.disjSum {1} := by
    ext z; rcases z with i | ρ
    · simp
    · fin_cases ρ <;> simp
  have s2 : (U.disjSum ({0} : Finset (Fin 2))).erase (Sum.inr 0) = U.disjSum ∅ := by
    ext z; rcases z with i | ρ
    · simp
    · fin_cases ρ <;> simp
  have s3 : (univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [h2, h3, pm_diag _ (by simp), pm_diag _ (by simp), s0, s1, pm_diag _ (by simp), s2, s3] at h1
  have hp : ∏ ρ, (![-x⁻¹, -y⁻¹] : Fin 2 → ℝ) ρ = -x⁻¹ * -y⁻¹ := by simp [Fin.prod_univ_two]
  rw [s3] at hp
  rw [hp] at h1
  generalize pm (A + _ + _) U = P at h1 ⊢
  generalize pm (bord A B 0) (U.disjSum {0, 1}) = P2 at h1 ⊢
  generalize pm (bord A B 0) (U.disjSum {0}) = P0 at h1 ⊢
  generalize pm (bord A B 0) (U.disjSum {1}) = P1 at h1 ⊢
  generalize pm (bord A B 0) (U.disjSum ∅) = Pe at h1 ⊢
  field_simp at h1
  linarith

end Dense
