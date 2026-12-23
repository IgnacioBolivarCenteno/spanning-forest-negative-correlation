import Dense.Theorems

/-!
# The spectral gap as an inequality for vectors with sum 0

`c Σ x_i² ≤ Σ_g h_g (x_a - x_b)²` for all `x` with sum 0 says that every eigenvector with sum 0 of the Laplace matrix of the weights `h` has an eigenvalue `≥ c`.
-/

open Finset ForestCorrelations Dense Matrix
open scoped Classical
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Eigenvalue
universe u v
variable {V : Type u} {E : Type v} [Fintype V] [Fintype E] (G : Network V E) (h : E → ℝ)

/-- the Laplacian `D - A` of the weighted multigraph -/
noncomputable def L : Matrix V V ℝ := diagonal (fun i => ∑ k, wt G h i k) - Matrix.of (wt G h)

theorem one_edge (g : E) (a : V → V → ℝ) : ∑ i, ∑ j, (if Link G g i j then a i j else 0) = a (G.src g) (G.dst g) + a (G.dst g) (G.src g) := by
  have hl := G.loopless g
  have h1 : ∀ i j, (if Link G g i j then a i j else 0) =
      (if G.src g = i then (if G.dst g = j then a i j else 0) else 0) + (if G.dst g = i then (if G.src g = j then a i j else 0) else 0) := by
    intro i j
    unfold Link
    by_cases ha : G.src g = i
    · have hb : G.dst g ≠ i := fun h => hl (ha.trans h.symm)
      simp [ha, hb]
    · by_cases hb : G.dst g = i <;> simp [ha, hb]
  simp only [h1, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single (G.src g)] <;> simp +contextual [eq_comm]
  · rw [Finset.sum_eq_single (G.dst g)] <;> simp +contextual [eq_comm]

theorem wt_symm (i j : V) : wt G h i j = wt G h j i := by
  unfold wt; apply Finset.sum_congr rfl; intro g _
  exact if_congr ⟨Or.symm, Or.symm⟩ rfl rfl

theorem L_mul (x : V → ℝ) (i : V) : (L G h *ᵥ x) i = ∑ j, wt G h i j * (x i - x j) := by
  simp only [L, sub_mulVec, Pi.sub_apply, mulVec_diagonal, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  rfl

theorem quad (x : V → ℝ) : x ⬝ᵥ (L G h *ᵥ x) = ∑ g, h g * (x (G.src g) - x (G.dst g)) ^ 2 := by
  have h1 : ∀ i, x i * (L G h *ᵥ x) i = ∑ g, ∑ j, if Link G g i j then h g * (x i * (x i - x j)) else 0 := by
    intro i
    rw [L_mul, Finset.mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    unfold wt
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro g _
    split_ifs <;> ring
  unfold dotProduct
  simp only [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro g _
  rw [one_edge G g fun i j => h g * (x i * (x i - x j))]; ring

theorem L_symm : (L G h).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  ext i j
  simp only [L, transpose_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, wt_symm G h j i]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [if_neg hij, if_neg (Ne.symm hij)]

theorem L_sum (x : V → ℝ) : ∑ i, (L G h *ᵥ x) i = 0 := by
  have h1 : ∑ i, (L G h *ᵥ x) i = ∑ i, ∑ j, wt G h i j * (x i - x j) := Finset.sum_congr rfl fun i _ => L_mul G h x i
  have h2 : ∑ i, ∑ j, wt G h i j * (x i - x j) = - ∑ i, ∑ j, wt G h i j * (x i - x j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _
    rw [wt_symm G h j i]; ring
  linarith

/-- The inequality holds for all vectors with sum 0 if and only if all eigenvectors with sum 0 have eigenvalues `≥ c`. -/
theorem poincare_iff (c : ℝ) :
    (∀ x : V → ℝ, ∑ i, x i = 0 → c * ∑ i, x i ^ 2 ≤ ∑ g, h g * (x (G.src g) - x (G.dst g)) ^ 2) ↔
    ∀ (μ : ℝ) (x : V → ℝ), x ≠ 0 → ∑ i, x i = 0 → L G h *ᵥ x = μ • x → c ≤ μ := by
  have sq : ∀ x : V → ℝ, x ⬝ᵥ x = ∑ i, x i ^ 2 := fun x => Finset.sum_congr rfl fun i _ => (sq (x i)).symm
  constructor
  · intro H μ x hx hs hL
    have h1 := H x hs
    rw [← quad, hL, dotProduct_smul, sq, smul_eq_mul] at h1
    have h2 : 0 < ∑ i, x i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i, mem_univ i, by have h9 : x i ≠ 0 := hi; positivity⟩
    exact le_of_mul_le_mul_right h1 h2
  · intro H x hs
    -- `A = L - c (1 - J / n)` is positive semidefinite
    set J : Matrix V V ℝ := Matrix.of fun _ _ => (1 : ℝ) with hJ
    set n : ℝ := (Fintype.card V : ℝ) with hn
    have Jm : ∀ (y : V → ℝ) i, (J *ᵥ y) i = ∑ j, y j := fun y i => by simp [hJ, mulVec, dotProduct]
    set A : Matrix V V ℝ := L G h - c • ((1 : Matrix V V ℝ) - (1 / n) • J) with hA
    have Am : ∀ (y : V → ℝ) i, (A *ᵥ y) i = (L G h *ᵥ y) i - c * (y i - (∑ j, y j) / n) := by
      intro y i
      simp only [hA, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Jm]; ring
    have Ah : A.IsHermitian := by
      refine (L_symm G h).sub ?_
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
      ext i j; simp [hJ, Matrix.one_apply, eq_comm]
    have Asum : ∀ y : V → ℝ, ∑ i, (A *ᵥ y) i = 0 := by
      intro y
      simp only [Am, Finset.sum_sub_distrib, L_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rcases isEmpty_or_nonempty V with he | he
      · simp
      · have : n ≠ 0 := by rw [hn]; exact_mod_cast Fintype.card_ne_zero
        rw [← hn]; field_simp; ring
    have Ap : A.PosSemidef := by
      rw [Ah.posSemidef_iff_eigenvalues_nonneg]
      intro k
      set ν := Ah.eigenvalues k with hν
      by_contra hneg
      have hneg : ν < 0 := by simpa using hneg
      set y : V → ℝ := ⇑(Ah.eigenvectorBasis k) with hy
      have hAy : A *ᵥ y = ν • y := Ah.mulVec_eigenvectorBasis k
      have hys : ∑ i, y i = 0 := by
        have h1 := Asum y
        rw [hAy] at h1
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h1
        rcases mul_eq_zero.1 h1 with h2 | h2
        · exact absurd h2 hneg.ne
        · exact h2
      have hy0 : y ≠ 0 := by
        intro h0
        have h1 := Ah.eigenvectorBasis.orthonormal.ne_zero k
        apply h1; ext i; exact congrFun h0 i
      have hLy : L G h *ᵥ y = (ν + c) • y := by
        ext i
        have h1 := congrFun hAy i
        rw [Am, hys] at h1
        simp only [Pi.smul_apply, smul_eq_mul, zero_div, sub_zero] at h1 ⊢
        linarith
      have := H _ y hy0 hys hLy
      linarith
    have h1 := Ap.dotProduct_mulVec_nonneg x
    have h2 : star x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (L G h *ᵥ x) - c * ∑ i, x i ^ 2 := by
      rw [star_trivial]
      unfold dotProduct
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [Am, hs]; ring
    rw [h2, quad] at h1
    linarith
end Eigenvalue
