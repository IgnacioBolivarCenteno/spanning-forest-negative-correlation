import Dense.Potential

/-!
# A spectral gap gives the two properties `Osc`

`hgap` is the Poincare inequality `λ₂ ≥ δ n`, written without eigenvalues.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix

namespace Dense
universe u
section
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem osc_of_gap {w : V → V → ℝ} (hs : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j) {M δ : ℝ} (hwM : ∀ i j, w i j ≤ M) (hdiag : ∀ i, w i i = 0)
    (hδ : 0 < δ) (hn : 2 ≤ Fintype.card V)
    (hgap : ∀ x : V → ℝ, ∑ i, x i = 0 → δ * Fintype.card V * ∑ i, x i ^ 2 ≤ ∑ i, x i * lap w x i) :
    Osc w (δ / (2 * (1 + M / δ)) * Fintype.card V) := by
  have hn2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  set n : ℝ := (Fintype.card V : ℝ) with hnd
  have hn0 : 0 < n := by linarith
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hM : 0 ≤ M := by obtain ⟨i⟩ := hne; exact (hw i i).trans (hwM i i)
  have hq : 1 ≤ 1 + M / δ := by have : 0 ≤ M / δ := by positivity
                                linarith
  have shift : ∀ (x : V → ℝ) (m : ℝ) (i : V), lap w (fun j => x j - m) i = lap w x i := fun x m i => by
    simp only [lap]; exact Finset.sum_congr rfl fun j _ => by ring
  have hdeg : ∀ i, δ * n / 2 ≤ ∑ k, w i k := by
    intro i
    let e : V → ℝ := fun j => if j = i then 1 else 0
    have s1 : ∑ j, e j = 1 := by simp [e]
    have h1 := hgap (fun j => e j - 1 / n) (by
      rw [Finset.sum_sub_distrib, s1, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hnd]; field_simp; ring)
    have h2 : ∑ j, (e j - 1 / n) ^ 2 = 1 - 1 / n := by
      have : ∀ j, (e j - 1 / n) ^ 2 = e j * (1 - 2 / n) + 1 / n ^ 2 := fun j => by simp only [e]; split_ifs <;> ring
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, ← Finset.sum_mul, s1, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hnd]
      field_simp; ring
    have h3 : ∑ j, (e j - 1 / n) * lap w (fun j => e j - 1 / n) j = ∑ k, w i k := by
      simp only [shift, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_lap hs, mul_zero, sub_zero]
      have : ∑ j, e j * lap w e j = lap w e i := by simp [e]
      rw [this]
      simp only [lap, e, if_true]
      apply Finset.sum_congr rfl; intro k _
      by_cases hk : k = i
      · subst hk; simp [hdiag]
      · simp [hk]
    rw [h2, h3] at h1
    have h4 : 1 / 2 ≤ 1 - 1 / n := by
      have : 1 / n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
      linarith
    calc δ * n / 2 = δ * n * (1 / 2) := by ring
      _ ≤ δ * n * (1 - 1 / n) := by gcongr
      _ ≤ _ := h1
  refine ⟨?_, fun i => le_trans ?_ (hdeg i)⟩
  · intro x ρ hx i k
    have hρ : 0 ≤ ρ := (abs_nonneg _).trans (hx i)
    set m := (∑ j, x j) / n with hm
    let y : V → ℝ := fun j => x j - m
    have hy0 : ∑ j, y j = 0 := by
      simp only [y]; rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hnd, hm]; field_simp; ring
    have hly : ∀ j, lap w y j = lap w x j := fun j => shift x m j
    set S := ∑ j, y j ^ 2 with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h1 := hgap y hy0
    have h2 : (∑ j, y j * lap w y j) ^ 2 ≤ S * (n * ρ ^ 2) := by
      refine (Finset.sum_mul_sq_le_sq_mul_sq univ y (lap w y)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hS0
      refine (Finset.sum_le_card_nsmul univ _ (ρ ^ 2) fun j _ => ?_).trans (le_of_eq (by rw [nsmul_eq_mul, Finset.card_univ]))
      rw [hly, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx j) 2
    have h3 : δ ^ 2 * n * S ≤ ρ ^ 2 := by
      rcases hS0.lt_or_eq with h | h
      · have h4 : (δ * n * S) ^ 2 ≤ S * (n * ρ ^ 2) := (pow_le_pow_left₀ (by positivity) h1 2).trans h2
        have h5 : (n * S) * (δ ^ 2 * n * S) ≤ (n * S) * ρ ^ 2 := by linarith
        exact le_of_mul_le_mul_left h5 (by positivity)
      · rw [← h, mul_zero]; positivity
    have pt : ∀ j, |y j| ≤ ρ / (δ / (2 * (1 + M / δ)) * n) := by
      intro j
      set d := ∑ l, w j l
      have hd := hdeg j
      have h4 : lap w y j = d * y j - ∑ l, w j l * y l := by
        simp only [lap, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
      have h5 : |∑ l, w j l * y l| ≤ M / δ * ρ := by
        apply abs_le_of_sq_le_sq _ (by positivity)
        refine (Finset.sum_mul_sq_le_sq_mul_sq univ (w j) y).trans ?_
        have h6 : ∑ l, w j l ^ 2 ≤ n * M ^ 2 :=
          (Finset.sum_le_card_nsmul univ _ (M ^ 2) fun l _ => pow_le_pow_left₀ (hw j l) (hwM j l) 2).trans (le_of_eq (by rw [nsmul_eq_mul, Finset.card_univ]))
        calc (∑ l, w j l ^ 2) * S ≤ (n * M ^ 2) * S := by gcongr
          _ = (M / δ) ^ 2 * (δ ^ 2 * n * S) := by field_simp
          _ ≤ (M / δ) ^ 2 * ρ ^ 2 := by gcongr
          _ = _ := by ring
      have h6 : d * |y j| ≤ ρ * (1 + M / δ) := by
        have d0 : 0 ≤ d := le_trans (by positivity) hd
        have : d * y j = lap w x j + ∑ l, w j l * y l := by rw [← hly, h4]; ring
        calc d * |y j| = |d * y j| := by rw [abs_mul, abs_of_nonneg d0]
          _ ≤ |lap w x j| + |∑ l, w j l * y l| := by rw [this]; exact abs_add_le _ _
          _ ≤ ρ + M / δ * ρ := add_le_add (hx j) h5
          _ = _ := by ring
      have h7 : δ * n / 2 * |y j| ≤ ρ * (1 + M / δ) := le_trans (by gcongr) h6
      rw [le_div_iff₀ (by positivity)]
      have h8 : |y j| * (δ / (2 * (1 + M / δ)) * n) = δ * n / 2 * |y j| / (1 + M / δ) := by field_simp
      rw [h8, div_le_iff₀ (by positivity)]; exact h7
    have := (abs_le.1 (pt i)).2; have := (abs_le.1 (pt k)).1
    have e : x i - x k = y i - y k := by simp only [y]; ring
    rw [e, mul_div_assoc]; linarith
  · have : δ / (2 * (1 + M / δ)) ≤ δ / 2 := by
      apply div_le_div_of_nonneg_left hδ.le (by norm_num); linarith
    calc _ ≤ δ / 2 * n := by gcongr
      _ = _ := by ring

/-- The quadratic form of a list of edges. -/
theorem quad_list (L : List (Ed V)) (x : V → ℝ) : ∑ i, x i * lap (wL L) x i = (L.map fun e => e.w * (x e.a - x e.b) ^ 2).sum := by
  induction L with
  | nil => simp [lap, wL]
  | cons e L ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    have h1 : ∀ i, x i * lap (wL (e :: L)) x i = x i * lap (wL L) x i +
        (∑ j, (if e.a = i ∧ e.b = j then e.w * x i * (x i - x j) else 0) + ∑ j, if e.a = j ∧ e.b = i then e.w * x i * (x i - x j) else 0) := by
      intro i
      rw [← Finset.sum_add_distrib]
      simp only [lap, wL, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h2 : ∑ i, ∑ j, (if e.a = i ∧ e.b = j then e.w * x i * (x i - x j) else 0) = e.w * x e.a * (x e.a - x e.b) := by
      simp [ite_and]
    have h3 : ∑ i, ∑ j, (if e.a = j ∧ e.b = i then e.w * x i * (x i - x j) else 0) = e.w * x e.b * (x e.b - x e.a) := by
      simp [ite_and]
    rw [h2, h3]; ring

end
end Dense
