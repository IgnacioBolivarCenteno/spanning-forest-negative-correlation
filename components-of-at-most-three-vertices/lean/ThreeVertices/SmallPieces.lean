import ThreeVertices.GoodTables

/-! # One and two inner vertices, and two terminals that miss the same inner vertex (step 18 of `README.md`) -/

open KGW KGW.PS ForestCorrelations Finset
open scoped Classical

namespace Three

theorem Nn_iso0_add {T : Tab} (hT : Nn T) {e : ℝ} (he : 0 ≤ e) : Nn (iso0 T + e • T) := by
  have h := hT.1
  constructor
  · intro k
    have hk : 0 ≤ iso0 T k := by
      fin_cases k <;> simp only [iso0] <;> norm_num <;>
        linarith [h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10, h 11, h 12, h 13, h 14]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg hk (mul_nonneg he (h k))
  · have hk : 0 < iso0 T 14 := by
      simp only [iso0]; norm_num
      linarith [h 4, h 7, h 11, hT.2]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg hk (mul_nonneg he (h 14))

theorem one_of (hl : link_one_st) (hp : pendant_st) (a : Fin 4 → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Nn (PT ![a, 0, 0] 0) ∧ Good (PT ![a, 0, 0] 0) := by
  have hv : ∀ i, 0 ≤ (![a 1, a 2, a 3, 0, 0, 0] : Fin 6 → ℝ) i := by
    intro i; fin_cases i <;> simp [ha]
  have e := hl a 0 0 0
  have z : (![0, 0, 0, 0, 0, 0] : Fin 6 → ℝ) = 0 := by funext k; fin_cases k <;> rfl
  rw [z, ad_zero] at e
  rw [e]
  exact ⟨Nn_iso0_add (Nn_ad Nn_one hv) (ha 0), hp _ _ (Nn_ad Nn_one hv) (good_one.add_edges hv) (ha 0)⟩

theorem reduction_of (hl : link_one_st) (hh : link_hubs_st) (hp : pendant_st) (h2 : two_hubs_st) : reduction_st := by
  intro s r hn h0 h1
  have e := hh s r 0 h0 h1
  have z : (![0, 0, 0, 0, 0, 0] : Fin 6 → ℝ) = 0 := by funext k; fin_cases k <;> rfl
  rw [z, ad_zero] at e
  rw [e]
  have ha : ∀ i, 0 ≤ (![r 1, r 0, s 2 2, s 2 3] : Fin 4 → ℝ) i := by
    intro i; fin_cases i <;> simp [hn.1, hn.2]
  have hv : ∀ i, 0 ≤ (![r 2, s 0 2, s 0 3, s 1 2, s 1 3, 0] : Fin 6 → ℝ) i := by
    intro i; fin_cases i <;> simp [hn.1, hn.2]
  obtain ⟨hN, hG⟩ := one_of hl hp _ ha
  refine h2 _ _ _ (Nn_ad hN hv) (hG.add_edges hv) ?_ ?_ <;> intro i <;> fin_cases i <;> simp [hn.1]

end Three
