import Dense.Potential

/-!
# The coefficients and the sums over sets

`|mt L S| ≤ A θ^s s!` and `|cf S| ≤ A' θ^s s!` for every `θ > 0`, and `∑_{S ⊇ P} s! (θ B / n)^s = O(n^{-|P|})`.
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix

namespace Dense
universe u
section
variable {V : Type u} [DecidableEq V]

/-- Exposure of one vertex. -/
theorem mt_insert (L : List (Ed V)) : ∀ {i : V} {S : Finset V}, i ∉ S →
    mt L (insert i S) = mt L S - ∑ j ∈ S, wL L i j * mt L (S.erase j) := by
  induction L with
  | nil => intro i S _; simp [mt, wL]
  | cons e L ih =>
    intro i S hi
    obtain ⟨u, v, w⟩ := e
    simp only [mt, wL, ih hi]
    by_cases huv : u = v
    · subst huv
      have : ∀ j ∈ S, (wL L i j + w * ((if u = i ∧ u = j then 1 else 0) + if u = j ∧ u = i then 1 else 0)) * mt L (S.erase j) =
          wL L i j * mt L (S.erase j) := by
        intro j hj
        have : ¬ (u = i ∧ u = j) := by rintro ⟨rfl, rfl⟩; exact hi hj
        have h2 : ¬ (u = j ∧ u = i) := by rintro ⟨rfl, rfl⟩; exact hi hj
        simp [this, h2]
      simp [Finset.sum_congr rfl this]
    simp only [ne_eq, huv, not_false_eq_true, true_and]
    -- the sum on the right
    have hS : ∑ j ∈ S, (wL L i j + w * ((if u = i ∧ v = j then 1 else 0) + if u = j ∧ v = i then 1 else 0)) *
        (mt L (S.erase j) - if u ∈ S.erase j ∧ v ∈ S.erase j then w * mt L (((S.erase j).erase u).erase v) else 0) =
        ∑ j ∈ S, wL L i j * mt L (S.erase j) -
        (if u ∈ S ∧ v ∈ S then w * ∑ j ∈ (S.erase u).erase v, wL L i j * mt L (((S.erase u).erase v).erase j) else 0) +
        (if u = i ∧ v ∈ S then w * mt L (S.erase v) else 0) + (if v = i ∧ u ∈ S then w * mt L (S.erase u) else 0) := by
      have e1 : ∀ j ∈ S, (wL L i j + w * ((if u = i ∧ v = j then 1 else 0) + if u = j ∧ v = i then 1 else 0)) *
          (mt L (S.erase j) - if u ∈ S.erase j ∧ v ∈ S.erase j then w * mt L (((S.erase j).erase u).erase v) else 0) =
          wL L i j * mt L (S.erase j) -
          (if j ∈ (S.erase u).erase v then (if u ∈ S ∧ v ∈ S then w * (wL L i j * mt L (((S.erase u).erase v).erase j)) else 0) else 0) +
          (if j = v then (if u = i then w * mt L (S.erase v) else 0) else 0) +
          (if j = u then (if v = i then w * mt L (S.erase u) else 0) else 0) := by
        intro j hj
        have a1 : ((S.erase j).erase u).erase v = ((S.erase u).erase v).erase j := by ext x; simp only [mem_erase]; tauto
        rw [a1]
        by_cases hju : j = u
        · subst hju
          by_cases hvi : v = i
          · subst hvi; simp [huv, Ne.symm huv, hj, hi]; ring
          · have : ¬ j = i := by rintro rfl; exact hi hj
            simp [huv, Ne.symm huv, hvi, this]
        by_cases hjv : j = v
        · subst hjv
          have : ¬ j = i := by rintro rfl; exact hi hj
          by_cases hui : u = i
          · subst hui; simp [huv, Ne.symm huv, hj, hi, this]; ring
          · simp [huv, Ne.symm huv, hui, this]
        simp [hju, hjv, Ne.symm hju, Ne.symm hjv, hj]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl e1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1
      · congr 1
        · congr 1
          rw [← Finset.sum_filter]
          have : S.filter (fun j => j ∈ (S.erase u).erase v) = (S.erase u).erase v := by
            ext x; simp only [mem_filter, mem_erase]; tauto
          rw [this]
          split_ifs with h
          · rw [Finset.mul_sum]
          · simp
        · rw [Finset.sum_ite_eq' S v]; split_ifs <;> tauto
      · rw [Finset.sum_ite_eq' S u]; split_ifs <;> tauto
    rw [hS]
    by_cases hui : u = i
    · subst hui
      have h1 : (insert u S).erase u = S := Finset.erase_insert hi
      by_cases hv : v ∈ S
      · simp [hi, hv, h1, huv, Ne.symm huv]; ring
      · simp [hi, hv, huv, Ne.symm huv]
    by_cases hvi : v = i
    · subst hvi
      have h1 : ((insert v S).erase u).erase v = S.erase u := by ext x; simp only [mem_erase, mem_insert]; grind
      by_cases hu : u ∈ S
      · simp [hi, hu, h1, huv, hui]; ring
      · simp [hi, hu, huv, hui]
    simp only [mem_insert, hui, hvi, false_or, false_and, if_false, add_zero]
    split_ifs with h
    · have h1 : ((insert i S).erase u).erase v = insert i ((S.erase u).erase v) := by
        ext x; simp only [mem_erase, mem_insert]; grind
      rw [h1, ih (by simp [hi])]; ring
    · ring

/-- `|mt|` is at most `A θ^s s!`, with `A` depending on `θ` and on the bound `M` of the weights only. -/
theorem mt_bound (M θ : ℝ) (hM : 0 ≤ M) (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ A : ℝ, 0 < A ∧
    ∀ {V : Type u} [DecidableEq V] (L : List (Ed V)), (∀ i j, |wL L i j| ≤ M) → ∀ S : Finset V,
      |mt L S| ≤ A * θ ^ S.card * S.card.factorial := by
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / θ + M / θ ^ 2)
  refine ⟨((1 + M) / θ) ^ K, by positivity, ?_⟩
  intro V _ L hw
  have hone : 1 ≤ (1 + M) / θ := by rw [le_div_iff₀ hθ]; linarith
  -- common step
  have step : ∀ (β : ℕ → ℝ), (∀ k, 0 ≤ β k) → ∀ (S : Finset V) (i : V), i ∉ S → (∀ T : Finset V, T.card ≤ S.card → |mt L T| ≤ β T.card) →
      |mt L (insert i S)| ≤ β S.card + S.card * (M * β (S.card - 1)) := by
    intro β hβ S i hi hT
    rw [mt_insert L hi]
    refine (abs_sub _ _).trans (add_le_add (hT S le_rfl) ?_)
    calc |∑ j ∈ S, wL L i j * mt L (S.erase j)| ≤ ∑ j ∈ S, |wL L i j * mt L (S.erase j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ S, M * β (S.card - 1) := Finset.sum_le_sum fun j hj => by
          rw [abs_mul]
          have h1 := hT (S.erase j) (Finset.card_le_card (Finset.erase_subset _ _))
          rw [Finset.card_erase_of_mem hj] at h1
          exact mul_le_mul (hw i j) h1 (abs_nonneg _) hM
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have crude : ∀ k, ∀ S : Finset V, S.card ≤ k → |mt L S| ≤ (1 + M) ^ S.card * S.card.factorial := by
    intro k
    induction k with
    | zero =>
      intro S hS
      have : S = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hS)
      subst this
      have : ∀ L : List (Ed V), mt L ∅ = 1 := by intro L; induction L with
        | nil => rfl
        | cons e L ih => simp [mt, ih]
      simp [this]
    | succ k ih =>
      intro S hS
      rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i, hi⟩
      · exact ih ∅ (by simp)
      have hc : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hi
      have h1 := step (fun k => (1 + M) ^ k * k.factorial) (fun k => by positivity) (S.erase i) i (by simp)
        (fun T hT => ih T (by omega))
      rw [Finset.insert_erase hi] at h1
      refine h1.trans ?_
      rw [← hc]
      generalize (S.erase i).card = m
      have h2 : (m : ℝ) * (M * ((1 + M) ^ (m - 1) * ((m - 1).factorial : ℝ))) ≤ M * (1 + M) ^ m * m.factorial := by
        rcases m with _ | m
        · simp; exact hM
        · rw [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]
          push_cast
          have : 0 ≤ M * (1 + M) ^ m * (m + 1) * m.factorial * M := by positivity
          nlinarith
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      have h3 : 0 ≤ (1 + M) ^ m * (m.factorial : ℝ) * (1 + M) * m := by positivity
      nlinarith
  have main : ∀ k, ∀ S : Finset V, S.card ≤ k → |mt L S| ≤ ((1 + M) / θ) ^ K * (θ ^ S.card * S.card.factorial) := by
    intro k
    induction k with
    | zero =>
      intro S hS
      have h0 : S.card = 0 := Nat.le_zero.1 hS
      have h1 := crude 0 S hS
      rw [h0] at h1 ⊢
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one] at h1 ⊢
      exact h1.trans (one_le_pow₀ hone)
    | succ k ih =>
      intro S hS
      by_cases hSK : S.card ≤ K
      · refine (crude _ S le_rfl).trans ?_
        have h1 : ((1 + M) / θ) ^ S.card ≤ ((1 + M) / θ) ^ K := pow_le_pow_right₀ hone hSK
        have h2 : (1 + M) ^ S.card = ((1 + M) / θ) ^ S.card * θ ^ S.card := by rw [← mul_pow, div_mul_cancel₀ _ hθ.ne']
        rw [h2, mul_assoc]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      rcases Finset.eq_empty_or_nonempty S with rfl | ⟨i, hi⟩
      · exact ih ∅ (by simp)
      have hc : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hi
      set A := ((1 + M) / θ) ^ K with hA
      have hA0 : 0 < A := by positivity
      have h1 := step (fun k => A * (θ ^ k * k.factorial)) (fun k => by positivity) (S.erase i) i (by simp)
        (fun T hT => ih T (by omega))
      rw [Finset.insert_erase hi] at h1
      refine h1.trans ?_
      have hm : K ≤ (S.erase i).card := by omega
      rw [← hc]
      generalize (S.erase i).card = m at hm
      have hKm : 1 / θ + M / θ ^ 2 ≤ m + 1 := by
        have : (K : ℝ) ≤ m := by exact_mod_cast hm
        linarith
      have h4 : θ + M ≤ (m + 1) * θ ^ 2 := by
        have := mul_le_mul_of_nonneg_right hKm (sq_nonneg θ)
        have e : (1 / θ + M / θ ^ 2) * θ ^ 2 = θ + M := by field_simp
        rwa [e] at this
      rcases m with _ | m
      · simp only [CharP.cast_eq_zero, zero_mul, add_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, zero_add, pow_one,
          Nat.factorial_one] at h4 ⊢
        have : θ ^ 2 = θ * θ := sq θ
        have h5 : 1 ≤ θ := by
          by_contra h
          push Not at h
          nlinarith
        nlinarith
      · rw [Nat.add_sub_cancel, Nat.factorial_succ (m + 1), Nat.factorial_succ m]
        push_cast at h4 ⊢
        have h5 : 0 ≤ A * θ ^ m * m.factorial * (m + 1) := by positivity
        have h6 := mul_le_mul_of_nonneg_left h4 h5
        calc A * (θ ^ (m + 1) * ((m + 1) * m.factorial)) + (m + 1) * (M * (A * (θ ^ m * m.factorial)))
            = A * θ ^ m * m.factorial * (m + 1) * (θ + M) := by ring
          _ ≤ _ := h6
          _ = _ := by ring
  intro S
  have := main _ S le_rfl
  rwa [← mul_assoc] at this

end
end Dense
