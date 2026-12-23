import Dense.Resid

/-!
# The bound of the remainder in which both marked edges move
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix Equiv

namespace Dense
universe u
section
variable {V : Type u} [DecidableEq V] [Fintype V]
variable {L : List (Ed V)} {p : V → ℝ} {A : Matrix (V ⊕ Fin 2) (V ⊕ Fin 2) ℝ} {B D M P A0 : ℝ}

theorem om_gen (H : Ctx L p A B D M P A0) {τ : Type*} [Fintype τ] [DecidableEq τ] (m : Finset V → Finset τ) (pts : τ → Finset V)
    (h : ∀ S t, t ∈ m S ↔ pts t ⊆ S) (hc : ∀ t, (pts t).card ≤ 4) (g : τ → ℝ) (hg : ∀ t, 0 ≤ g t) :
    ∑ S : Finset V, om S * ∑ t ∈ m S, g t ≤ ∑ t, g t * (48 * nu V ^ (pts t).card) := by
  have h1 : ∀ S : Finset V, om S * ∑ t ∈ m S, g t = ∑ t, g t * (if pts t ⊆ S then om S else 0) := by
    intro S
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (m S))]
    · exact Finset.sum_congr rfl fun t ht => by rw [if_pos ((h S t).1 ht)]; ring
    · intro t _ ht; rw [if_neg fun h' => ht ((h S t).2 h'), mul_zero]
  rw [Finset.sum_congr rfl fun S _ => h1 S, Finset.sum_comm]
  apply Finset.sum_le_sum; intro t _
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (om_sum H _ (hc t)) (hg t)

/-- Indicator of equality. -/
def eq1 (x y : V) : ℝ := if x = y then 1 else 0
theorem eq1_nonneg (x y : V) : 0 ≤ eq1 x y := by unfold eq1; split_ifs <;> norm_num
theorem sum_eq1 (g : V → ℝ) (y : V) : ∑ x, g x * eq1 x y = g y := by
  rw [Finset.sum_eq_single y] <;> simp +contextual [eq1]

theorem four_sum (α γ : V → ℝ) (c : ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, α j * α i * γ l * γ k * (eq1 j k * eq1 l i + c * (eq1 j k + eq1 l i + eq1 l k) + c ^ 2) =
      (∑ i, α i * γ i) ^ 2 + c * (2 * ((∑ i, α i) * (∑ i, γ i) * ∑ i, α i * γ i) + (∑ i, α i) ^ 2 * ∑ i, γ i ^ 2) +
        c ^ 2 * ((∑ i, α i) ^ 2 * (∑ i, γ i) ^ 2) := by
  have e : ∀ i j k l, α j * α i * γ l * γ k * (eq1 j k * eq1 l i + c * (eq1 j k + eq1 l i + eq1 l k) + c ^ 2) =
      γ l * eq1 l i * (α j * α i * γ k * eq1 j k) + γ l * (c * (α j * α i * γ k * eq1 j k)) + γ l * eq1 l i * (c * (α j * α i * γ k)) +
      γ l * eq1 l k * (c * (α j * α i * γ k)) + γ l * (c ^ 2 * (α j * α i * γ k)) := fun i j k l => by ring
  have e1 : ∀ i j k, ∑ l, α j * α i * γ l * γ k * (eq1 j k * eq1 l i + c * (eq1 j k + eq1 l i + eq1 l k) + c ^ 2) =
      γ i * (α j * α i * γ k * eq1 j k) + (∑ l, γ l) * (c * (α j * α i * γ k * eq1 j k)) + γ i * (c * (α j * α i * γ k)) +
      γ k * (c * (α j * α i * γ k)) + (∑ l, γ l) * (c ^ 2 * (α j * α i * γ k)) := fun i j k => by
    rw [Finset.sum_congr rfl fun l _ => e i j k l]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, sum_eq1]
  simp only [e1]
  have e2 : ∀ i k, ∑ j, (γ i * (α j * α i * γ k * eq1 j k) + (∑ l, γ l) * (c * (α j * α i * γ k * eq1 j k)) + γ i * (c * (α j * α i * γ k)) +
      γ k * (c * (α j * α i * γ k)) + (∑ l, γ l) * (c ^ 2 * (α j * α i * γ k))) =
      (α i * γ i) * (α k * γ k) + (∑ l, γ l) * c * α i * (α k * γ k) + c * (∑ j, α j) * (α i * γ i) * γ k + c * (∑ j, α j) * α i * γ k ^ 2 +
      (∑ l, γ l) * c ^ 2 * (∑ j, α j) * α i * γ k := by
    intro i k
    have : ∀ j, (γ i * (α j * α i * γ k * eq1 j k) + (∑ l, γ l) * (c * (α j * α i * γ k * eq1 j k)) + γ i * (c * (α j * α i * γ k)) +
      γ k * (c * (α j * α i * γ k)) + (∑ l, γ l) * (c ^ 2 * (α j * α i * γ k))) =
      α j * eq1 j k * (α i * γ i * γ k + (∑ l, γ l) * c * α i * γ k) + α j * (c * (α i * γ i) * γ k + c * α i * γ k ^ 2 + (∑ l, γ l) * c ^ 2 * α i * γ k) :=
      fun j => by ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_eq1]; ring
  have e3 : ∀ i, ∑ j, ∑ k, (γ i * (α j * α i * γ k * eq1 j k) + (∑ l, γ l) * (c * (α j * α i * γ k * eq1 j k)) + γ i * (c * (α j * α i * γ k)) +
      γ k * (c * (α j * α i * γ k)) + (∑ l, γ l) * (c ^ 2 * (α j * α i * γ k))) =
      (α i * γ i) * (∑ k, α k * γ k) + (∑ l, γ l) * c * α i * (∑ k, α k * γ k) + c * (∑ j, α j) * (α i * γ i) * (∑ k, γ k) + c * (∑ j, α j) * α i * (∑ k, γ k ^ 2) +
      (∑ l, γ l) * c ^ 2 * (∑ j, α j) * α i * (∑ k, γ k) := by
    intro i
    rw [Finset.sum_comm, Finset.sum_congr rfl fun k _ => e2 i k]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => e3 i]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

theorem two_sum (α γ : V → ℝ) (c : ℝ) : ∑ i, ∑ l, α i * γ l * (eq1 l i + c) = (∑ i, α i * γ i) + c * ((∑ i, α i) * ∑ i, γ i) := by
  have e1 : ∀ i, ∑ l, α i * γ l * (eq1 l i + c) = α i * γ i + c * α i * ∑ l, γ l := fun i => by
    have : ∀ l, α i * γ l * (eq1 l i + c) = γ l * eq1 l i * α i + γ l * (c * α i) := fun l => by ring
    rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_eq1]; ring
  rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; ring

theorem q_bound {ν : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) {i j k l : V} (hij : i ≠ j) (hik : i ≠ k) (hjl : j ≠ l) :
    ν ^ (({j, l} : Finset V) \ {i, k}).card * ν ^ (({j, l} : Finset V) \ {i, k}).card ≤
      eq1 j k * eq1 l i + ν ^ 2 * (eq1 j k + eq1 l i + eq1 l k) + (ν ^ 2) ^ 2 := by
  set q := (({j, l} : Finset V) \ {i, k}).card with hq
  have e0 := eq1_nonneg j k; have e1 := eq1_nonneg l i; have e2 := eq1_nonneg l k
  rw [← pow_add]
  have p2 : 0 ≤ ν ^ 2 := by positivity
  have p4 : 0 ≤ (ν ^ 2) ^ 2 := by positivity
  have one : ν ^ (q + q) ≤ 1 := pow_le_one₀ hν hν1
  by_cases h1 : j = k
  · by_cases h2 : l = i
    · have a : eq1 j k = 1 := by simp [eq1, h1]
      have b : eq1 l i = 1 := by simp [eq1, h2]
      rw [a, b] at *
      nlinarith [mul_nonneg p2 e2]
    · have hq1 : 1 ≤ q := Finset.card_pos.2 ⟨l, by simp [h2]; exact fun h => hjl (h1.trans h.symm)⟩
      have a : eq1 j k = 1 := by simp [eq1, h1]
      have : ν ^ (q + q) ≤ ν ^ 2 := pow_le_pow_of_le_one hν hν1 (by omega)
      rw [a] at *
      nlinarith [mul_nonneg p2 e2, mul_nonneg p2 e1]
  · have hq1 : 1 ≤ q := Finset.card_pos.2 ⟨j, by simp [h1, hij.symm]⟩
    have h22 : ν ^ (q + q) ≤ ν ^ 2 := pow_le_pow_of_le_one hν hν1 (by omega)
    by_cases h2 : l = i
    · have b : eq1 l i = 1 := by simp [eq1, h2]
      rw [b] at *
      nlinarith [mul_nonneg p2 e2, mul_nonneg p2 e0]
    · by_cases h3 : l = k
      · have b : eq1 l k = 1 := by simp [eq1, h3]
        rw [b] at *
        nlinarith [mul_nonneg p2 e1, mul_nonneg p2 e0, mul_nonneg e0 e1]
      · have : ({j, l} : Finset V) \ {i, k} = {j, l} := by
          rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
          intro z; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> simp [h1, h2, h3, hij.symm]
        have hq2 : q = 2 := by rw [hq, this, Finset.card_pair hjl]
        rw [hq2, show ν ^ (2 + 2) = (ν ^ 2) ^ 2 by ring]
        have := mul_nonneg e0 e1
        have := mul_nonneg p2 (add_nonneg (add_nonneg e0 e1) e2)
        linarith

theorem q_bound2 {ν : ℝ} (hν : 0 ≤ ν) (hν1 : ν ≤ 1) (i l : V) :
    ν ^ (({l} : Finset V) \ {i}).card * ν ^ (({l} : Finset V) \ {i}).card ≤ eq1 l i + ν ^ 2 := by
  by_cases h : l = i
  · subst h; simp [eq1]; positivity
  · have : ({l} : Finset V) \ {i} = {l} := by
      rw [Finset.sdiff_eq_self_iff_disjoint]; simpa using h
    rw [this]; simp [eq1, h]; rw [sq]

noncomputable def Kr (B D A0 W : ℝ) : ℝ := 48 * A0 * (1 + D) ^ 2 * (W ^ 2 + 2 * B ^ 2 * W + 2 * B ^ 4 + 2 * (W + B ^ 2))

/-- **The bound.** -/
theorem rho_le (H : Ctx L p A B D M P A0) {W : ℝ} (hW : 0 ≤ W) (hag : ∑ i, ua A 0 i * ua A 1 i ≤ W * nu V ^ 3) :
    |rho L p A| ≤ Kr B D A0 W * (nu V ^ 6 + |A (.inr 0) (.inr 1)| * nu V ^ 3) := by
  have hν := H.nu_pos; have hν1 := H.nu_le; have hA0 := H.hA0; have hB := H.hB; have hD := H.hD; have hb := H.b_pos
  set K := |A (.inr 0) (.inr 1)| with hK
  have hK0 : 0 ≤ K := abs_nonneg _
  set α := ua A 0
  set γ := ua A 1
  have α0 : ∀ i, 0 ≤ α i := ua_nonneg 0
  have γ0 : ∀ i, 0 ≤ γ i := ua_nonneg 1
  set ν := nu V with hνd
  let g4 : V × V × V × V → ℝ := fun t => if t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 then
    α t.2.1 * α t.1 * γ t.2.2.2 * γ t.2.2.1 * (1 + D) ^ 2 * ν ^ (({t.2.1, t.2.2.2} : Finset V) \ {t.1, t.2.2.1}).card else 0
  let g2 : V × V → ℝ := fun t => ν * K * (α t.1 * γ t.2 + γ t.1 * α t.2) * (1 + D) ^ 2 * ν ^ (({t.2} : Finset V) \ {t.1}).card
  have g40 : ∀ t, 0 ≤ g4 t := fun t => by
    have := α0 t.2.1; have := α0 t.1; have := γ0 t.2.2.2; have := γ0 t.2.2.1
    simp only [g4]; split_ifs <;> positivity
  have g20 : ∀ t, 0 ≤ g2 t := fun t => by
    have := α0 t.2; have := α0 t.1; have := γ0 t.2; have := γ0 t.1
    simp only [g2]; positivity
  -- one set
  have step : ∀ S : Finset V, ν ^ 2 * |co 2 p L S * Rs2 A (.inr 0) (.inr 1) (S.disjSum ∅)| ≤
      A0 * (om S * ∑ t ∈ S ×ˢ S ×ˢ S ×ˢ S, g4 t) + A0 * (om S * ∑ t ∈ S ×ˢ S, g2 t) := by
    intro S
    have n4 : 0 ≤ ∑ t ∈ S ×ˢ S ×ˢ S ×ˢ S, g4 t := Finset.sum_nonneg fun t _ => g40 t
    have n2 : 0 ≤ ∑ t ∈ S ×ˢ S, g2 t := Finset.sum_nonneg fun t _ => g20 t
    have h1 : |ν ^ 2 * Rs2 A (.inr 0) (.inr 1) (S.disjSum ∅)| ≤
        ((∑ t ∈ S ×ˢ S ×ˢ S ×ˢ S, g4 t) + ∑ t ∈ S ×ˢ S, g2 t) * (((S.card : ℝ) + 2) ^ 2 * (B * ν) ^ S.card) := by
      have h2 := rs2_cover (A := A) (U0 := S.disjSum ∅) (x := .inr 0) (y := .inr 1) (by simp) (by simp) (by simp)
      simp only [Finset.sum_disjSum, Finset.sum_empty, add_zero] at h2
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ν ^ 2)]
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
      rw [mul_add, mul_add, add_mul, add_assoc]
      refine add_le_add ?_ ?_
      · simp only [Finset.sum_product, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun l hl => ?_
        by_cases hc : i ≠ j ∧ i ≠ k ∧ j ≠ l
        · have hc' : (Sum.inl i : V ⊕ Fin 2) ≠ .inl j ∧ (Sum.inl i : V ⊕ Fin 2) ≠ .inl k ∧ (Sum.inl j : V ⊕ Fin 2) ≠ .inl l := by simpa using hc
          rw [if_pos hc']
          simp only [g4, if_pos hc]
          exact weightPC H S hi hj hk hl hc.1 hc.2.1 hc.2.2
        · have hc' : ¬ ((Sum.inl i : V ⊕ Fin 2) ≠ .inl j ∧ (Sum.inl i : V ⊕ Fin 2) ≠ .inl k ∧ (Sum.inl j : V ⊕ Fin 2) ≠ .inl l) := by simpa using hc
          rw [if_neg hc']
          simp only [g4, if_neg hc]; simp
      · simp only [Finset.sum_product, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun l hl => ?_
        have a1 := weightPA H S (ρ := 0) (τ := 1) (by simp) hi hl
        have a2 := weightPA H S (ρ := 1) (τ := 0) (by simp) hi hl
        rw [Finset.insert_comm] at a2
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        refine (add_le_add a1 a2).trans (le_of_eq ?_)
        simp only [g2]; ring
    have h3 := co_mul H (r := 2) (by norm_num) (S := S) (S' := S) (by omega) (by omega) (add_nonneg n4 n2) (k := 2) (by norm_num) h1
    calc _ = |co 2 p L S * (ν ^ 2 * Rs2 A (.inr 0) (.inr 1) (S.disjSum ∅))| := by
          rw [show co 2 p L S * (ν ^ 2 * Rs2 A (.inr 0) (.inr 1) (S.disjSum ∅)) = ν ^ 2 * (co 2 p L S * Rs2 A (.inr 0) (.inr 1) (S.disjSum ∅)) by ring,
            abs_mul (ν ^ 2), abs_of_nonneg (by positivity : (0 : ℝ) ≤ ν ^ 2)]
      _ ≤ _ := h3
      _ = _ := by ring
  -- the sum
  have tot : ν ^ 2 * |rho L p A| ≤ A0 * ∑ t, g4 t * (48 * ν ^ ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset V).card) +
      A0 * ∑ t, g2 t * (48 * ν ^ ({t.1, t.2} : Finset V).card) := by
    calc _ ≤ ν ^ 2 * ∑ S : Finset V, |co 2 p L S * Rs2 A (.inr 0) (.inr 1) (S.disjSum ∅)| := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S : Finset V, (A0 * (om S * ∑ t ∈ S ×ˢ S ×ˢ S ×ˢ S, g4 t) + A0 * (om S * ∑ t ∈ S ×ˢ S, g2 t)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun S _ => step S
      _ = A0 * (∑ S : Finset V, om S * ∑ t ∈ S ×ˢ S ×ˢ S ×ˢ S, g4 t) + A0 * ∑ S : Finset V, (om S * ∑ t ∈ S ×ˢ S, g2 t) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ _ := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ hA0) (mul_le_mul_of_nonneg_left ?_ hA0)
          · refine om_gen H (fun S => S ×ˢ S ×ˢ S ×ˢ S) (fun t => {t.1, t.2.1, t.2.2.1, t.2.2.2}) ?_ (fun t => Finset.card_le_four) g4 g40
            rintro S ⟨i, j, k, l⟩
            simp [Finset.insert_subset_iff]
          · refine om_gen H (fun S => S ×ˢ S) (fun t => {t.1, t.2}) ?_ (fun t => Finset.card_le_two.trans (by norm_num)) g2 g20
            rintro S ⟨i, l⟩
            simp [Finset.insert_subset_iff]
  have b4 : ∑ t, g4 t * (48 * ν ^ ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset V).card) ≤ 48 * (1 + D) ^ 2 * ν ^ 2 *
      ∑ i, ∑ j, ∑ k, ∑ l, α j * α i * γ l * γ k * (eq1 j k * eq1 l i + ν ^ 2 * (eq1 j k + eq1 l i + eq1 l k) + (ν ^ 2) ^ 2) := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
    have c0 : 0 ≤ α j * α i * γ l * γ k := by have := α0 j; have := α0 i; have := γ0 l; have := γ0 k; positivity
    have e0 := eq1_nonneg j k; have e1 := eq1_nonneg l i; have e2 := eq1_nonneg l k
    by_cases hc : i ≠ j ∧ i ≠ k ∧ j ≠ l
    · simp only [g4, if_pos hc]
      have hcard : ({i, j, k, l} : Finset V).card = 2 + (({j, l} : Finset V) \ {i, k}).card := by
        have : ({i, j, k, l} : Finset V) = {i, k} ∪ (({j, l} : Finset V) \ {i, k}) := by
          ext x; simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]; tauto
        rw [this, Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.card_pair hc.2.1]
      rw [hcard, pow_add]
      have := q_bound hν.le hν1 hc.1 hc.2.1 hc.2.2
      calc _ = 48 * (1 + D) ^ 2 * ν ^ 2 * (α j * α i * γ l * γ k * (ν ^ (({j, l} : Finset V) \ {i, k}).card * ν ^ (({j, l} : Finset V) \ {i, k}).card)) := by ring
        _ ≤ _ := by gcongr
    · simp only [g4, if_neg hc, zero_mul]; positivity
  have b2 : ∑ t, g2 t * (48 * ν ^ ({t.1, t.2} : Finset V).card) ≤ 48 * (1 + D) ^ 2 * ν ^ 2 * K *
      ((∑ i, ∑ l, α i * γ l * (eq1 l i + ν ^ 2)) + ∑ i, ∑ l, γ i * α l * (eq1 l i + ν ^ 2)) := by
    simp only [Fintype.sum_prod_type, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
    have c0 : 0 ≤ α i * γ l + γ i * α l := by have := α0 l; have := α0 i; have := γ0 l; have := γ0 i; positivity
    simp only [g2]
    have hcard : ({i, l} : Finset V).card = 1 + (({l} : Finset V) \ {i}).card := by
      have : ({i, l} : Finset V) = {i} ∪ (({l} : Finset V) \ {i}) := by
        ext x; simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]; tauto
      rw [this, Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.card_singleton]
    rw [hcard, pow_add]
    have := q_bound2 hν.le hν1 i l
    calc _ = 48 * (1 + D) ^ 2 * ν ^ 2 * K * ((α i * γ l + γ i * α l) * (ν ^ (({l} : Finset V) \ {i}).card * ν ^ (({l} : Finset V) \ {i}).card)) := by ring
      _ ≤ 48 * (1 + D) ^ 2 * ν ^ 2 * K * ((α i * γ l + γ i * α l) * (eq1 l i + ν ^ 2)) := by gcongr
      _ = _ := by ring
  rw [four_sum] at b4
  rw [two_sum, two_sum] at b2
  have sα := ua_sum H 0
  have sγ := ua_sum H 1
  change ∑ i, α i ≤ B * ν at sα
  change ∑ i, γ i ≤ B * ν at sγ
  have tα : 0 ≤ ∑ i, α i := Finset.sum_nonneg fun i _ => α0 i
  have tγ : 0 ≤ ∑ i, γ i := Finset.sum_nonneg fun i _ => γ0 i
  have tαγ : 0 ≤ ∑ i, α i * γ i := Finset.sum_nonneg fun i _ => mul_nonneg (α0 i) (γ0 i)
  have sqγ : ∑ i, γ i ^ 2 ≤ (B * ν) ^ 2 := by
    have := pq_nonneg γ0 univ
    unfold pq at this
    calc _ ≤ (∑ i, γ i) ^ 2 := by linarith
      _ ≤ _ := by gcongr
  have sqγ0 : 0 ≤ ∑ i, γ i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have eγα : ∑ i, γ i * α i = ∑ i, α i * γ i := Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [eγα] at b2
  have fin4 : (∑ i, α i * γ i) ^ 2 + ν ^ 2 * (2 * ((∑ i, α i) * (∑ i, γ i) * ∑ i, α i * γ i) + (∑ i, α i) ^ 2 * ∑ i, γ i ^ 2) +
      (ν ^ 2) ^ 2 * ((∑ i, α i) ^ 2 * (∑ i, γ i) ^ 2) ≤ (W ^ 2 + 2 * B ^ 2 * W + 2 * B ^ 4) * ν ^ 6 := by
    calc _ ≤ (W * ν ^ 3) ^ 2 + ν ^ 2 * (2 * ((B * ν) * (B * ν) * (W * ν ^ 3)) + (B * ν) ^ 2 * (B * ν) ^ 2) + (ν ^ 2) ^ 2 * ((B * ν) ^ 2 * (B * ν) ^ 2) := by gcongr
      _ = (W ^ 2 + B ^ 4) * ν ^ 6 + 2 * B ^ 2 * W * ν ^ 7 + B ^ 4 * ν ^ 8 := by ring
      _ ≤ (W ^ 2 + B ^ 4) * ν ^ 6 + 2 * B ^ 2 * W * ν ^ 6 + B ^ 4 * ν ^ 6 := by
          have h7 : ν ^ 7 ≤ ν ^ 6 := pow_le_pow_of_le_one hν.le hν1 (by norm_num)
          have h8 : ν ^ 8 ≤ ν ^ 6 := pow_le_pow_of_le_one hν.le hν1 (by norm_num)
          gcongr
      _ = _ := by ring
  have fin2 : ((∑ i, α i * γ i) + ν ^ 2 * ((∑ i, α i) * ∑ i, γ i)) + ((∑ i, α i * γ i) + ν ^ 2 * ((∑ i, γ i) * ∑ i, α i)) ≤ 2 * (W + B ^ 2) * ν ^ 3 := by
    calc _ ≤ (W * ν ^ 3 + ν ^ 2 * ((B * ν) * (B * ν))) + (W * ν ^ 3 + ν ^ 2 * ((B * ν) * (B * ν))) := by gcongr
      _ = 2 * W * ν ^ 3 + 2 * B ^ 2 * ν ^ 4 := by ring
      _ ≤ 2 * W * ν ^ 3 + 2 * B ^ 2 * ν ^ 3 := by
          have h7 : ν ^ 4 ≤ ν ^ 3 := pow_le_pow_of_le_one hν.le hν1 (by norm_num)
          gcongr
      _ = _ := by ring
  have last : ν ^ 2 * |rho L p A| ≤ ν ^ 2 * (Kr B D A0 W * (ν ^ 6 + K * ν ^ 3)) := by
    calc _ ≤ A0 * (48 * (1 + D) ^ 2 * ν ^ 2 * ((W ^ 2 + 2 * B ^ 2 * W + 2 * B ^ 4) * ν ^ 6)) +
          A0 * (48 * (1 + D) ^ 2 * ν ^ 2 * K * (2 * (W + B ^ 2) * ν ^ 3)) := by
          refine tot.trans (add_le_add (mul_le_mul_of_nonneg_left (b4.trans ?_) hA0) (mul_le_mul_of_nonneg_left (b2.trans ?_) hA0))
          · exact mul_le_mul_of_nonneg_left fin4 (by positivity)
          · exact mul_le_mul_of_nonneg_left fin2 (by positivity)
      _ ≤ _ := by
          have z1 : 0 ≤ ν ^ 2 * (48 * A0 * (1 + D) ^ 2) * (2 * (W + B ^ 2)) * ν ^ 6 := by positivity
          have z2 : 0 ≤ ν ^ 2 * (48 * A0 * (1 + D) ^ 2) * (W ^ 2 + 2 * B ^ 2 * W + 2 * B ^ 4) * (K * ν ^ 3) := by positivity
          unfold Kr
          linarith
  exact le_of_mul_le_mul_left last (by positivity)

end
end Dense
