import Dense.Sums

/-!
# Hitting a vertex, and the two-point estimates
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix

namespace Dense
universe u
section
variable {V : Type u} [DecidableEq V] [Fintype V]
variable {L : List (Ed V)} {p : V → ℝ} {A : Matrix (V ⊕ Fin 2) (V ⊕ Fin 2) ℝ} {B D M P A0 : ℝ}

/-- Choose a point of `S` first. -/
theorem sum_point (f : V → Finset V → ℝ) (X : Finset V) :
    ∑ S : Finset V, (if Disjoint S X then ∑ j ∈ S, f j (S.erase j) else 0) =
      ∑ j ∈ Xᶜ, ∑ S : Finset V, if Disjoint S (insert j X) then f j S else 0 := by
  have h1 : ∀ S : Finset V, (if Disjoint S X then ∑ j ∈ S, f j (S.erase j) else 0) =
      ∑ j ∈ Xᶜ, if Disjoint S X ∧ j ∈ S then f j (S.erase j) else 0 := by
    intro S
    split_ifs with h
    · simp only [h, true_and]
      rw [← Finset.sum_filter]
      congr 1
      ext j; simp only [mem_filter, mem_compl]
      exact ⟨fun hj => ⟨Finset.disjoint_left.1 h hj, hj⟩, fun hj => hj.2⟩
    · simp [h]
  rw [Finset.sum_congr rfl fun S _ => h1 S, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hj := Finset.mem_compl.1 hj
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun S => S.erase j) (fun S => insert j S) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS ⊢
    rw [Finset.disjoint_insert_right]
    exact ⟨by simp, hS.1.mono_left (Finset.erase_subset _ _)⟩
  · intro S hS
    simp only [mem_filter, mem_univ, true_and, Finset.disjoint_insert_right] at hS ⊢
    exact ⟨Finset.disjoint_insert_left.2 ⟨hj, hS.2⟩, by simp⟩
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    exact Finset.insert_erase hS.2
  · intro S hS
    simp only [mem_filter, mem_univ, true_and, Finset.disjoint_insert_right] at hS
    exact Finset.erase_insert hS.1
  · intro S _; rfl

/-- **Hitting one more vertex.** -/
theorem G_hit (H : Ctx L p A B D M P A0) {r : ℕ} (hr : r ≤ 3) {Q X : Finset V} (hQ : Q.card ≤ 1) {i : V} (hi : i ∈ X) (hiQ : i ∉ Q)
    (hQX : Q ⊆ X) :
    |G L p A r (insert i Q) ∅ X - (G L p A r Q ∅ X + r * p i * G L p A (r + 1) Q ∅ X - ∑ j ∈ Q, wL L i j * G L p A r (Q.erase j) ∅ X -
      ∑ j ∈ Xᶜ, wL L i j * A (.inl j) (.inl j) * G L p A r Q ∅ (insert j X))| ≤ 48 * A0 * M * (D ^ 2 + D ^ 3) * nu V ^ 2 := by
  have e : G L p A r (insert i Q) ∅ X - (G L p A r Q ∅ X + r * p i * G L p A (r + 1) Q ∅ X - ∑ j ∈ Q, wL L i j * G L p A r (Q.erase j) ∅ X -
      ∑ j ∈ Xᶜ, wL L i j * A (.inl j) (.inl j) * G L p A r Q ∅ (insert j X)) =
      -∑ j ∈ Xᶜ, wL L i j * ∑ S : Finset V, (if Disjoint S (insert j X) then
        co r p L (S ∪ Q) * (dd A (insert j S) - A (.inl j) (.inl j) * dd A S) else 0) := by
    have h2 : ∑ S : Finset V, (if Disjoint S X then ∑ j ∈ S, wL L i j * (co r p L (S.erase j ∪ Q) * dd A (insert j (S.erase j))) else 0) =
        ∑ j ∈ Xᶜ, wL L i j * ∑ S : Finset V, (if Disjoint S (insert j X) then co r p L (S ∪ Q) * dd A (insert j S) else 0) := by
      rw [sum_point (fun j S => wL L i j * (co r p L (S ∪ Q) * dd A (insert j S))) X]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    have h3 : G L p A r (insert i Q) ∅ X = G L p A r Q ∅ X + r * p i * G L p A (r + 1) Q ∅ X - ∑ j ∈ Q, wL L i j * G L p A r (Q.erase j) ∅ X -
        ∑ S : Finset V, (if Disjoint S X then ∑ j ∈ S, wL L i j * (co r p L (S.erase j ∪ Q) * dd A (insert j (S.erase j))) else 0) := by
      have h4 : ∑ j ∈ Q, wL L i j * G L p A r (Q.erase j) ∅ X = ∑ S : Finset V, (if Disjoint S X then
          ∑ j ∈ Q, wL L i j * (co r p L (S ∪ Q.erase j) * dd A S) else 0) := by
        simp only [G, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro S _
        split_ifs <;> simp
      rw [h4]
      simp only [G, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro S _
      split_ifs with h
      · have hiS : i ∉ S := fun h' => Finset.disjoint_left.1 h h' hi
        have hSQ : Disjoint S Q := h.mono_right hQX
        rw [Finset.union_insert, co_insert r p L (by simp [hiS, hiQ]), Finset.sum_union hSQ]
        have a1 : ∑ j ∈ S, wL L i j * co r p L ((S ∪ Q).erase j) * dd A S = ∑ j ∈ S, wL L i j * (co r p L (S.erase j ∪ Q) * dd A (insert j (S.erase j))) := by
          apply Finset.sum_congr rfl; intro j hj
          rw [Finset.insert_erase hj, Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_left.1 hSQ hj)]; ring
        have a2 : ∑ j ∈ Q, wL L i j * co r p L ((S ∪ Q).erase j) * dd A S = ∑ j ∈ Q, wL L i j * (co r p L (S ∪ Q.erase j) * dd A S) := by
          apply Finset.sum_congr rfl; intro j hj
          rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_right.1 hSQ hj)]; ring
        rw [Finset.union_empty, ← a1, ← a2, ← Finset.sum_mul, ← Finset.sum_mul]; ring
      · simp
    rw [h3, h2, sub_sub_eq_add_sub, ← Finset.sum_neg_distrib]
    have h5 : ∀ j ∈ Xᶜ, -(wL L i j * ∑ S : Finset V, (if Disjoint S (insert j X) then
        co r p L (S ∪ Q) * (dd A (insert j S) - A (.inl j) (.inl j) * dd A S) else 0)) =
        wL L i j * A (.inl j) (.inl j) * G L p A r Q ∅ (insert j X) -
        wL L i j * ∑ S : Finset V, (if Disjoint S (insert j X) then co r p L (S ∪ Q) * dd A (insert j S) else 0) := by
      intro j _
      rw [mul_assoc, ← mul_sub, ← mul_neg, G, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      congr 1
      apply Finset.sum_congr rfl; intro S _
      split_ifs
      · rw [Finset.union_empty]; ring
      · simp
    rw [Finset.sum_congr rfl h5, Finset.sum_sub_distrib]; ring
  rw [e, abs_neg]
  have hν := H.nu_pos
  have hE : 0 ≤ (D ^ 2 + D ^ 3) * nu V ^ 3 := by have := H.hD; positivity
  have hA0 := H.hA0
  have hM := H.hM
  have h6 : ∀ j ∈ Xᶜ, |wL L i j * ∑ S : Finset V, (if Disjoint S (insert j X) then
      co r p L (S ∪ Q) * (dd A (insert j S) - A (.inl j) (.inl j) * dd A S) else 0)| ≤ M * (48 * (A0 * ((D ^ 2 + D ^ 3) * nu V ^ 3))) := by
    intro j _
    rw [abs_mul]
    have h7 := sum_le H ∅ (by simp) (fun S => if Disjoint S (insert j X) then
      co r p L (S ∪ Q) * (dd A (insert j S) - A (.inl j) (.inl j) * dd A S) else 0) (mul_nonneg hA0 hE) (by
        intro S _
        split_ifs with h
        · exact co_mul H (by omega) (card_union_two (by omega)).1 (card_union_two (by omega)).2 hE (by norm_num)
            (dd_step H (Finset.disjoint_insert_right.1 h).1)
        · rw [abs_zero]; exact mul_nonneg (mul_nonneg hA0 hE) (om_nonneg S)) (by simp)
    simp only [Finset.card_empty, pow_zero, mul_one] at h7
    exact mul_le_mul (H.hw i j) h7 (abs_nonneg _) hM
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ h6).trans ?_)
  rw [nsmul_eq_mul]
  have h8 : ((Xᶜ.card : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ _
  calc _ ≤ (Fintype.card V : ℝ) * (M * (48 * (A0 * ((D ^ 2 + D ^ 3) * nu V ^ 3)))) := by gcongr
    _ = ((Fintype.card V : ℝ) * nu V) * (48 * A0 * M * (D ^ 2 + D ^ 3) * nu V ^ 2) := by ring
    _ = _ := by rw [H.card, one_mul]

/-- The sum of the diagonal weights is bounded. -/
theorem sum_a (H : Ctx L p A B D M P A0) (i : V) (T : Finset V) (z : V → ℝ) {c : ℝ} (hc : 0 ≤ c) (hz : ∀ j ∈ T, |z j| ≤ c) :
    |∑ j ∈ T, wL L i j * A (.inl j) (.inl j) * z j| ≤ T.card * (M * B * nu V * c) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (M * B * nu V * c) fun j hj => ?_).trans (by rw [nsmul_eq_mul]))
  rw [abs_mul, abs_mul]
  have h1 : |A (.inl j) (.inl j)| ≤ B * nu V := by simpa using H.row (.inl j) {.inl j}
  have h2 := H.hw i j
  have h3 := H.hM
  have h4 := hz j hj
  have := H.b_pos
  calc _ ≤ M * (B * nu V) * c := by gcongr
    _ = _ := by ring

theorem sum_a' (H : Ctx L p A B D M P A0) (i : V) (T : Finset V) (z : V → ℝ) {c : ℝ} (hc : 0 ≤ c) (hz : ∀ j ∈ T, |z j| ≤ c) :
    |∑ j ∈ T, wL L i j * A (.inl j) (.inl j) * z j| ≤ M * B * c := by
  refine (sum_a H i T z hc hz).trans ?_
  have h8 : (T.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ _
  have := H.nu_pos; have := H.hM; have := H.hB
  calc _ ≤ (Fintype.card V : ℝ) * (M * B * nu V * c) := by
        have : 0 ≤ M * B * nu V * c := by positivity
        gcongr
    _ = ((Fintype.card V : ℝ) * nu V) * (M * B * c) := by ring
    _ = _ := by rw [H.card, one_mul]

variable (L p A) in
/-- No hit. -/
noncomputable def Xi (r : ℕ) (X : Finset V) : ℝ := G L p A r ∅ ∅ X
variable (L p A) in
/-- One hit. -/
noncomputable def Fi (r : ℕ) (i : V) (X : Finset V) : ℝ := G L p A r {i} ∅ X

theorem Xi_le (H : Ctx L p A B D M P A0) {r : ℕ} (hr : r ≤ 4) (X : Finset V) : |Xi L p A r X| ≤ 48 * A0 := G_le H hr (by simp) X
theorem Fi_le (H : Ctx L p A B D M P A0) {r : ℕ} (hr : r ≤ 4) (i : V) (X : Finset V) : |Fi L p A r i X| ≤ 48 * A0 := G_le H hr (by simp) X

theorem Xi_diff (H : Ctx L p A B D M P A0) {r : ℕ} (hr : r ≤ 4) {X Y : Finset V} (h : X ⊆ Y) {m : ℕ} (hm : (Y \ X).card ≤ m) :
    |Xi L p A r X - Xi L p A r Y| ≤ 48 * A0 * m * nu V := by
  have h1 := G_excl H hr (Q := ∅) (by simp) X (Y \ X)
  rw [Finset.union_sdiff_of_subset h] at h1
  have := H.nu_pos; have := H.hA0
  have h2 : ((Y \ X).card : ℝ) ≤ m := by exact_mod_cast hm
  calc _ ≤ _ := h1
    _ ≤ _ := by gcongr

theorem prod_diff {x y x' y' g u v : ℝ} (hx : |x - x'| ≤ u) (hy : |y - y'| ≤ v) (hy0 : |y| ≤ g) (hx0 : |x'| ≤ g) (hg : 0 ≤ g) :
    |x * y - x' * y'| ≤ g * (u + v) := by
  have e : x * y - x' * y' = (x - x') * y + x' * (y - y') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have : 0 ≤ u := (abs_nonneg _).trans hx
  calc _ ≤ u * g + g * v := by gcongr
    _ = _ := by ring

/-- Decorrelation of products. -/
theorem Xi_dec (H : Ctx L p A B D M P A0) {X Y : Finset V} (h : Disjoint Y X) {x y : ℕ} (hx : X.card ≤ x) (hy : Y.card ≤ y) :
    |Xi L p A 2 Y * Xi L p A 2 X - Xi L p A 2 ∅ * Xi L p A 2 (Y ∪ X)| ≤ 2 * (48 * A0) ^ 2 * (x * y) * nu V ^ 2 := by
  have h1 := Xi_diff H (r := 2) (by norm_num) (Finset.empty_subset Y) (m := y) (by simpa using hy)
  have h2 := Xi_diff H (r := 2) (by norm_num) (Finset.empty_subset X) (m := x) (by simpa using hx)
  have h3 := G_dec H (r := 2) (by norm_num) (Q := ∅) (by simp) Y X h
  have h4 := Xi_le H (r := 2) (by norm_num) ∅
  have hν := H.nu_pos; have hA0 := H.hA0
  have h3' : |Xi L p A 2 ∅ - Xi L p A 2 Y - Xi L p A 2 X + Xi L p A 2 (Y ∪ X)| ≤ 48 * A0 * (x * y) * nu V ^ 2 := by
    refine h3.trans ?_
    have hx' : (X.card : ℝ) ≤ x := by exact_mod_cast hx
    have hy' : (Y.card : ℝ) ≤ y := by exact_mod_cast hy
    calc _ ≤ 48 * A0 * ((y : ℝ) * x) * nu V ^ 2 := by gcongr
      _ = _ := by ring
  have e : Xi L p A 2 Y * Xi L p A 2 X - Xi L p A 2 ∅ * Xi L p A 2 (Y ∪ X) =
      (Xi L p A 2 ∅ - Xi L p A 2 Y) * (Xi L p A 2 ∅ - Xi L p A 2 X) -
        Xi L p A 2 ∅ * (Xi L p A 2 ∅ - Xi L p A 2 Y - Xi L p A 2 X + Xi L p A 2 (Y ∪ X)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  calc _ ≤ (48 * A0 * y * nu V) * (48 * A0 * x * nu V) + (48 * A0) * (48 * A0 * (x * y) * nu V ^ 2) := by gcongr
    _ = _ := by ring

theorem hit0 (H : Ctx L p A B D M P A0) {r : ℕ} (hr : r ≤ 3) (i : V) (X : Finset V) :
    |Fi L p A r i (insert i X) - (Xi L p A r (insert i X) + r * p i * Xi L p A (r + 1) (insert i X) -
      ∑ j ∈ (insert i X)ᶜ, wL L i j * A (.inl j) (.inl j) * Xi L p A r (insert j (insert i X)))| ≤
        48 * A0 * M * (D ^ 2 + D ^ 3) * nu V ^ 2 := by
  have := G_hit H hr (Q := ∅) (X := insert i X) (by simp) (i := i) (by simp) (by simp) (by simp)
  simpa [Fi, Xi] using this

/-- The constant of the two-point estimates. -/
noncomputable def K1 (B D M P A0 : ℝ) : ℝ := (48 * A0) ^ 2 * (4 + 8 * P + 16 * (M * B) + 2 * (M * (D ^ 2 + D ^ 3)))

theorem K1_nonneg (H : Ctx L p A B D M P A0) : 0 ≤ K1 B D M P A0 := by
  have := H.hB; have := H.hD; have := H.hM; have := H.hP; have := H.hA0
  unfold K1; positivity

/-- **The two-point estimate**, one hit and at most two excluded vertices. -/
theorem delta (H : Ctx L p A B D M P A0) {i : V} {X : Finset V} (hi : i ∉ X) (hX : X.card ≤ 2) :
    |Fi L p A 2 i {i} * Xi L p A 2 X - Xi L p A 2 ∅ * Fi L p A 2 i (insert i X) +
      Xi L p A 2 ∅ ^ 2 * ∑ j ∈ X, wL L i j * A (.inl j) (.inl j)| ≤ K1 B D M P A0 * nu V ^ 2 := by
  have hν := H.nu_pos; have hA0 := H.hA0; have hB := H.hB; have hD := H.hD; have hM := H.hM; have hP := H.hP
  have g0 : 0 ≤ 48 * A0 := by positivity
  have e1 := hit0 H (r := 2) (by norm_num) i ∅
  have e2 := hit0 H (r := 2) (by norm_num) i X
  rw [show insert i (∅ : Finset V) = {i} from rfl] at e1
  have hsplit : ({i} : Finset V)ᶜ = X ∪ (insert i X)ᶜ := by
    ext x; simp only [mem_compl, mem_singleton, mem_union, mem_insert]
    by_cases h : x ∈ X
    · simp only [h, true_or, iff_true]; rintro rfl; exact hi h
    · simp [h]
  have hdis : Disjoint X (insert i X)ᶜ := by
    rw [Finset.disjoint_left]; intro x hx; simp [hx]
  rw [hsplit, Finset.sum_union hdis] at e1
  push_cast at e1 e2
  set ν := nu V
  set X0 := Xi L p A 2 ∅
  set XX := Xi L p A 2 X
  have b0 : |X0| ≤ 48 * A0 := Xi_le H (by norm_num) _
  have bX : |XX| ≤ 48 * A0 := Xi_le H (by norm_num) _
  -- the four pieces
  have t1 : |Xi L p A 2 {i} * XX - X0 * Xi L p A 2 (insert i X)| ≤ 2 * (48 * A0) ^ 2 * 2 * ν ^ 2 := by
    have := Xi_dec H (X := X) (Y := {i}) (by simpa using hi) hX (y := 1) (by simp)
    rw [← Finset.insert_eq] at this
    simpa using this
  have t2 : |Xi L p A 3 {i} * XX - X0 * Xi L p A 3 (insert i X)| ≤ 48 * A0 * (4 * (48 * A0) * ν) := by
    have h1 := Xi_diff H (r := 3) (by norm_num) (X := {i}) (Y := insert i X) (by simp) (m := 2)
      ((Finset.card_le_card (by intro x; simp; tauto)).trans hX)
    have h2 := Xi_diff H (r := 2) (by norm_num) (Finset.empty_subset X) (m := 2) (by simpa using hX)
    have := prod_diff (x := XX) (x' := X0) (y := Xi L p A 3 {i}) (y' := Xi L p A 3 (insert i X)) ((abs_sub_comm _ _).trans_le h2) h1
      (Xi_le H (by norm_num) _) b0 g0
    rw [mul_comm (Xi L p A 3 {i})]
    refine this.trans (le_of_eq (by push_cast; ring))
  have t3 : |∑ j ∈ (insert i X)ᶜ, wL L i j * A (.inl j) (.inl j) * (Xi L p A 2 (insert j {i}) * XX - X0 * Xi L p A 2 (insert j (insert i X)))| ≤
      M * B * (2 * (48 * A0) ^ 2 * (2 * 2) * ν ^ 2) := by
    apply sum_a' H i _ _ (by positivity)
    intro j hj
    have hj' : j ≠ i ∧ j ∉ X := by simpa using hj
    have := Xi_dec H (X := X) (Y := {j, i}) (by rw [Finset.disjoint_insert_left]; exact ⟨hj'.2, by simpa using hi⟩) hX (y := 2)
      Finset.card_le_two
    have e : ({j, i} : Finset V) ∪ X = insert j (insert i X) := by ext x; simp [or_assoc]
    rw [e] at this
    simpa using this
  have t4 : |∑ j ∈ X, wL L i j * A (.inl j) (.inl j) * (Xi L p A 2 (insert j {i}) * XX - X0 * X0)| ≤
      2 * (M * B * ν * (48 * A0 * (4 * (48 * A0) * ν))) := by
    refine (sum_a H i X (fun j => Xi L p A 2 (insert j {i}) * XX - X0 * X0) (c := 48 * A0 * (4 * (48 * A0) * ν)) (by positivity) ?_).trans ?_
    · intro j _
      have h1 := Xi_diff H (r := 2) (by norm_num) (Finset.empty_subset ({j, i} : Finset V)) (m := 2) (by simpa using Finset.card_le_two)
      have h2 := Xi_diff H (r := 2) (by norm_num) (Finset.empty_subset X) (m := 2) (by simpa using hX)
      have := prod_diff (x := Xi L p A 2 {j, i}) (x' := X0) (y := XX) (y' := X0) ((abs_sub_comm _ _).trans_le h1)
        ((abs_sub_comm _ _).trans_le h2) bX b0 g0
      refine this.trans (le_of_eq (by push_cast; ring))
    · have : (X.card : ℝ) ≤ 2 := by exact_mod_cast hX
      gcongr
  set F0 := Fi L p A 2 i {i}
  set FX := Fi L p A 2 i (insert i X)
  set E1 := F0 - _ with hE1
  set E2 := FX - _ with hE2
  have e : F0 * XX - X0 * FX + X0 ^ 2 * ∑ j ∈ X, wL L i j * A (.inl j) (.inl j) =
      (Xi L p A 2 {i} * XX - X0 * Xi L p A 2 (insert i X)) + 2 * p i * (Xi L p A 3 {i} * XX - X0 * Xi L p A 3 (insert i X)) -
      ∑ j ∈ (insert i X)ᶜ, wL L i j * A (.inl j) (.inl j) * (Xi L p A 2 (insert j {i}) * XX - X0 * Xi L p A 2 (insert j (insert i X))) -
      ∑ j ∈ X, wL L i j * A (.inl j) (.inl j) * (Xi L p A 2 (insert j {i}) * XX - X0 * X0) + E1 * XX - X0 * E2 := by
    have s1 : ∑ j ∈ (insert i X)ᶜ, wL L i j * A (.inl j) (.inl j) * (Xi L p A 2 (insert j {i}) * XX - X0 * Xi L p A 2 (insert j (insert i X))) =
        (∑ j ∈ (insert i X)ᶜ, wL L i j * A (.inl j) (.inl j) * Xi L p A 2 (insert j {i})) * XX -
        X0 * ∑ j ∈ (insert i X)ᶜ, wL L i j * A (.inl j) (.inl j) * Xi L p A 2 (insert j (insert i X)) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    have s2 : ∑ j ∈ X, wL L i j * A (.inl j) (.inl j) * (Xi L p A 2 (insert j {i}) * XX - X0 * X0) =
        (∑ j ∈ X, wL L i j * A (.inl j) (.inl j) * Xi L p A 2 (insert j {i})) * XX - X0 ^ 2 * ∑ j ∈ X, wL L i j * A (.inl j) (.inl j) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [s1, s2, hE1, hE2]; ring
  rw [e]
  have hp := H.hp i
  have u1 : |2 * p i * (Xi L p A 3 {i} * XX - X0 * Xi L p A 3 (insert i X))| ≤ 2 * (P * ν) * (48 * A0 * (4 * (48 * A0) * ν)) := by
    rw [abs_mul, abs_mul, abs_two]; gcongr
  have u2 : |E1 * XX| ≤ (48 * A0 * M * (D ^ 2 + D ^ 3) * ν ^ 2) * (48 * A0) := by rw [abs_mul]; gcongr
  have u3 : |X0 * E2| ≤ (48 * A0) * (48 * A0 * M * (D ^ 2 + D ^ 3) * ν ^ 2) := by rw [abs_mul]; gcongr
  have fin : ∀ a b c d e f a' b' c' d' e' f' : ℝ, |a| ≤ a' → |b| ≤ b' → |c| ≤ c' → |d| ≤ d' → |e| ≤ e' → |f| ≤ f' →
      |a + b - c - d + e - f| ≤ a' + b' + c' + d' + e' + f' := by
    intro a b c d e f a' b' c' d' e' f' h1 h2 h3 h4 h5 h6
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
  refine (fin _ _ _ _ _ _ _ _ _ _ _ _ t1 u1 t3 t4 u2 u3).trans (le_of_eq ?_)
  unfold K1; ring

/-- The same with another index, to first order. -/
theorem delta_crude (H : Ctx L p A B D M P A0) {r : ℕ} (hr : r ≤ 3) {i : V} {X : Finset V} (hi : i ∉ X) (hX : X.card ≤ 2) :
    |Fi L p A 2 i {i} * Xi L p A r X - Xi L p A 2 ∅ * Fi L p A r i (insert i X)| ≤ K1 B D M P A0 * nu V := by
  have hν := H.nu_pos; have hν1 := H.nu_le; have hA0 := H.hA0; have hB := H.hB; have hD := H.hD; have hM := H.hM; have hP := H.hP
  have g0 : 0 ≤ 48 * A0 := by positivity
  have e1 := hit0 H (r := 2) (by norm_num) i ∅
  have e2 := hit0 H hr i X
  rw [show insert i (∅ : Finset V) = {i} from rfl] at e1
  have hsplit : ({i} : Finset V)ᶜ = X ∪ (insert i X)ᶜ := by
    ext x; simp only [mem_compl, mem_singleton, mem_union, mem_insert]
    by_cases h : x ∈ X
    · simp only [h, true_or, iff_true]; rintro rfl; exact hi h
    · simp [h]
  have hdis : Disjoint X (insert i X)ᶜ := by
    rw [Finset.disjoint_left]; intro x hx; simp [hx]
  rw [hsplit, Finset.sum_union hdis] at e1
  push_cast at e1
  set ν := nu V
  set X0 := Xi L p A 2 ∅
  set XX := Xi L p A r X
  have b0 : |X0| ≤ 48 * A0 := Xi_le H (by norm_num) _
  have bX : |XX| ≤ 48 * A0 := Xi_le H (by omega) _
  have key : ∀ (Y Z : Finset V), Y.card ≤ 2 → X ⊆ Z → (Z \ X).card ≤ 2 →
      |Xi L p A 2 Y * XX - X0 * Xi L p A r Z| ≤ 48 * A0 * (4 * (48 * A0) * ν) := by
    intro Y Z hY hZ hZ'
    have h1 := Xi_diff H (r := 2) (by norm_num) (Finset.empty_subset Y) (m := 2) (by simpa using hY)
    have h2 := Xi_diff H (r := r) (by omega) hZ (m := 2) hZ'
    have := prod_diff (x := Xi L p A 2 Y) (x' := X0) (y := XX) (y' := Xi L p A r Z) ((abs_sub_comm _ _).trans_le h1) h2 bX b0 g0
    refine this.trans (le_of_eq (by push_cast; ring))
  have t1 : |Xi L p A 2 {i} * XX - X0 * Xi L p A r (insert i X)| ≤ 48 * A0 * (2 * (48 * A0) * ν) := by
    have h1 := Xi_diff H (r := 2) (by norm_num) (Finset.empty_subset {i}) (m := 1) (by simp)
    have h2 := Xi_diff H (r := r) (by omega) (Finset.subset_insert i X) (m := 1)
      ((Finset.card_le_card (t := {i}) (by intro x; simp; tauto)).trans (by simp))
    have := prod_diff (x := Xi L p A 2 {i}) (x' := X0) (y := XX) (y' := Xi L p A r (insert i X)) ((abs_sub_comm _ _).trans_le h1) h2 bX b0 g0
    refine this.trans (le_of_eq (by push_cast; ring))
  have t3 : |∑ j ∈ (insert i X)ᶜ, wL L i j * A (.inl j) (.inl j) * (Xi L p A 2 (insert j {i}) * XX - X0 * Xi L p A r (insert j (insert i X)))| ≤
      M * B * (48 * A0 * (4 * (48 * A0) * ν)) := by
    apply sum_a' H i _ _ (by positivity)
    intro j _
    exact key _ _ Finset.card_le_two ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
      ((Finset.card_le_card (t := {j, i}) (by intro x; simp; tauto)).trans Finset.card_le_two)
  have t4 : |∑ j ∈ X, wL L i j * A (.inl j) (.inl j) * (Xi L p A 2 (insert j {i}) * XX)| ≤ 2 * (M * B * ν * ((48 * A0) * (48 * A0))) := by
    refine (sum_a H i X (fun j => Xi L p A 2 (insert j {i}) * XX) (c := (48 * A0) * (48 * A0)) (by positivity) ?_).trans ?_
    · intro j _
      rw [abs_mul]; have := Xi_le H (r := 2) (by norm_num) (insert j {i}); gcongr
    · have : (X.card : ℝ) ≤ 2 := by exact_mod_cast hX
      gcongr
  set F0 := Fi L p A 2 i {i}
  set FX := Fi L p A r i (insert i X)
  set E1 := F0 - _ with hE1
  set E2 := FX - _ with hE2
  have e : F0 * XX - X0 * FX =
      (Xi L p A 2 {i} * XX - X0 * Xi L p A r (insert i X)) + 2 * p i * (Xi L p A 3 {i} * XX) - r * p i * (X0 * Xi L p A (r + 1) (insert i X)) -
      ∑ j ∈ (insert i X)ᶜ, wL L i j * A (.inl j) (.inl j) * (Xi L p A 2 (insert j {i}) * XX - X0 * Xi L p A r (insert j (insert i X))) -
      ∑ j ∈ X, wL L i j * A (.inl j) (.inl j) * (Xi L p A 2 (insert j {i}) * XX) + E1 * XX - X0 * E2 := by
    have s1 : ∑ j ∈ (insert i X)ᶜ, wL L i j * A (.inl j) (.inl j) * (Xi L p A 2 (insert j {i}) * XX - X0 * Xi L p A r (insert j (insert i X))) =
        (∑ j ∈ (insert i X)ᶜ, wL L i j * A (.inl j) (.inl j) * Xi L p A 2 (insert j {i})) * XX -
        X0 * ∑ j ∈ (insert i X)ᶜ, wL L i j * A (.inl j) (.inl j) * Xi L p A r (insert j (insert i X)) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    have s2 : ∑ j ∈ X, wL L i j * A (.inl j) (.inl j) * (Xi L p A 2 (insert j {i}) * XX) =
        (∑ j ∈ X, wL L i j * A (.inl j) (.inl j) * Xi L p A 2 (insert j {i})) * XX := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [s1, s2, hE1, hE2]; ring
  rw [e]
  have hp := H.hp i
  have x3 := Xi_le H (r := 3) (by norm_num) {i}
  have x4 := Xi_le H (r := r + 1) (by omega) (insert i X)
  have hr' : (r : ℝ) ≤ 3 := by exact_mod_cast hr
  have u1 : |2 * p i * (Xi L p A 3 {i} * XX)| ≤ 2 * (P * ν) * ((48 * A0) * (48 * A0)) := by
    rw [abs_mul, abs_mul, abs_two, abs_mul]; gcongr
  have u1' : |r * p i * (X0 * Xi L p A (r + 1) (insert i X))| ≤ 3 * (P * ν) * ((48 * A0) * (48 * A0)) := by
    rw [abs_mul, abs_mul, Nat.abs_cast, abs_mul]; gcongr
  have hν2 : ν ^ 2 ≤ ν := by nlinarith
  have u2 : |E1 * XX| ≤ (48 * A0 * M * (D ^ 2 + D ^ 3) * ν) * (48 * A0) := by
    rw [abs_mul]
    calc _ ≤ (48 * A0 * M * (D ^ 2 + D ^ 3) * ν ^ 2) * (48 * A0) := by gcongr
      _ ≤ _ := by gcongr
  have u3 : |X0 * E2| ≤ (48 * A0) * (48 * A0 * M * (D ^ 2 + D ^ 3) * ν) := by
    rw [abs_mul]
    calc _ ≤ (48 * A0) * (48 * A0 * M * (D ^ 2 + D ^ 3) * ν ^ 2) := by gcongr
      _ ≤ _ := by gcongr
  have fin : ∀ a b b1 c d e f a' b' b1' c' d' e' f' : ℝ, |a| ≤ a' → |b| ≤ b' → |b1| ≤ b1' → |c| ≤ c' → |d| ≤ d' → |e| ≤ e' → |f| ≤ f' →
      |a + b - b1 - c - d + e - f| ≤ a' + b' + b1' + c' + d' + e' + f' := by
    intro a b b1 c d e f a' b' b1' c' d' e' f' h1 h2 h2' h3 h4 h5 h6
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h2'.1, h2'.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
  refine (fin _ _ _ _ _ _ _ _ _ _ _ _ _ _ t1 u1 u1' t3 t4 u2 u3).trans ?_
  have z1 : 0 ≤ (48 * A0) ^ 2 * ν := by positivity
  have z2 : 0 ≤ (48 * A0) ^ 2 * ν * P := by positivity
  have z3 : 0 ≤ (48 * A0) ^ 2 * ν * (M * B) := by positivity
  unfold K1
  nlinarith

end
end Dense
