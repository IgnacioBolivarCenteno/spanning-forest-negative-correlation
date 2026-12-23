import Dense.Perm

/-!
# Sums over sets of vertices with a hit set, an added set and an excluded set

`G r P Y X = ∑_{S ∩ X = ∅} co r (S ∪ P) · d (S ∪ Y)`. All estimates are absolute: `ν = 1/n`, and every prescribed point costs `ν`.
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

noncomputable def nu (V : Type u) [Fintype V] : ℝ := (Fintype.card V : ℝ)⁻¹
noncomputable def om (S : Finset V) : ℝ := (S.card.factorial : ℝ) * (nu V / 4) ^ S.card
/-- The minor on the vertices. -/
def dd (A : Matrix (V ⊕ Fin 2) (V ⊕ Fin 2) ℝ) (S : Finset V) : ℝ := pm A (S.disjSum ∅)

/-- The standing bounds. -/
structure Ctx (L : List (Ed V)) (p : V → ℝ) (A : Matrix (V ⊕ Fin 2) (V ⊕ Fin 2) ℝ) (B D M P A0 : ℝ) : Prop where
  hn : 1 ≤ Fintype.card V
  hB : 1 ≤ B
  hD : 0 ≤ D
  hM : 0 ≤ M
  hP : 0 ≤ P
  hA0 : 0 ≤ A0
  row : ∀ i (U : Finset (V ⊕ Fin 2)), ∑ j ∈ U, |A i j| ≤ B * nu V
  off : ∀ i j : V, i ≠ j → |A (.inl i) (.inl j)| ≤ D * nu V ^ 2
  sym : ∀ x y, A x y = A y x
  hw : ∀ i j, |wL L i j| ≤ M
  hp : ∀ i, |p i| ≤ P * nu V
  cb : ∀ r ≤ 4, ∀ S S' : Finset V, S'.card ≤ S.card + 2 → S.card ≤ S'.card + 1 →
    |co r p L S'| * (((S.card : ℝ) + 2) ^ 4 * (B * nu V) ^ S.card) ≤ A0 * om S

theorem om_nonneg (S : Finset V) : 0 ≤ om S := by unfold om nu; positivity

variable {L : List (Ed V)} {p : V → ℝ} {A : Matrix (V ⊕ Fin 2) (V ⊕ Fin 2) ℝ} {B D M P A0 : ℝ}

theorem Ctx.nu_pos (H : Ctx L p A B D M P A0) : 0 < nu V := by
  have := H.hn; unfold nu; positivity
theorem Ctx.nu_le (H : Ctx L p A B D M P A0) : nu V ≤ 1 := by
  have := H.hn; unfold nu; exact inv_le_one_of_one_le₀ (by exact_mod_cast this)
theorem Ctx.b_pos (H : Ctx L p A B D M P A0) : 0 < B * nu V := mul_pos (by linarith [H.hB]) H.nu_pos
theorem Ctx.card (H : Ctx L p A B D M P A0) : (Fintype.card V : ℝ) * nu V = 1 := by
  have := H.hn; unfold nu; exact mul_inv_cancel₀ (by positivity)

/-- The basic sum with at most four prescribed points. -/
theorem om_sum (H : Ctx L p A B D M P A0) (T : Finset V) (hT : T.card ≤ 4) :
    ∑ S : Finset V, (if T ⊆ S then om S else 0) ≤ 48 * nu V ^ T.card := by
  have h1 := set_sum (V := V) (1 / 4) (by norm_num) le_rfl T H.hn
  have h2 : ∀ S : Finset V, om S = (S.card.factorial : ℝ) * (1 / 4 / Fintype.card V) ^ S.card := fun S => by
    unfold om nu; congr 2; ring
  simp only [h2]
  refine h1.trans ?_
  have h3 : (2 * (1 / 4) / (Fintype.card V : ℝ)) ^ T.card ≤ nu V ^ T.card := by
    apply pow_le_pow_left₀ (by positivity)
    have := H.nu_pos
    calc 2 * (1 / 4) / (Fintype.card V : ℝ) = 1 / 2 * nu V := by unfold nu; ring
      _ ≤ _ := by linarith
  have h4 : (T.card.factorial : ℝ) ≤ 24 := by
    have := Nat.factorial_le hT
    exact_mod_cast this.trans (by norm_num [Nat.factorial])
  have : 0 ≤ nu V ^ T.card := pow_nonneg H.nu_pos.le _
  calc _ ≤ 2 * 24 * nu V ^ T.card := by gcongr
    _ = _ := by ring

theorem sum_le (H : Ctx L p A B D M P A0) (T : Finset V) (hT : T.card ≤ 4) (φ : Finset V → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ S, T ⊆ S → |φ S| ≤ c * om S) (h0 : ∀ S, ¬ T ⊆ S → φ S = 0) : |∑ S, φ S| ≤ 48 * c * nu V ^ T.card := by
  calc |∑ S, φ S| ≤ ∑ S, |φ S| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ S : Finset V, c * (if T ⊆ S then om S else 0) := Finset.sum_le_sum fun S _ => by
        by_cases hS : T ⊆ S
        · simpa [hS] using h S hS
        · simp [hS, h0 S hS]
    _ ≤ c * (48 * nu V ^ T.card) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (om_sum H T hT) hc
    _ = _ := by ring

theorem card_ds (S : Finset V) : (S.disjSum (∅ : Finset (Fin 2))).card = S.card := by simp

theorem dd_le (H : Ctx L p A B D M P A0) (S : Finset V) : |dd A S| ≤ (B * nu V) ^ S.card := by
  have := pm_le (A := A) (U := S.disjSum ∅) H.b_pos fun i _ => H.row i _
  rwa [card_ds] at this

theorem ds_insert (S : Finset V) (j : V) (R : Finset (Fin 2)) : (insert j S).disjSum R = insert (.inl j) (S.disjSum R) := by
  ext x; rcases x with x | x <;> simp

theorem ds_erase (S : Finset V) (j : V) (R : Finset (Fin 2)) : (S.erase j).disjSum R = (S.disjSum R).erase (.inl j) := by
  ext x; rcases x with x | x <;> simp

/-- One more vertex: the diagonal entry times the minor, up to `ν³`. -/
theorem dd_step (H : Ctx L p A B D M P A0) {S : Finset V} {j : V} (hj : j ∉ S) :
    |dd A (insert j S) - A (.inl j) (.inl j) * dd A S| ≤ (D ^ 2 + D ^ 3) * nu V ^ 3 * (((S.card : ℝ) + 2) ^ 3 * (B * nu V) ^ S.card) := by
  have hν := H.nu_pos
  have hν1 := H.nu_le
  have hb := H.b_pos
  have hD := H.hD
  have hB := H.hB
  set ν := nu V with hνd
  set s : ℝ := (S.card : ℝ) with hs
  have hs0 : 0 ≤ s := by positivity
  have hx : (Sum.inl j : V ⊕ Fin 2) ∉ S.disjSum ∅ := by simpa using hj
  have e1 := expand_one A hx
  rw [← ds_insert] at e1
  have offs : ∀ m ∈ S, |A (.inl j) (.inl m)| ≤ D * ν ^ 2 := fun m hm => H.off j m fun h => hj (h ▸ hm)
  have offs' : ∀ m ∈ S, |A (.inl m) (.inl j)| ≤ D * ν ^ 2 := fun m hm => by rw [H.sym]; exact offs m hm
  have t1 : |∑ x ∈ S.disjSum ∅, A (.inl j) x * A x (.inl j) * pm A ((S.disjSum ∅).erase x)| ≤ s * (D ^ 2 * ν ^ 3 * (B * ν) ^ S.card) := by
    rw [Finset.sum_disjSum, Finset.sum_empty, add_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [hs, ← nsmul_eq_mul]
    apply Finset.sum_le_card_nsmul
    intro m hm
    rw [← ds_erase, abs_mul, abs_mul]
    have h1 := dd_le H (S.erase m)
    rw [Finset.card_erase_of_mem hm] at h1
    have h2 : ν * (B * ν) ^ (S.card - 1) ≤ (B * ν) ^ S.card := by
      have hc : S.card - 1 + 1 = S.card := Nat.sub_add_cancel (Finset.card_pos.2 ⟨m, hm⟩)
      rw [← hc, pow_succ, Nat.add_sub_cancel, mul_comm]
      have : ν ≤ B * ν := by nlinarith
      gcongr
    calc |A (.inl j) (.inl m)| * |A (.inl m) (.inl j)| * |pm A ((S.erase m).disjSum ∅)|
        ≤ (D * ν ^ 2) * (D * ν ^ 2) * (B * ν) ^ (S.card - 1) := by
          have := offs m hm; have := offs' m hm; gcongr; exact h1
      _ = D ^ 2 * ν ^ 3 * (ν * (B * ν) ^ (S.card - 1)) := by ring
      _ ≤ _ := by gcongr
  have t2 : |Rst A (.inl j) (S.disjSum ∅)| ≤ s ^ 3 * D ^ 3 * ν ^ 3 * (B * ν) ^ S.card := by
    have h1 := rst_bound (A := A) hx hb fun i _ => H.row i _
    rw [card_ds, Finset.sum_disjSum, Finset.sum_empty, add_zero] at h1
    have h2 : ∑ m ∈ S, |A (.inl j) (.inl m)| * (∑ i ∈ (S.disjSum ∅).erase (.inl m), |A i (.inl j)|) *
        (∑ k ∈ (S.disjSum ∅).erase (.inl m), |A (.inl m) k|) ≤ s * ((D * ν ^ 2) * (s * (D * ν ^ 2)) * (s * (D * ν ^ 2))) := by
      rw [hs, ← nsmul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro m hm
      have h3 : ∑ i ∈ (S.disjSum (∅ : Finset (Fin 2))).erase (.inl m), |A i (.inl j)| ≤ s * (D * ν ^ 2) := by
        rw [← ds_erase, Finset.sum_disjSum, Finset.sum_empty, add_zero]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset m S) fun _ _ _ => abs_nonneg _).trans ?_
        rw [hs, ← nsmul_eq_mul]; exact Finset.sum_le_card_nsmul _ _ _ offs'
      have h4 : ∑ k ∈ (S.disjSum (∅ : Finset (Fin 2))).erase (.inl m), |A (.inl m) k| ≤ s * (D * ν ^ 2) := by
        rw [← ds_erase, Finset.sum_disjSum, Finset.sum_empty, add_zero]
        calc _ ≤ ((S.erase m).card : ℝ) * (D * ν ^ 2) := by
              rw [← nsmul_eq_mul]
              exact Finset.sum_le_card_nsmul _ _ _ fun k hk => H.off m k (Finset.ne_of_mem_erase hk).symm
          _ ≤ _ := by
              have : ((S.erase m).card : ℝ) ≤ s := by rw [hs]; exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
              gcongr
      have := offs m hm
      have p1 : 0 ≤ ∑ i ∈ (S.disjSum (∅ : Finset (Fin 2))).erase (.inl m), |A i (.inl j)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have p2 : 0 ≤ ∑ k ∈ (S.disjSum (∅ : Finset (Fin 2))).erase (.inl m), |A (.inl m) k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      gcongr
    have h5 : ν ^ 2 * |Rst A (.inl j) (S.disjSum ∅)| ≤ ν ^ 2 * (s ^ 3 * D ^ 3 * ν ^ 4 * (B * ν) ^ S.card) := by
      calc ν ^ 2 * |Rst A (.inl j) (S.disjSum ∅)| ≤ (B * ν) ^ 2 * |Rst A (.inl j) (S.disjSum ∅)| := by
            have : ν ≤ B * ν := by nlinarith
            gcongr
        _ ≤ _ := h1
        _ ≤ (B * ν) ^ S.card * (s * ((D * ν ^ 2) * (s * (D * ν ^ 2)) * (s * (D * ν ^ 2)))) := by gcongr
        _ = _ := by ring
    have h6 := le_of_mul_le_mul_left h5 (by positivity)
    refine h6.trans ?_
    have : ν ^ 4 ≤ ν ^ 3 := pow_le_pow_of_le_one hν.le hν1 (by norm_num)
    gcongr
  have e2 : dd A (insert j S) - A (.inl j) (.inl j) * dd A S =
      -(∑ x ∈ S.disjSum ∅, A (.inl j) x * A x (.inl j) * pm A ((S.disjSum ∅).erase x)) + Rst A (.inl j) (S.disjSum ∅) := by
    unfold dd; rw [e1]; ring
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  refine (add_le_add t1 t2).trans ?_
  have s1 : s ≤ (s + 2) ^ 3 := by nlinarith [mul_nonneg hs0 hs0, mul_nonneg (mul_nonneg hs0 hs0) hs0]
  have s2 : s ^ 3 ≤ (s + 2) ^ 3 := by gcongr; linarith
  have q0 : 0 ≤ (B * ν) ^ S.card := by positivity
  calc _ = D ^ 2 * ν ^ 3 * (s * (B * ν) ^ S.card) + D ^ 3 * ν ^ 3 * (s ^ 3 * (B * ν) ^ S.card) := by ring
    _ ≤ D ^ 2 * ν ^ 3 * ((s + 2) ^ 3 * (B * ν) ^ S.card) + D ^ 3 * ν ^ 3 * ((s + 2) ^ 3 * (B * ν) ^ S.card) := by gcongr
    _ = _ := by ring

/-- Two more vertices. -/
theorem dd_two (H : Ctx L p A B D M P A0) {S : Finset V} {a b : V} (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    |dd A (insert a (insert b S)) - A (.inl a) (.inl a) * A (.inl b) (.inl b) * dd A S| ≤
      9 * (D ^ 2 + D ^ 3) * B * nu V ^ 4 * (((S.card : ℝ) + 2) ^ 3 * (B * nu V) ^ S.card) := by
  have hν := H.nu_pos
  have hD := H.hD
  have hB := H.hB
  have h1 := dd_step H (S := insert b S) (j := a) (by simp [ha, hab])
  have h2 := dd_step H hb
  rw [Finset.card_insert_of_notMem hb] at h1
  push_cast at h1
  have h3 : |A (.inl a) (.inl a)| ≤ B * nu V := by simpa using H.row (.inl a) {.inl a}
  set ν := nu V
  set s : ℝ := (S.card : ℝ)
  have hs0 : 0 ≤ s := by positivity
  have e : dd A (insert a (insert b S)) - A (.inl a) (.inl a) * A (.inl b) (.inl b) * dd A S =
      (dd A (insert a (insert b S)) - A (.inl a) (.inl a) * dd A (insert b S)) +
      A (.inl a) (.inl a) * (dd A (insert b S) - A (.inl b) (.inl b) * dd A S) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have s1 : (s + 1 + 2) ^ 3 ≤ 8 * (s + 2) ^ 3 := by
    calc (s + 1 + 2) ^ 3 ≤ (2 * (s + 2)) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ (D ^ 2 + D ^ 3) * ν ^ 3 * ((s + 1 + 2) ^ 3 * (B * ν) ^ (S.card + 1)) +
        B * ν * ((D ^ 2 + D ^ 3) * ν ^ 3 * ((s + 2) ^ 3 * (B * ν) ^ S.card)) := by gcongr
    _ ≤ (D ^ 2 + D ^ 3) * ν ^ 3 * ((8 * (s + 2) ^ 3) * (B * ν) ^ (S.card + 1)) +
        B * ν * ((D ^ 2 + D ^ 3) * ν ^ 3 * ((s + 2) ^ 3 * (B * ν) ^ S.card)) := by gcongr
    _ = _ := by rw [pow_succ]; ring

/-! ## The sums -/

noncomputable def G (L : List (Ed V)) (p : V → ℝ) (A : Matrix (V ⊕ Fin 2) (V ⊕ Fin 2) ℝ) (r : ℕ) (P Y X : Finset V) : ℝ :=
  ∑ S : Finset V, if Disjoint S X then co r p L (S ∪ P) * dd A (S ∪ Y) else 0

/-- A weight of size `(s+2)^4 (Bν)^s` next to a coefficient. -/
theorem co_mul (H : Ctx L p A B D M P A0) {r : ℕ} (hr : r ≤ 4) {S S' : Finset V} (h1 : S'.card ≤ S.card + 2) (h2 : S.card ≤ S'.card + 1)
    {x c : ℝ} (hc : 0 ≤ c) {k : ℕ} (hk : k ≤ 4) (hx : |x| ≤ c * (((S.card : ℝ) + 2) ^ k * (B * nu V) ^ S.card)) :
    |co r p L S' * x| ≤ A0 * c * om S := by
  have hb := H.b_pos
  have h3 := H.cb r hr S S' h1 h2
  have hs : (1 : ℝ) ≤ (S.card : ℝ) + 2 := by have : (0 : ℝ) ≤ S.card := by positivity
                                             linarith
  have h4 : ((S.card : ℝ) + 2) ^ k ≤ ((S.card : ℝ) + 2) ^ 4 := pow_le_pow_right₀ hs hk
  rw [abs_mul]
  calc |co r p L S'| * |x| ≤ |co r p L S'| * (c * (((S.card : ℝ) + 2) ^ 4 * (B * nu V) ^ S.card)) := by
        refine mul_le_mul_of_nonneg_left (hx.trans ?_) (abs_nonneg _)
        gcongr
    _ = c * (|co r p L S'| * (((S.card : ℝ) + 2) ^ 4 * (B * nu V) ^ S.card)) := by ring
    _ ≤ c * (A0 * om S) := by gcongr
    _ = _ := by ring

theorem card_union_two {S P : Finset V} (hP : P.card ≤ 2) : (S ∪ P).card ≤ S.card + 2 ∧ S.card ≤ (S ∪ P).card + 1 :=
  ⟨(Finset.card_union_le _ _).trans (by omega), (Finset.card_le_card (Finset.subset_union_left (s₁ := S) (s₂ := P))).trans (by omega)⟩

theorem co_dd (H : Ctx L p A B D M P A0) {r : ℕ} (hr : r ≤ 4) {Q : Finset V} (hQ : Q.card ≤ 2) (S : Finset V) :
    |co r p L (S ∪ Q) * dd A S| ≤ A0 * om S := by
  have := co_mul H hr (card_union_two (S := S) hQ).1 (card_union_two hQ).2 (x := dd A S) (c := 1) zero_le_one (k := 0) (by norm_num)
    (by simpa using dd_le H S)
  simpa using this

/-- The sums are bounded. -/
theorem G_le (H : Ctx L p A B D M P A0) {r : ℕ} (hr : r ≤ 4) {Q : Finset V} (hQ : Q.card ≤ 2) (X : Finset V) :
    |G L p A r Q ∅ X| ≤ 48 * A0 := by
  have := sum_le H ∅ (by simp) (fun S => if Disjoint S X then co r p L (S ∪ Q) * dd A (S ∪ ∅) else 0) H.hA0 (by
    intro S _
    split_ifs
    · rw [Finset.union_empty]; exact co_dd H hr hQ S
    · rw [abs_zero]; exact mul_nonneg H.hA0 (om_nonneg S)) (by simp)
  simpa [G] using this

/-- Excluding one more set `Y` costs `|Y| ν`. -/
theorem G_excl (H : Ctx L p A B D M P A0) {r : ℕ} (hr : r ≤ 4) {Q : Finset V} (hQ : Q.card ≤ 2) (X Y : Finset V) :
    |G L p A r Q ∅ X - G L p A r Q ∅ (X ∪ Y)| ≤ 48 * A0 * Y.card * nu V := by
  have h1 : |G L p A r Q ∅ X - G L p A r Q ∅ (X ∪ Y)| ≤ ∑ y ∈ Y, ∑ S : Finset V, (if {y} ⊆ S then A0 * om S else 0) := by
    rw [G, G, ← Finset.sum_sub_distrib, Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
    have h0 : ∀ y ∈ Y, 0 ≤ (if {y} ⊆ S then A0 * om S else 0) := fun y _ => by
      split_ifs; exacts [mul_nonneg H.hA0 (om_nonneg S), le_rfl]
    by_cases hX : Disjoint S X
    · by_cases hY : Disjoint S Y
      · rw [if_pos hX, if_pos (Finset.disjoint_union_right.2 ⟨hX, hY⟩), sub_self, abs_zero]
        exact Finset.sum_nonneg h0
      · obtain ⟨y, hy, hy'⟩ := Finset.not_disjoint_iff.1 hY
        rw [if_pos hX, if_neg fun h => hY (Finset.disjoint_union_right.1 h).2, sub_zero, Finset.union_empty]
        refine (co_dd H hr hQ S).trans (le_trans ?_ (Finset.single_le_sum h0 hy'))
        simp [hy]
    · rw [if_neg hX, if_neg fun h => hX (Finset.disjoint_union_right.1 h).1, sub_self, abs_zero]
      exact Finset.sum_nonneg h0
  refine h1.trans ((Finset.sum_le_card_nsmul Y _ (48 * A0 * nu V) fun y _ => ?_).trans (le_of_eq ?_))
  · have := om_sum H {y} (by simp)
    simp only [Finset.card_singleton, pow_one] at this
    calc _ = A0 * ∑ S : Finset V, (if {y} ⊆ S then om S else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
      _ ≤ A0 * (48 * nu V) := mul_le_mul_of_nonneg_left this H.hA0
      _ = _ := by ring
  · rw [nsmul_eq_mul]; ring

/-- **Decorrelation**: inclusion and exclusion. -/
theorem G_dec (H : Ctx L p A B D M P A0) {r : ℕ} (hr : r ≤ 4) {Q : Finset V} (hQ : Q.card ≤ 2) (X Y : Finset V) (hXY : Disjoint X Y) :
    |G L p A r Q ∅ ∅ - G L p A r Q ∅ X - G L p A r Q ∅ Y + G L p A r Q ∅ (X ∪ Y)| ≤ 48 * A0 * (X.card * Y.card) * nu V ^ 2 := by
  have h1 : |G L p A r Q ∅ ∅ - G L p A r Q ∅ X - G L p A r Q ∅ Y + G L p A r Q ∅ (X ∪ Y)| ≤
      ∑ x ∈ X, ∑ y ∈ Y, ∑ S : Finset V, (if {x, y} ⊆ S then A0 * om S else 0) := by
    have e : ∑ x ∈ X, ∑ y ∈ Y, ∑ S : Finset V, (if {x, y} ⊆ S then A0 * om S else 0) =
        ∑ S : Finset V, ∑ x ∈ X, ∑ y ∈ Y, (if {x, y} ⊆ S then A0 * om S else 0) := by
      symm
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_comm]
    rw [e, G, G, G, G, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
    have h0 : ∀ x ∈ X, ∀ y ∈ Y, 0 ≤ (if {x, y} ⊆ S then A0 * om S else 0) := fun x _ y _ => by
      split_ifs; exacts [mul_nonneg H.hA0 (om_nonneg S), le_rfl]
    have hn : 0 ≤ ∑ x ∈ X, ∑ y ∈ Y, (if {x, y} ⊆ S then A0 * om S else 0) :=
      Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun y hy => h0 x hx y hy
    have hu : Disjoint S (X ∪ Y) ↔ Disjoint S X ∧ Disjoint S Y := Finset.disjoint_union_right
    by_cases hX : Disjoint S X <;> by_cases hY : Disjoint S Y
    · simpa [hu, hX, hY] using hn
    · simpa [hu, hX, hY] using hn
    · simpa [hu, hX, hY] using hn
    · obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.1 hX
      obtain ⟨y, hy, hy'⟩ := Finset.not_disjoint_iff.1 hY
      simp only [hu, hX, hY, if_false, and_self, sub_zero, add_zero, Finset.disjoint_empty_right, if_true, Finset.union_empty]
      refine (co_dd H hr hQ S).trans ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun x => ∑ y ∈ Y, (if {x, y} ⊆ S then A0 * om S else 0))
        (fun x hx => Finset.sum_nonneg fun y hy => h0 x hx y hy) hx')
      refine le_trans ?_ (Finset.single_le_sum (f := fun y => (if {x, y} ⊆ S then A0 * om S else 0)) (fun y hy => h0 x hx' y hy) hy')
      have : ({x, y} : Finset V) ⊆ S := by intro z; simp; rintro (rfl | rfl) <;> assumption
      simp [this]
  refine h1.trans ?_
  have h2 : ∀ x ∈ X, ∀ y ∈ Y, ∑ S : Finset V, (if {x, y} ⊆ S then A0 * om S else 0) ≤ 48 * A0 * nu V ^ 2 := by
    intro x hx y hy
    have hxy : x ≠ y := fun h => Finset.disjoint_left.1 hXY hx (h ▸ hy)
    have := om_sum H {x, y} (by rw [Finset.card_pair hxy]; norm_num)
    rw [Finset.card_pair hxy] at this
    calc _ = A0 * ∑ S : Finset V, (if {x, y} ⊆ S then om S else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
      _ ≤ A0 * (48 * nu V ^ 2) := mul_le_mul_of_nonneg_left this H.hA0
      _ = _ := by ring
  calc _ ≤ ∑ x ∈ X, ∑ y ∈ Y, 48 * A0 * nu V ^ 2 := Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => h2 x hx y hy
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end
end Dense
