import Dense.Pair
import Dense.Perm2

/-!
# The remainders: cycles of length at least three through the marked edges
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

/-- The size of the entry between the marked edge `ρ` and the vertex `i`. -/
def ua (A : Matrix (V ⊕ Fin 2) (V ⊕ Fin 2) ℝ) (ρ : Fin 2) (i : V) : ℝ := |A (.inr ρ) (.inl i)|

theorem ua_nonneg (ρ : Fin 2) (i : V) : 0 ≤ ua A ρ i := abs_nonneg _

theorem ua_sum (H : Ctx L p A B D M P A0) (ρ : Fin 2) : ∑ i, ua A ρ i ≤ B * nu V := by
  have := H.row (.inr ρ) (univ.disjSum ∅)
  rwa [Finset.sum_disjSum, Finset.sum_empty, add_zero] at this

/-- Pairs of distinct points. -/
def pq (u : V → ℝ) (T : Finset V) : ℝ := (∑ i ∈ T, u i) ^ 2 - ∑ i ∈ T, u i ^ 2

theorem pq_eq (u : V → ℝ) (T : Finset V) : pq u T = ∑ j ∈ T, u j * ∑ i ∈ T.erase j, u i := by
  have : ∀ j ∈ T, u j * ∑ i ∈ T.erase j, u i = u j * (∑ i ∈ T, u i) - u j ^ 2 := fun j hj => by
    rw [← Finset.add_sum_erase T u hj]; ring
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, pq, sq]

theorem om_pq (H : Ctx L p A B D M P A0) {u : V → ℝ} (h0 : ∀ i, 0 ≤ u i) :
    ∑ S : Finset V, om S * pq u S ≤ 48 * nu V ^ 2 * (∑ i, u i) ^ 2 := by
  have h1 : ∀ S : Finset V, om S * pq u S = ∑ j, ∑ i, if i ≠ j then u j * u i * (if {i, j} ⊆ S then om S else 0) else 0 := by
    intro S
    rw [pq_eq, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S)]
    · apply Finset.sum_congr rfl; intro j hj
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (S.erase j))]
      · apply Finset.sum_congr rfl; intro i hi
        obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hi
        rw [if_pos h1, if_pos (by intro z; simp; rintro (rfl | rfl) <;> assumption)]; ring
      · intro i _ hi
        by_cases h : i = j
        · simp [h]
        · rw [if_pos h, if_neg, mul_zero]
          intro h'; exact hi (Finset.mem_erase.2 ⟨h, h' (by simp)⟩)
    · intro j _ hj
      apply Finset.sum_eq_zero; intro i _
      split_ifs with h h'
      · exact absurd (h' (by simp)) hj
      · simp
      · rfl
  rw [Finset.sum_congr rfl fun S _ => h1 S, Finset.sum_comm]
  have h2 : ∀ j, ∑ S : Finset V, ∑ i, (if i ≠ j then u j * u i * (if {i, j} ⊆ S then om S else 0) else 0) ≤ ∑ i, u j * u i * (48 * nu V ^ 2) := by
    intro j
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum; intro i _
    have hn : 0 ≤ u j * u i := mul_nonneg (h0 j) (h0 i)
    by_cases h : i ≠ j
    · simp only [h, if_true, ne_eq, not_false_eq_true]
      rw [← Finset.mul_sum]
      have := om_sum H {i, j} (by rw [Finset.card_pair h]; norm_num)
      rw [Finset.card_pair h] at this
      gcongr
    · simp only [h, if_false, Finset.sum_const_zero]
      have := H.nu_pos; positivity
  refine (Finset.sum_le_sum fun j _ => h2 j).trans (le_of_eq ?_)
  simp only [← Finset.sum_mul, ← Finset.mul_sum]; ring

theorem om_single (H : Ctx L p A B D M P A0) {u : V → ℝ} (h0 : ∀ i, 0 ≤ u i) :
    ∑ S : Finset V, om S * ∑ i ∈ S, u i ≤ 48 * nu V * ∑ i, u i := by
  have h1 : ∀ S : Finset V, om S * ∑ i ∈ S, u i = ∑ i, u i * (if {i} ⊆ S then om S else 0) := by
    intro S
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S)]
    · exact Finset.sum_congr rfl fun i hi => by rw [if_pos (by simpa using hi)]; ring
    · intro i _ hi; rw [if_neg (by simpa using hi), mul_zero]
  rw [Finset.sum_congr rfl fun S _ => h1 S, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  rw [← Finset.mul_sum]
  have := om_sum H {i} (by simp)
  simp only [Finset.card_singleton, pow_one] at this
  have := mul_le_mul_of_nonneg_left this (h0 i)
  linarith

theorem rst_le (H : Ctx L p A B D M P A0) (ρ : Fin 2) (T : Finset V) :
    |Rst A (.inr ρ) (T.disjSum ∅)| ≤ (B * nu V) ^ T.card * (T.card * (D * pq (ua A ρ) T)) := by
  have hν := H.nu_pos; have hb := H.b_pos; have hD := H.hD; have hB := H.hB
  have hx : (Sum.inr ρ : V ⊕ Fin 2) ∉ T.disjSum ∅ := by simp
  have h1 := rst_bound (A := A) hx hb fun i _ => H.row i _
  rw [card_ds, Finset.sum_disjSum, Finset.sum_empty, add_zero] at h1
  have h2 : ∑ m ∈ T, |A (.inr ρ) (.inl m)| * (∑ i ∈ (T.disjSum ∅).erase (.inl m), |A i (.inr ρ)|) *
      (∑ k ∈ (T.disjSum ∅).erase (.inl m), |A (.inl m) k|) ≤ (T.card * (D * nu V ^ 2)) * pq (ua A ρ) T := by
    rw [pq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum; intro m hm
    rw [← ds_erase, Finset.sum_disjSum, Finset.sum_empty, add_zero, Finset.sum_disjSum, Finset.sum_empty, add_zero]
    have h4 : ∑ k ∈ T.erase m, |A (.inl m) (.inl k)| ≤ T.card * (D * nu V ^ 2) := by
      calc _ ≤ ((T.erase m).card : ℝ) * (D * nu V ^ 2) := by
            rw [← nsmul_eq_mul]
            exact Finset.sum_le_card_nsmul _ _ _ fun k hk => H.off m k (Finset.ne_of_mem_erase hk).symm
        _ ≤ _ := by
            have : ((T.erase m).card : ℝ) ≤ T.card := by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
            gcongr
    have h5 : ∑ i ∈ T.erase m, |A (.inl i) (.inr ρ)| = ∑ i ∈ T.erase m, ua A ρ i :=
      Finset.sum_congr rfl fun i _ => by rw [H.sym]; rfl
    rw [h5]
    have h6 : 0 ≤ ua A ρ m * ∑ i ∈ T.erase m, ua A ρ i := mul_nonneg (ua_nonneg _ _) (Finset.sum_nonneg fun i _ => ua_nonneg _ _)
    calc _ = (ua A ρ m * ∑ i ∈ T.erase m, ua A ρ i) * ∑ k ∈ T.erase m, |A (.inl m) (.inl k)| := rfl
      _ ≤ (ua A ρ m * ∑ i ∈ T.erase m, ua A ρ i) * (T.card * (D * nu V ^ 2)) := by gcongr
      _ = _ := by ring
  have h3 : nu V ^ 2 * |Rst A (.inr ρ) (T.disjSum ∅)| ≤ nu V ^ 2 * ((B * nu V) ^ T.card * (T.card * (D * pq (ua A ρ) T))) := by
    calc _ ≤ (B * nu V) ^ 2 * |Rst A (.inr ρ) (T.disjSum ∅)| := by
          have : nu V ≤ B * nu V := by nlinarith
          gcongr
      _ ≤ _ := h1
      _ ≤ (B * nu V) ^ T.card * ((T.card * (D * nu V ^ 2)) * pq (ua A ρ) T) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 (by positivity)

theorem pq_nonneg {u : V → ℝ} (h0 : ∀ i, 0 ≤ u i) (T : Finset V) : 0 ≤ pq u T := by
  rw [pq_eq]; exact Finset.sum_nonneg fun j _ => mul_nonneg (h0 j) (Finset.sum_nonneg fun i _ => h0 i)

/-- The remainder with one marked edge. -/
noncomputable def rr (L : List (Ed V)) (p : V → ℝ) (A : Matrix (V ⊕ Fin 2) (V ⊕ Fin 2) ℝ) (ρ : Fin 2) (Q Y X : Finset V) : ℝ :=
  ∑ S : Finset V, if Disjoint S X then co 2 p L (S ∪ Q) * Rst A (.inr ρ) ((S ∪ Y).disjSum ∅) else 0

theorem rr0 (H : Ctx L p A B D M P A0) (ρ : Fin 2) {Q : Finset V} (hQ : Q.card ≤ 2) (X : Finset V) :
    |rr L p A ρ Q ∅ X| ≤ 48 * A0 * D * B ^ 2 * nu V ^ 4 := by
  have hν := H.nu_pos; have hA0 := H.hA0; have hB := H.hB; have hD := H.hD
  have p0 := pq_nonneg (u := ua A ρ) (ua_nonneg ρ)
  have h1 : |rr L p A ρ Q ∅ X| ≤ ∑ S : Finset V, A0 * D * (om S * pq (ua A ρ) S) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
    have := p0 S; have := om_nonneg S
    split_ifs
    · rw [Finset.union_empty]
      refine (co_mul H (by norm_num) (card_union_two hQ).1 (card_union_two hQ).2 (c := D * pq (ua A ρ) S) (by positivity) (k := 1) (by norm_num) ?_).trans
        (le_of_eq (by ring))
      refine (rst_le H ρ S).trans ?_
      have hs : (S.card : ℝ) ≤ S.card + 2 := by linarith
      have := H.b_pos
      calc _ = D * pq (ua A ρ) S * ((S.card : ℝ) * (B * nu V) ^ S.card) := by ring
        _ ≤ _ := by rw [pow_one]; gcongr
    · rw [abs_zero]; positivity
  refine h1.trans ?_
  rw [← Finset.mul_sum]
  have h2 := om_pq H (u := ua A ρ) (ua_nonneg ρ)
  have h3 := ua_sum H ρ
  have h4 : 0 ≤ ∑ i, ua A ρ i := Finset.sum_nonneg fun i _ => ua_nonneg _ _
  calc _ ≤ A0 * D * (48 * nu V ^ 2 * (B * nu V) ^ 2) := by
        refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity); gcongr
    _ = _ := by ring

theorem rr2 (H : Ctx L p A B D M P A0) (ρ : Fin 2) {W : ℝ} (hW : 0 ≤ W) {y z : V} (hyz : y ≠ z) (hy : ua A ρ y ≤ W * nu V ^ 2)
    (hz : ua A ρ z ≤ W * nu V ^ 2) : |rr L p A ρ ∅ {y, z} {y, z}| ≤ 48 * A0 * D * B ^ 2 * (B ^ 2 + 4 * W * B + 4 * W ^ 2) * nu V ^ 6 := by
  have hν := H.nu_pos; have hA0 := H.hA0; have hB := H.hB; have hD := H.hD
  have p0 := pq_nonneg (u := ua A ρ) (ua_nonneg ρ)
  have uy := ua_nonneg (A := A) ρ y; have uz := ua_nonneg (A := A) ρ z
  have h1 : |rr L p A ρ ∅ {y, z} {y, z}| ≤ ∑ S : Finset V, A0 * D * (B * nu V) ^ 2 * (om S * pq (ua A ρ) S +
      4 * (W * nu V ^ 2) * (om S * ∑ i ∈ S, ua A ρ i) + 4 * (W * nu V ^ 2) ^ 2 * om S) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
    have p1 := p0 S; have p2 := om_nonneg S
    have p3 : 0 ≤ ∑ i ∈ S, ua A ρ i := Finset.sum_nonneg fun i _ => ua_nonneg _ _
    split_ifs with h
    · have hyS : y ∉ S := fun h' => Finset.disjoint_left.1 h h' (by simp)
      have hzS : z ∉ S := fun h' => Finset.disjoint_left.1 h h' (by simp)
      have e : S ∪ {y, z} = insert y (insert z S) := by ext x; simp
      have hc : (insert y (insert z S)).card = S.card + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hyz, hyS]), Finset.card_insert_of_notMem hzS]
      have hp : pq (ua A ρ) (insert y (insert z S)) ≤ pq (ua A ρ) S + 4 * (W * nu V ^ 2) * (∑ i ∈ S, ua A ρ i) + 4 * (W * nu V ^ 2) ^ 2 := by
        unfold pq
        rw [Finset.sum_insert (by simp [hyz, hyS]), Finset.sum_insert hzS, Finset.sum_insert (by simp [hyz, hyS]), Finset.sum_insert hzS]
        have : (ua A ρ y + ua A ρ z) * ∑ i ∈ S, ua A ρ i ≤ (2 * (W * nu V ^ 2)) * ∑ i ∈ S, ua A ρ i := by gcongr; linarith
        have : ua A ρ y * ua A ρ z ≤ (W * nu V ^ 2) * (W * nu V ^ 2) := by gcongr
        nlinarith [mul_nonneg uy uz]
      rw [e]
      have := p0 (insert y (insert z S))
      refine (co_mul H (by norm_num) (card_union_two (by simp)).1 (card_union_two (by simp)).2
        (c := D * (B * nu V) ^ 2 * (pq (ua A ρ) S + 4 * (W * nu V ^ 2) * (∑ i ∈ S, ua A ρ i) + 4 * (W * nu V ^ 2) ^ 2)) (by positivity) (k := 1)
        (by norm_num) ?_).trans (le_of_eq (by ring))
      refine (rst_le H ρ _).trans ?_
      rw [hc]; push_cast
      have := H.b_pos
      calc _ = D * (B * nu V) ^ 2 * pq (ua A ρ) (insert y (insert z S)) * (((S.card : ℝ) + 2) ^ 1 * (B * nu V) ^ S.card) := by rw [pow_add]; ring
        _ ≤ _ := by gcongr
    · rw [abs_zero]; positivity
  refine h1.trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h2 := om_pq H (u := ua A ρ) (ua_nonneg ρ)
  have h2' := om_single H (u := ua A ρ) (ua_nonneg ρ)
  have h2'' := om_sum H ∅ (by simp)
  simp only [Finset.empty_subset, if_true, Finset.card_empty, pow_zero, mul_one] at h2''
  have h3 := ua_sum H ρ
  have h4 : 0 ≤ ∑ i, ua A ρ i := Finset.sum_nonneg fun i _ => ua_nonneg _ _
  calc _ ≤ A0 * D * (B * nu V) ^ 2 * (48 * nu V ^ 2 * (B * nu V) ^ 2 + 4 * (W * nu V ^ 2) * (48 * nu V * (B * nu V)) + 4 * (W * nu V ^ 2) ^ 2 * 48) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine add_le_add (add_le_add (h2.trans ?_) (mul_le_mul_of_nonneg_left (h2'.trans ?_) (by positivity))) (mul_le_mul_of_nonneg_left h2'' (by positivity)) <;> gcongr
    _ = _ := by ring

/-! ## Both marked edges move -/

/-- The remainder with both marked edges. -/
noncomputable def rho (L : List (Ed V)) (p : V → ℝ) (A : Matrix (V ⊕ Fin 2) (V ⊕ Fin 2) ℝ) : ℝ :=
  ∑ S : Finset V, co 2 p L S * Rs2 A (.inr 0) (.inr 1) (S.disjSum ∅)

/-- The weight of one pattern: `ν² T ≤ …`. -/
theorem weightPC (H : Ctx L p A B D M P A0) (S : Finset V) {i j k l : V} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hl : l ∈ S) (hij : i ≠ j)
    (hik : i ≠ k) (hjl : j ≠ l) :
    nu V ^ 2 * ∑ σ : Perm (V ⊕ Fin 2), (if PC (.inr 0) (.inr 1) (.inl i) (.inl j) (.inl k) (.inl l) σ then
      wt2 A (insert (.inr 0) (insert (.inr 1) (S.disjSum ∅))) σ else 0) ≤
      ua A 0 j * ua A 0 i * ua A 1 l * ua A 1 k * (1 + D) ^ 2 * nu V ^ (({j, l} : Finset V) \ {i, k}).card * (((S.card : ℝ) + 2) ^ 2 * (B * nu V) ^ S.card) := by
  have hν := H.nu_pos; have hb := H.b_pos; have hD := H.hD; have hB := H.hB
  have h1 := casesPC (A := A) (U0 := S.disjSum ∅) (x := .inr 0) (y := .inr 1) (b := B * nu V) (δ := S.card * (D * nu V ^ 2)) (by simp) (by simp) (by simp) hb
    (by positivity) (fun i _ => H.row i _) (by
      intro q hq
      rcases q with q | q
      · rw [← ds_erase, Finset.sum_disjSum, Finset.sum_empty, add_zero]
        calc _ ≤ ((S.erase q).card : ℝ) * (D * nu V ^ 2) := by
              rw [← nsmul_eq_mul]
              exact Finset.sum_le_card_nsmul _ _ _ fun k hk => H.off q k (Finset.ne_of_mem_erase hk).symm
          _ ≤ _ := by
              have : ((S.erase q).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
              gcongr
      · simp at hq) (i := .inl i) (j := .inl j) (k := .inl k) (l := .inl l) (by simpa) (by simpa) (by simpa) (by simpa) (by simpa) (by simpa) (by simpa)
  have hq : ((({.inl j, .inl l} : Finset (V ⊕ Fin 2))) \ {.inl i, .inl k}).card = (({j, l} : Finset V) \ {i, k}).card := by
    rw [← Finset.card_map (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ Fin 2) (s := ({j, l} : Finset V) \ {i, k})]
    congr 1; ext z; rcases z with z | z <;> simp
  rw [hq, card_ds] at h1
  have hq2 : (({j, l} : Finset V) \ {i, k}).card ≤ 2 := (Finset.card_le_card Finset.sdiff_subset).trans Finset.card_le_two
  set q := (({j, l} : Finset V) \ {i, k}).card
  set T := ∑ σ : Perm (V ⊕ Fin 2), (if PC (.inr 0) (.inr 1) (.inl i) (.inl j) (.inl k) (.inl l) σ then
      wt2 A (insert (.inr 0) (insert (.inr 1) (S.disjSum ∅))) σ else 0)
  have hT : 0 ≤ T := Finset.sum_nonneg fun σ _ => by split_ifs; exacts [wt2_nonneg _ _ _, le_rfl]
  have hs0 : (0 : ℝ) ≤ S.card := by positivity
  have h2 : ((S.card : ℝ) * D) ^ q ≤ (1 + D) ^ 2 * ((S.card : ℝ) + 2) ^ 2 := by
    calc ((S.card : ℝ) * D) ^ q ≤ (((S.card : ℝ) + 2) * (1 + D)) ^ q := by gcongr <;> linarith
      _ ≤ (((S.card : ℝ) + 2) * (1 + D)) ^ 2 := pow_le_pow_right₀ (by nlinarith) hq2
      _ = _ := by ring
  have hc : 0 ≤ ua A 0 j * ua A 0 i * ua A 1 l * ua A 1 k := by
    have := ua_nonneg (A := A); exact mul_nonneg (mul_nonneg (mul_nonneg (this _ _) (this _ _)) (this _ _)) (this _ _)
  have e1 : |A (.inr 0) (.inl j)| * |A (.inl i) (.inr 0)| * |A (.inr 1) (.inl l)| * |A (.inl k) (.inr 1)| = ua A 0 j * ua A 0 i * ua A 1 l * ua A 1 k := by
    rw [H.sym (.inl i), H.sym (.inl k)]; rfl
  rw [e1] at h1
  have h3 : nu V ^ q * (nu V ^ 2 * T) ≤ nu V ^ q * (ua A 0 j * ua A 0 i * ua A 1 l * ua A 1 k * (1 + D) ^ 2 * nu V ^ q *
      (((S.card : ℝ) + 2) ^ 2 * (B * nu V) ^ S.card)) := by
    calc _ = nu V ^ (2 + q) * T := by ring
      _ ≤ (B * nu V) ^ (2 + q) * T := by
          have : nu V ≤ B * nu V := by nlinarith
          gcongr
      _ ≤ _ := h1
      _ = ua A 0 j * ua A 0 i * ua A 1 l * ua A 1 k * nu V ^ (2 * q) * (((S.card : ℝ) * D) ^ q * (B * nu V) ^ S.card) := by
          rw [show (S.card : ℝ) * (D * nu V ^ 2) = (S.card * D) * nu V ^ 2 by ring, mul_pow, ← pow_mul]; ring
      _ ≤ ua A 0 j * ua A 0 i * ua A 1 l * ua A 1 k * nu V ^ (2 * q) * (((1 + D) ^ 2 * ((S.card : ℝ) + 2) ^ 2) * (B * nu V) ^ S.card) := by gcongr
      _ = _ := by rw [two_mul, pow_add]; ring
  exact le_of_mul_le_mul_left h3 (by positivity)

theorem weightPA (H : Ctx L p A B D M P A0) (S : Finset V) {ρ τ : Fin 2} (hρ : ρ ≠ τ) {i l : V} (hi : i ∈ S) (hl : l ∈ S) :
    nu V ^ 2 * ∑ σ : Perm (V ⊕ Fin 2), (if PA (.inr ρ) (.inr τ) (.inl i) (.inl l) σ then
      wt2 A (insert (.inr ρ) (insert (.inr τ) (S.disjSum ∅))) σ else 0) ≤
      nu V * |A (.inr 0) (.inr 1)| * ua A ρ i * ua A τ l * (1 + D) ^ 2 * nu V ^ (({l} : Finset V) \ {i}).card *
        (((S.card : ℝ) + 2) ^ 2 * (B * nu V) ^ S.card) := by
  have hν := H.nu_pos; have hb := H.b_pos; have hD := H.hD; have hB := H.hB
  have h1 := casesPA (A := A) (U0 := S.disjSum ∅) (x := .inr ρ) (y := .inr τ) (b := B * nu V) (δ := S.card * (D * nu V ^ 2)) (by simp) (by simp) (by simpa) hb
    (by positivity) (fun i _ => H.row i _) (by
      intro q hq
      rcases q with q | q
      · rw [← ds_erase, Finset.sum_disjSum, Finset.sum_empty, add_zero]
        calc _ ≤ ((S.erase q).card : ℝ) * (D * nu V ^ 2) := by
              rw [← nsmul_eq_mul]
              exact Finset.sum_le_card_nsmul _ _ _ fun k hk => H.off q k (Finset.ne_of_mem_erase hk).symm
          _ ≤ _ := by
              have : ((S.erase q).card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
              gcongr
      · simp at hq) (i := .inl i) (l := .inl l) (by simpa) (by simpa)
  have hq : ((({.inl l} : Finset (V ⊕ Fin 2))) \ {.inl i}).card = (({l} : Finset V) \ {i}).card := by
    rw [← Finset.card_map (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ V ⊕ Fin 2) (s := ({l} : Finset V) \ {i})]
    congr 1; ext z; rcases z with z | z <;> simp
  rw [hq, card_ds] at h1
  have hq2 : (({l} : Finset V) \ {i}).card ≤ 2 := (Finset.card_le_card Finset.sdiff_subset).trans (by simp)
  set q := (({l} : Finset V) \ {i}).card
  set T := ∑ σ : Perm (V ⊕ Fin 2), (if PA (.inr ρ) (.inr τ) (.inl i) (.inl l) σ then
      wt2 A (insert (.inr ρ) (insert (.inr τ) (S.disjSum ∅))) σ else 0)
  have hT : 0 ≤ T := Finset.sum_nonneg fun σ _ => by split_ifs; exacts [wt2_nonneg _ _ _, le_rfl]
  have hs0 : (0 : ℝ) ≤ S.card := by positivity
  have h2 : ((S.card : ℝ) * D) ^ q ≤ (1 + D) ^ 2 * ((S.card : ℝ) + 2) ^ 2 := by
    calc ((S.card : ℝ) * D) ^ q ≤ (((S.card : ℝ) + 2) * (1 + D)) ^ q := by gcongr <;> linarith
      _ ≤ (((S.card : ℝ) + 2) * (1 + D)) ^ 2 := pow_le_pow_right₀ (by nlinarith) hq2
      _ = _ := by ring
  have u1 := ua_nonneg (A := A) ρ i; have u2 := ua_nonneg (A := A) τ l
  have eK : |A (.inr ρ) (.inr τ)| = |A (.inr 0) (.inr 1)| := by
    fin_cases ρ <;> fin_cases τ
    · simp at hρ
    · rfl
    · exact congrArg _ (H.sym _ _)
    · simp at hρ
  have e1 : |A (.inr ρ) (.inr τ)| * |A (.inl i) (.inr ρ)| * |A (.inr τ) (.inl l)| = |A (.inr 0) (.inr 1)| * ua A ρ i * ua A τ l := by
    rw [H.sym (.inl i), eK]; rfl
  rw [e1] at h1
  have hK : 0 ≤ |A (.inr 0) (.inr 1)| := abs_nonneg _
  have h3 : nu V ^ q * (nu V ^ 2 * T) ≤ nu V ^ q * (nu V * |A (.inr 0) (.inr 1)| * ua A ρ i * ua A τ l * (1 + D) ^ 2 * nu V ^ q *
      (((S.card : ℝ) + 2) ^ 2 * (B * nu V) ^ S.card)) := by
    calc _ = nu V * (nu V ^ (1 + q) * T) := by ring
      _ ≤ nu V * ((B * nu V) ^ (1 + q) * T) := by
          have : nu V ≤ B * nu V := by nlinarith
          gcongr
      _ ≤ nu V * _ := mul_le_mul_of_nonneg_left h1 hν.le
      _ = nu V * (|A (.inr 0) (.inr 1)| * ua A ρ i * ua A τ l * nu V ^ (2 * q) * (((S.card : ℝ) * D) ^ q * (B * nu V) ^ S.card)) := by
          rw [show (S.card : ℝ) * (D * nu V ^ 2) = (S.card * D) * nu V ^ 2 by ring, mul_pow, ← pow_mul]; ring
      _ ≤ nu V * (|A (.inr 0) (.inr 1)| * ua A ρ i * ua A τ l * nu V ^ (2 * q) * (((1 + D) ^ 2 * ((S.card : ℝ) + 2) ^ 2) * (B * nu V) ^ S.card)) := by gcongr
      _ = _ := by rw [two_mul, pow_add]; ring
  exact le_of_mul_le_mul_left h3 (by positivity)

end
end Dense
