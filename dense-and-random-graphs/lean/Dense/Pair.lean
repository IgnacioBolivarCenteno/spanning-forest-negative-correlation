import Dense.Corr

/-!
# Two hits, and added vertices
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

theorem Ctx.diag (H : Ctx L p A B D M P A0) (i : V) : |A (.inl i) (.inl i)| ≤ B * nu V := by simpa using H.row (.inl i) {.inl i}

noncomputable def K2 (B D M P A0 : ℝ) : ℝ :=
  (48 * A0) ^ 2 * (2 * B + 2) + K1 B D M P A0 * (1 + 2 * P + M * B) + 2 * (48 * A0) ^ 2 * (M * (D ^ 2 + D ^ 3))

/-- **The main lower bound.** -/
theorem pair_lower (H : Ctx L p A B D M P A0) (h0 : ∀ i j, 0 ≤ wL L i j) (hii : ∀ i, wL L i i = 0) (hd : ∀ i, 0 ≤ A (.inl i) (.inl i))
    {i k : V} (hik : i ≠ k) :
    Xi L p A 2 ∅ ^ 2 * (wL L k i + ∑ j, wL L i j * wL L k j * A (.inl j) (.inl j) ^ 2) - K2 B D M P A0 * (wL L k i * nu V + nu V ^ 2) ≤
      Fi L p A 2 i {i} * Fi L p A 2 k {k} - Xi L p A 2 ∅ * G L p A 2 {k, i} ∅ {k, i} := by
  have hν := H.nu_pos; have hν1 := H.nu_le; have hA0 := H.hA0; have hB := H.hB; have hD := H.hD; have hM := H.hM; have hP := H.hP
  have hK1 := K1_nonneg H
  have g0 : 0 ≤ 48 * A0 := by positivity
  have e1 := hit0 H (r := 2) (by norm_num) k ∅
  have e2 := G_hit H (r := 2) (by norm_num) (Q := {i}) (X := {k, i}) (by simp) (i := k) (by simp) (by simpa using hik.symm) (by simp)
  have d1 := delta H (i := i) (X := {k}) (by simpa using hik) (by simp)
  have d3 := delta_crude H (r := 3) le_rfl (i := i) (X := {k}) (by simpa using hik) (by simp)
  have dj : ∀ j ∈ ({k, i} : Finset V)ᶜ, |Fi L p A 2 i {i} * Xi L p A 2 (insert j {k}) - Xi L p A 2 ∅ * G L p A 2 {i} ∅ (insert j {k, i}) +
      Xi L p A 2 ∅ ^ 2 * (wL L i j * A (.inl j) (.inl j) + wL L i k * A (.inl k) (.inl k))| ≤ K1 B D M P A0 * nu V ^ 2 := by
    intro j hj
    have hj' : j ≠ k ∧ j ≠ i := by simpa using hj
    have := delta H (i := i) (X := {j, k}) (by simp [hik, hj'.2.symm]) Finset.card_le_two
    rw [Finset.sum_pair hj'.1] at this
    have e : insert i ({j, k} : Finset V) = insert j {k, i} := by ext x; simp; tauto
    rw [e] at this; exact this
  rw [show insert k (∅ : Finset V) = {k} from rfl] at e1
  have hsplit : ({k} : Finset V)ᶜ = insert i ({k, i} : Finset V)ᶜ := by
    ext x; simp only [mem_compl, mem_singleton, mem_insert]
    by_cases h : x = i <;> simp [h, hik]
  rw [hsplit, Finset.sum_insert (by simp)] at e1
  rw [Finset.sum_singleton] at d1 e2
  have er : ({i} : Finset V).erase i = ∅ := by simp
  have ep : insert i ({k} : Finset V) = {k, i} := by ext x; simp [or_comm]
  rw [er] at e2
  rw [ep] at d1 d3 e1
  have ew : wL L i k = wL L k i := wL_symm L i k
  rw [ew] at d1 dj
  push_cast at e1 e2
  set ν := nu V
  set X0 := Xi L p A 2 ∅
  set w := wL L k i
  have w0 : 0 ≤ w := h0 _ _
  have wM : w ≤ M := (le_abs_self _).trans (H.hw k i)
  have b0 : |X0| ≤ 48 * A0 := Xi_le H (by norm_num) _
  set F0 := Fi L p A 2 i {i}
  have bF : |F0| ≤ 48 * A0 := Fi_le H (by norm_num) _ _
  set Fk := Fi L p A 2 k {k}
  set F2 := G L p A 2 {k, i} ∅ {k, i}
  change |Fk - (Xi L p A 2 {k} + 2 * p k * Xi L p A 3 {k} - (w * A (.inl i) (.inl i) * Xi L p A 2 {k, i} +
    ∑ j ∈ ({k, i} : Finset V)ᶜ, wL L k j * A (.inl j) (.inl j) * Xi L p A 2 (insert j {k})))| ≤ _ at e1
  · set T := ∑ j ∈ ({k, i} : Finset V)ᶜ, wL L k j * A (.inl j) (.inl j) * (F0 * Xi L p A 2 (insert j {k}) - X0 * G L p A 2 {i} ∅ (insert j {k, i}) +
      X0 ^ 2 * (wL L i j * A (.inl j) (.inl j) + w * A (.inl k) (.inl k))) with hT
    have bT : |T| ≤ M * B * (K1 B D M P A0 * ν ^ 2) := sum_a' H k _ _ (by positivity) dj
    set E1 := Fk - _ with hE1
    set E2 := F2 - _ with hE2
    set DD1 := F0 * Xi L p A 2 {k} - X0 * Fi L p A 2 i {k, i} + X0 ^ 2 * (w * A (.inl k) (.inl k)) with hDD1
    set DD3 := F0 * Xi L p A 3 {k} - X0 * Fi L p A 3 i {k, i} with hDD3
    have sT : T = F0 * (∑ j ∈ ({k, i} : Finset V)ᶜ, wL L k j * A (.inl j) (.inl j) * Xi L p A 2 (insert j {k})) -
        X0 * (∑ j ∈ ({k, i} : Finset V)ᶜ, wL L k j * A (.inl j) (.inl j) * G L p A 2 {i} ∅ (insert j {k, i})) +
        X0 ^ 2 * (∑ j, wL L i j * wL L k j * A (.inl j) (.inl j) ^ 2) +
        X0 ^ 2 * (w * A (.inl k) (.inl k)) * ∑ j ∈ ({k, i} : Finset V)ᶜ, wL L k j * A (.inl j) (.inl j) := by
      have : ∑ j, wL L i j * wL L k j * A (.inl j) (.inl j) ^ 2 = ∑ j ∈ ({k, i} : Finset V)ᶜ, wL L i j * wL L k j * A (.inl j) (.inl j) ^ 2 := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj
        have : j = k ∨ j = i := by simp at hj; tauto
        rcases this with rfl | rfl <;> simp [hii]
      rw [this, hT, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have key : F0 * Fk - X0 * F2 = X0 ^ 2 * (w + ∑ j, wL L i j * wL L k j * A (.inl j) (.inl j) ^ 2) +
        X0 ^ 2 * (w * A (.inl k) (.inl k)) * (∑ j ∈ ({k, i} : Finset V)ᶜ, wL L k j * A (.inl j) (.inl j)) +
        DD1 - X0 ^ 2 * (w * A (.inl k) (.inl k)) + 2 * p k * DD3 - T - w * (X0 * (X0 - Xi L p A 2 {k, i})) -
        w * (A (.inl i) (.inl i) * (F0 * Xi L p A 2 {k, i})) + F0 * E1 - X0 * E2 := by
      rw [sT, hE1, hE2, hDD1, hDD3]; simp only [Fi, Xi]; ring
    have pos : 0 ≤ X0 ^ 2 * (w * A (.inl k) (.inl k)) * (∑ j ∈ ({k, i} : Finset V)ᶜ, wL L k j * A (.inl j) (.inl j)) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg w0 (hd k))) (Finset.sum_nonneg fun j _ => mul_nonneg (h0 _ _) (hd j))
    have hxd := Xi_diff H (r := 2) (by norm_num) (Finset.empty_subset ({k, i} : Finset V)) (m := 2) (by simpa using Finset.card_le_two)
    have hxk := Xi_le H (r := 2) (by norm_num) ({k, i} : Finset V)
    have hpk := H.hp k
    have u1 : X0 ^ 2 * (w * A (.inl k) (.inl k)) ≤ (48 * A0) ^ 2 * (w * (B * ν)) := by
      have h1 : X0 ^ 2 ≤ (48 * A0) ^ 2 := by rw [← sq_abs]; gcongr
      have h2 := (le_abs_self _).trans (H.diag k)
      have h3 := hd k
      gcongr
    have u2 : |2 * p k * DD3| ≤ 2 * (P * ν) * (K1 B D M P A0 * ν) := by rw [abs_mul, abs_mul, abs_two]; gcongr
    have u3 : w * (X0 * (X0 - Xi L p A 2 {k, i})) ≤ w * (48 * A0 * (48 * A0 * 2 * ν)) := by
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) w0
      rw [abs_mul]; gcongr; exact hxd
    have u4 : w * (A (.inl i) (.inl i) * (F0 * Xi L p A 2 {k, i})) ≤ w * (B * ν * (48 * A0 * (48 * A0))) := by
      refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) w0
      rw [abs_mul, abs_mul]; have := H.diag i; gcongr
    have u5 : |F0 * E1| ≤ 48 * A0 * (48 * A0 * M * (D ^ 2 + D ^ 3) * ν ^ 2) := by rw [abs_mul]; gcongr
    have u6 : |X0 * E2| ≤ 48 * A0 * (48 * A0 * M * (D ^ 2 + D ^ 3) * ν ^ 2) := by rw [abs_mul]; gcongr
    have z1 : 0 ≤ w * ν * (K1 B D M P A0 * (1 + 2 * P + M * B) + 2 * (48 * A0) ^ 2 * (M * (D ^ 2 + D ^ 3))) := by positivity
    have z2 : 0 ≤ ν ^ 2 * ((48 * A0) ^ 2 * (2 * B + 2)) := by positivity
    rw [key]
    unfold K2
    linarith [(abs_le.1 d1).1, (abs_le.1 u2).1, (abs_le.1 bT).2, (abs_le.1 u5).1, (abs_le.1 u6).2]

/-! ## Added vertices -/

theorem dd_union (S : Finset V) (a : V) (T : Finset V) : S ∪ insert a T = insert a (S ∪ T) := Finset.union_insert a S T

theorem add_two (H : Ctx L p A B D M P A0) {r : ℕ} (hr : r ≤ 4) {Q X : Finset V} (hQ : Q.card ≤ 2) {a b : V} (hab : a ≠ b) (ha : a ∈ X)
    (hb : b ∈ X) : |G L p A r Q {a, b} X - A (.inl a) (.inl a) * A (.inl b) (.inl b) * G L p A r Q ∅ X| ≤
      48 * (A0 * (9 * (D ^ 2 + D ^ 3) * B)) * nu V ^ 4 := by
  have hν := H.nu_pos; have hA0 := H.hA0; have hB := H.hB; have hD := H.hD
  have e : G L p A r Q {a, b} X - A (.inl a) (.inl a) * A (.inl b) (.inl b) * G L p A r Q ∅ X =
      ∑ S : Finset V, if Disjoint S X then co r p L (S ∪ Q) * (dd A (insert a (insert b S)) - A (.inl a) (.inl a) * A (.inl b) (.inl b) * dd A S) else 0 := by
    rw [G, G, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro S _
    split_ifs
    · rw [dd_union, Finset.union_empty, show S ∪ {b} = insert b S by rw [Finset.union_comm]; rfl]; ring
    · simp
  rw [e]
  have := sum_le H ∅ (by simp) (fun S => if Disjoint S X then co r p L (S ∪ Q) * (dd A (insert a (insert b S)) -
    A (.inl a) (.inl a) * A (.inl b) (.inl b) * dd A S) else 0) (c := A0 * (9 * (D ^ 2 + D ^ 3) * B * nu V ^ 4)) (by positivity) (by
      intro S _
      split_ifs with h
      · exact co_mul H hr (card_union_two hQ).1 (card_union_two hQ).2 (by positivity) (by norm_num)
          (dd_two H (fun h' => Finset.disjoint_left.1 h h' ha) (fun h' => Finset.disjoint_left.1 h h' hb) hab)
      · rw [abs_zero]; have := om_nonneg S; positivity) (by simp)
  refine this.trans (le_of_eq ?_)
  simp; ring

theorem add_one_le (H : Ctx L p A B D M P A0) {r : ℕ} (hr : r ≤ 4) {Q X : Finset V} (hQ : Q.card ≤ 2) {a : V} (ha : a ∈ X) :
    |G L p A r Q {a} X| ≤ 48 * (A0 * B) * nu V := by
  have hν := H.nu_pos; have hA0 := H.hA0; have hB := H.hB
  have := sum_le H ∅ (by simp) (fun S => if Disjoint S X then co r p L (S ∪ Q) * dd A (S ∪ {a}) else 0) (c := A0 * (B * nu V)) (by positivity) (by
      intro S _
      split_ifs with h
      · refine co_mul H hr (card_union_two hQ).1 (card_union_two hQ).2 (by positivity) (k := 0) (by norm_num) ?_
        have h1 := dd_le H (S ∪ {a})
        rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 fun h' => Finset.disjoint_left.1 h h' ha), Finset.card_singleton,
          pow_succ] at h1
        rw [pow_zero, one_mul, mul_comm]; exact h1
      · rw [abs_zero]; have := om_nonneg S; positivity) (by simp)
  refine this.trans (le_of_eq ?_)
  simp; ring

theorem add_four (H : Ctx L p A B D M P A0) {r : ℕ} (hr : r ≤ 4) {X : Finset V} {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X) :
    |G L p A r ∅ {a, b, c, d} X - A (.inl a) (.inl a) * A (.inl b) (.inl b) * (A (.inl c) (.inl c) * A (.inl d) (.inl d)) * G L p A r ∅ ∅ X| ≤
      48 * (A0 * (81 * (D ^ 2 + D ^ 3) * B ^ 3)) * nu V ^ 6 := by
  have hν := H.nu_pos; have hA0 := H.hA0; have hB := H.hB; have hD := H.hD
  set t := A (.inl a) (.inl a) * A (.inl b) (.inl b) * (A (.inl c) (.inl c) * A (.inl d) (.inl d)) with ht
  have e : G L p A r ∅ {a, b, c, d} X - t * G L p A r ∅ ∅ X =
      ∑ S : Finset V, if Disjoint S X then co r p L (S ∪ ∅) * (dd A (insert a (insert b (insert c (insert d S)))) - t * dd A S) else 0 := by
    rw [G, G, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro S _
    split_ifs
    · rw [dd_union, dd_union, dd_union, Finset.union_empty, show S ∪ {d} = insert d S by rw [Finset.union_comm]; rfl]; ring
    · simp
  rw [e]
  have := sum_le H ∅ (by simp) (fun S => if Disjoint S X then co r p L (S ∪ ∅) * (dd A (insert a (insert b (insert c (insert d S)))) -
    t * dd A S) else 0) (c := A0 * (81 * (D ^ 2 + D ^ 3) * B ^ 3 * nu V ^ 6)) (by positivity) (by
      intro S _
      split_ifs with h
      · refine co_mul H hr (card_union_two (by simp)).1 (card_union_two (by simp)).2 (by positivity) (k := 3) (by norm_num) ?_
        have n : ∀ {x}, x ∈ X → x ∉ S := fun hx h' => Finset.disjoint_left.1 h h' hx
        have h1 := dd_two H (S := S) (n hc) (n hd) hcd
        have h2 := dd_two H (S := insert c (insert d S)) (a := a) (b := b) (by simp [hac, had, n ha]) (by simp [hbc, hbd, n hb]) hab
        rw [Finset.card_insert_of_notMem (by simp [hcd, n hc]), Finset.card_insert_of_notMem (n hd)] at h2
        push_cast at h2
        have e3 : dd A (insert a (insert b (insert c (insert d S)))) - t * dd A S =
          (dd A (insert a (insert b (insert c (insert d S)))) - A (.inl a) (.inl a) * A (.inl b) (.inl b) * dd A (insert c (insert d S))) +
          A (.inl a) (.inl a) * A (.inl b) (.inl b) * (dd A (insert c (insert d S)) - A (.inl c) (.inl c) * A (.inl d) (.inl d) * dd A S) := by
          rw [ht]; ring
        rw [e3]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have ta := H.diag a; have tb := H.diag b
        have s0 : (0 : ℝ) ≤ S.card := by positivity
        have s1 : ((S.card : ℝ) + 1 + 1 + 2) ^ 3 ≤ 8 * ((S.card : ℝ) + 2) ^ 3 := by
          calc ((S.card : ℝ) + 1 + 1 + 2) ^ 3 ≤ (2 * ((S.card : ℝ) + 2)) ^ 3 := by gcongr; linarith
            _ = _ := by ring
        calc _ ≤ 9 * (D ^ 2 + D ^ 3) * B * nu V ^ 4 * ((8 * ((S.card : ℝ) + 2) ^ 3) * (B * nu V) ^ (S.card + 1 + 1)) +
              (B * nu V) * (B * nu V) * (9 * (D ^ 2 + D ^ 3) * B * nu V ^ 4 * (((S.card : ℝ) + 2) ^ 3 * (B * nu V) ^ S.card)) := by
              refine add_le_add (h2.trans ?_) (by gcongr)
              gcongr
          _ = _ := by rw [pow_succ, pow_succ]; ring
      · rw [abs_zero]; have := om_nonneg S; positivity) (by simp)
  refine this.trans (le_of_eq ?_)
  simp; ring

noncomputable def C2 (B D A0 : ℝ) : ℝ := 48 * (A0 * (9 * (D ^ 2 + D ^ 3) * B))
noncomputable def C4 (B D A0 : ℝ) : ℝ := 48 * (A0 * (81 * (D ^ 2 + D ^ 3) * B ^ 3))
noncomputable def K3 (B D M P A0 : ℝ) : ℝ := 2 * (48 * A0) * C2 B D A0 + B ^ 3 * (48 * A0) ^ 2 + B ^ 2 * K1 B D M P A0
noncomputable def K4 (B D M P A0 : ℝ) : ℝ := 48 * A0 * C4 B D A0 + 2 * C2 B D A0 * B ^ 2 * (48 * A0) + C2 B D A0 ^ 2 + 8 * (48 * A0) ^ 2 * B ^ 4

/-- The term with one hit and two added vertices. -/
theorem U_hit (H : Ctx L p A B D M P A0) (h0 : ∀ i j, 0 ≤ wL L i j) (hd : ∀ i, 0 ≤ A (.inl i) (.inl i))
    {a b k : V} (hab : a ≠ b) (hk : k ∉ ({a, b} : Finset V)) :
    -(K3 B D M P A0 * (nu V ^ 4 + (wL L k a + wL L k b) * nu V ^ 3)) ≤
      G L p A 2 ∅ {a, b} {a, b} * Fi L p A 2 k {k} - Xi L p A 2 ∅ * G L p A 2 {k} {a, b} (insert k {a, b}) := by
  have hν := H.nu_pos; have hA0 := H.hA0; have hB := H.hB; have hD := H.hD; have hK1 := K1_nonneg H
  have hC2 : 0 ≤ C2 B D A0 := by unfold C2; positivity
  have h1 := add_two H (r := 2) (by norm_num) (Q := ∅) (X := {a, b}) (by simp) hab (by simp) (by simp)
  have h2 := add_two H (r := 2) (by norm_num) (Q := {k}) (X := insert k {a, b}) (by simp) hab (by simp) (by simp)
  have h3 := delta H hk Finset.card_le_two
  rw [Finset.sum_pair hab] at h3
  have b1 := Fi_le H (r := 2) (by norm_num) k {k}
  have b2 := Xi_le H (r := 2) (by norm_num) ∅
  change |_ - A (.inl a) (.inl a) * A (.inl b) (.inl b) * Xi L p A 2 {a, b}| ≤ C2 B D A0 * _ at h1
  change |_ - A (.inl a) (.inl a) * A (.inl b) (.inl b) * Fi L p A 2 k (insert k {a, b})| ≤ C2 B D A0 * _ at h2
  have ta := H.diag a; have tb := H.diag b
  have pa := hd a; have pb := hd b
  rw [abs_of_nonneg pa] at ta
  rw [abs_of_nonneg pb] at tb
  have wa := h0 k a; have wb := h0 k b
  set ν := nu V
  set X0 := Xi L p A 2 ∅
  set F := Fi L p A 2 k {k}
  set ga := A (.inl a) (.inl a)
  set gb := A (.inl b) (.inl b)
  set E1 := _ - ga * gb * Xi L p A 2 {a, b} with hE1
  set E2 := _ - ga * gb * Fi L p A 2 k (insert k {a, b}) with hE2
  set E3 := _ + X0 ^ 2 * (wL L k a * ga + wL L k b * gb) with hE3
  have key : G L p A 2 ∅ {a, b} {a, b} * F - X0 * G L p A 2 {k} {a, b} (insert k {a, b}) =
      E1 * F - X0 * E2 + ga * gb * E3 - ga * gb * (X0 ^ 2 * (wL L k a * ga + wL L k b * gb)) := by rw [hE1, hE2, hE3]; ring
  have u1 : |E1 * F| ≤ C2 B D A0 * ν ^ 4 * (48 * A0) := by rw [abs_mul]; gcongr
  have u2 : |X0 * E2| ≤ 48 * A0 * (C2 B D A0 * ν ^ 4) := by rw [abs_mul]; gcongr
  have u3 : |ga * gb * E3| ≤ (B * ν) * (B * ν) * (K1 B D M P A0 * ν ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_nonneg pa, abs_of_nonneg pb]; gcongr
  have u4 : ga * gb * (X0 ^ 2 * (wL L k a * ga + wL L k b * gb)) ≤ (B * ν) * (B * ν) * ((48 * A0) ^ 2 * (wL L k a * (B * ν) + wL L k b * (B * ν))) := by
    have : X0 ^ 2 ≤ (48 * A0) ^ 2 := by rw [← sq_abs]; gcongr
    gcongr
  have z1 : 0 ≤ (wL L k a + wL L k b) * ν ^ 3 * (2 * (48 * A0) * C2 B D A0 + B ^ 2 * K1 B D M P A0) := by positivity
  have z2 : 0 ≤ ν ^ 4 * (B ^ 3 * (48 * A0) ^ 2) := by positivity
  rw [key]
  unfold K3
  linarith [(abs_le.1 u1).1, (abs_le.1 u2).2, (abs_le.1 u3).1]

/-- The term with four added vertices. -/
theorem U_four (H : Ctx L p A B D M P A0) {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    |G L p A 2 ∅ {a, b} {a, b} * G L p A 2 ∅ {c, d} {c, d} - Xi L p A 2 ∅ * G L p A 2 ∅ {a, b, c, d} {a, b, c, d}| ≤
      K4 B D M P A0 * nu V ^ 6 := by
  have hν := H.nu_pos; have hν1 := H.nu_le; have hA0 := H.hA0; have hB := H.hB; have hD := H.hD
  have hC2 : 0 ≤ C2 B D A0 := by unfold C2; positivity
  have hC4 : 0 ≤ C4 B D A0 := by unfold C4; positivity
  have h1 := add_two H (r := 2) (by norm_num) (Q := ∅) (X := {a, b}) (by simp) hab (by simp) (by simp)
  have h2 := add_two H (r := 2) (by norm_num) (Q := ∅) (X := {c, d}) (by simp) hcd (by simp) (by simp)
  have h4 := add_four H (r := 2) (by norm_num) (X := {a, b, c, d}) hab hcd hac had hbc hbd (by simp) (by simp) (by simp) (by simp)
  have h5 := Xi_dec H (Y := {a, b}) (X := {c, d}) (x := 2) (y := 2) (by
    rw [Finset.disjoint_left]; intro x; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> simp [hac, had, hbc, hbd])
    Finset.card_le_two Finset.card_le_two
  rw [show ({a, b} ∪ {c, d} : Finset V) = {a, b, c, d} by ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto] at h5
  change |_ - A (.inl a) (.inl a) * A (.inl b) (.inl b) * Xi L p A 2 {a, b}| ≤ C2 B D A0 * _ at h1
  change |_ - A (.inl c) (.inl c) * A (.inl d) (.inl d) * Xi L p A 2 {c, d}| ≤ C2 B D A0 * _ at h2
  change |_ - A (.inl a) (.inl a) * A (.inl b) (.inl b) * (A (.inl c) (.inl c) * A (.inl d) (.inl d)) * Xi L p A 2 {a, b, c, d}| ≤ C4 B D A0 * _ at h4
  have b1 := Xi_le H (r := 2) (by norm_num) ({a, b} : Finset V)
  have b2 := Xi_le H (r := 2) (by norm_num) ({c, d} : Finset V)
  have b0 := Xi_le H (r := 2) (by norm_num) (∅ : Finset V)
  have ta := H.diag a; have tb := H.diag b; have tc := H.diag c; have td := H.diag d
  push_cast at h5
  set ν := nu V
  set X0 := Xi L p A 2 ∅
  have s1 : |A (.inl a) (.inl a) * A (.inl b) (.inl b)| ≤ (B * ν) * (B * ν) := by rw [abs_mul]; gcongr
  have s2 : |A (.inl c) (.inl c) * A (.inl d) (.inl d)| ≤ (B * ν) * (B * ν) := by rw [abs_mul]; gcongr
  set t := A (.inl a) (.inl a) * A (.inl b) (.inl b)
  set t' := A (.inl c) (.inl c) * A (.inl d) (.inl d)
  set E1 := _ - t * Xi L p A 2 {a, b} with hE1
  set E2 := _ - t' * Xi L p A 2 {c, d} with hE2
  set E4 := _ - t * t' * Xi L p A 2 {a, b, c, d} with hE4
  set E5 := _ - X0 * Xi L p A 2 {a, b, c, d} with hE5
  have key : G L p A 2 ∅ {a, b} {a, b} * G L p A 2 ∅ {c, d} {c, d} - X0 * G L p A 2 ∅ {a, b, c, d} {a, b, c, d} =
      E1 * (t' * Xi L p A 2 {c, d}) + E2 * (t * Xi L p A 2 {a, b}) + E1 * E2 + t * t' * E5 - X0 * E4 := by
    rw [hE1, hE2, hE4, hE5]; ring
  have u1 : |E1 * (t' * Xi L p A 2 {c, d})| ≤ C2 B D A0 * ν ^ 4 * ((B * ν) * (B * ν) * (48 * A0)) := by rw [abs_mul, abs_mul]; gcongr
  have u2 : |E2 * (t * Xi L p A 2 {a, b})| ≤ C2 B D A0 * ν ^ 4 * ((B * ν) * (B * ν) * (48 * A0)) := by rw [abs_mul, abs_mul]; gcongr
  have u3 : |E1 * E2| ≤ C2 B D A0 ^ 2 * ν ^ 6 := by
    rw [abs_mul]
    calc _ ≤ (C2 B D A0 * ν ^ 4) * (C2 B D A0 * ν ^ 4) := by gcongr
      _ = C2 B D A0 ^ 2 * ν ^ 8 := by ring
      _ ≤ _ := by
        have : ν ^ 8 ≤ ν ^ 6 := pow_le_pow_of_le_one hν.le hν1 (by norm_num)
        gcongr
  have u4 : |t * t' * E5| ≤ ((B * ν) * (B * ν)) * ((B * ν) * (B * ν)) * (2 * (48 * A0) ^ 2 * (2 * 2) * ν ^ 2) := by rw [abs_mul, abs_mul]; gcongr
  have u5 : |X0 * E4| ≤ 48 * A0 * (C4 B D A0 * ν ^ 6) := by rw [abs_mul]; gcongr
  have fin : ∀ a b c d e a' b' c' d' e' : ℝ, |a| ≤ a' → |b| ≤ b' → |c| ≤ c' → |d| ≤ d' → |e| ≤ e' →
      |a + b + c + d - e| ≤ a' + b' + c' + d' + e' := by
    intro a b c d e a' b' c' d' e' h1 h2 h3 h4 h5
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2, h5.1, h5.2]
  rw [key]
  refine (fin _ _ _ _ _ _ _ _ _ _ u1 u2 u3 u4 u5).trans (le_of_eq ?_)
  unfold K4; ring

end
end Dense
