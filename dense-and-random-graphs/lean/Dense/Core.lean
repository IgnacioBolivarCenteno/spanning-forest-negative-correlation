import Dense.Ident

/-!
# The core inequality
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix Equiv

namespace Dense
universe u

noncomputable def CU (B D A0 : ℝ) : ℝ := C2 B D A0 + B ^ 2 * (48 * A0)
noncomputable def K5 (B D A0 : ℝ) : ℝ := CU B D A0 * (48 * A0) + 48 * A0 * (48 * (A0 * B))
noncomputable def R0 (B D A0 : ℝ) : ℝ := 48 * A0 * D * B ^ 2
noncomputable def R2 (B D A0 W : ℝ) : ℝ := 48 * A0 * D * B ^ 2 * (B ^ 2 + 4 * W * B + 4 * W ^ 2)

section
variable {V : Type u} [DecidableEq V] [Fintype V]
variable {L : List (Ed V)} {p : V → ℝ} {A : Matrix (V ⊕ Fin 2) (V ⊕ Fin 2) ℝ} {B D M P A0 : ℝ}

theorem Ua_le (H : Ctx L p A B D M P A0) {a b : V} (hab : a ≠ b) : |G L p A 2 ∅ {a, b} {a, b}| ≤ CU B D A0 * nu V ^ 2 := by
  have hν := H.nu_pos; have hν1 := H.nu_le; have hA0 := H.hA0; have hB := H.hB; have hD := H.hD
  have hC2 : 0 ≤ C2 B D A0 := by unfold C2; positivity
  have h1 := add_two H (r := 2) (by norm_num) (Q := ∅) (X := {a, b}) (by simp) hab (by simp) (by simp)
  change |_ - A (.inl a) (.inl a) * A (.inl b) (.inl b) * Xi L p A 2 {a, b}| ≤ C2 B D A0 * _ at h1
  have b1 := Xi_le H (r := 2) (by norm_num) ({a, b} : Finset V)
  have ta := H.diag a; have tb := H.diag b
  have h2 : |A (.inl a) (.inl a) * A (.inl b) (.inl b) * Xi L p A 2 {a, b}| ≤ (B * nu V) * (B * nu V) * (48 * A0) := by
    rw [abs_mul, abs_mul]; gcongr
  have h3 : nu V ^ 4 ≤ nu V ^ 2 := pow_le_pow_of_le_one hν.le hν1 (by norm_num)
  have h4 : C2 B D A0 * nu V ^ 4 ≤ C2 B D A0 * nu V ^ 2 := by gcongr
  unfold CU
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The square sums. -/
theorem sq_sum (H : Ctx L p A B D M P A0) (ρ : Fin 2) : ∑ i, A (.inr ρ) (.inl i) ^ 2 ≤ B ^ 2 * nu V ^ 2 := by
  have h1 := pq_nonneg (u := ua A ρ) (ua_nonneg ρ) univ
  have h2 := ua_sum H ρ
  have h3 : 0 ≤ ∑ i, ua A ρ i := Finset.sum_nonneg fun i _ => ua_nonneg _ _
  have h4 : ∑ i, A (.inr ρ) (.inl i) ^ 2 = ∑ i, ua A ρ i ^ 2 := Finset.sum_congr rfl fun i _ => by rw [ua, sq_abs]
  unfold pq at h1
  rw [h4]
  calc _ ≤ (∑ i, ua A ρ i) ^ 2 := by linarith
    _ ≤ (B * nu V) ^ 2 := by gcongr
    _ = _ := by ring

/-- The terms with two added vertices. -/
theorem U_total (H : Ctx L p A B D M P A0) (h0 : ∀ i j, 0 ≤ wL L i j) (hd : ∀ i, 0 ≤ A (.inl i) (.inl i)) (hK3 : 0 ≤ K3 B D M P A0)
    (ρ : Fin 2) {W K : ℝ} (hW : 0 ≤ W) {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hu : ∀ k ∉ ({c, d} : Finset V), |A (.inr ρ) (.inl k)| ≤ W * nu V ^ 2) (hK : ∀ k ∈ ({a, b} : Finset V), A (.inr ρ) (.inl k) ^ 2 ≤ K ^ 2) :
    -(2 * K ^ 2 * K5 B D A0 * nu V + K3 B D M P A0 * (B ^ 2 + 2 * M * W ^ 2) * nu V ^ 6 +
        K3 B D M P A0 * B ^ 2 * (∑ k ∈ ({c, d} : Finset V), (wL L k a + wL L k b)) * nu V ^ 5) ≤
      G L p A 2 ∅ {a, b} {a, b} * (∑ k, A (.inr ρ) (.inl k) ^ 2 * Fi L p A 2 k {k}) -
      Xi L p A 2 ∅ * (∑ k ∈ ({a, b} : Finset V), A (.inr ρ) (.inl k) ^ 2 * G L p A 2 ∅ (({a, b} : Finset V).erase k) {a, b} +
        ∑ k ∈ ({a, b} : Finset V)ᶜ, A (.inr ρ) (.inl k) ^ 2 * G L p A 2 {k} {a, b} (insert k {a, b})) := by
  have hν := H.nu_pos; have hν1 := H.nu_le; have hA0 := H.hA0; have hB := H.hB; have hD := H.hD; have hM := H.hM
  have hC2 : 0 ≤ C2 B D A0 := by unfold C2; positivity
  have hCU : 0 ≤ CU B D A0 := by unfold CU; positivity
  have hK5 : 0 ≤ K5 B D A0 := by unfold K5; positivity
  set Ua := G L p A 2 ∅ {a, b} {a, b} with hUa
  set X0 := Xi L p A 2 ∅
  set u : V → ℝ := fun k => A (.inr ρ) (.inl k) with hudef
  have e : Ua * (∑ k, A (.inr ρ) (.inl k) ^ 2 * Fi L p A 2 k {k}) -
      X0 * (∑ k ∈ ({a, b} : Finset V), A (.inr ρ) (.inl k) ^ 2 * G L p A 2 ∅ (({a, b} : Finset V).erase k) {a, b} +
        ∑ k ∈ ({a, b} : Finset V)ᶜ, A (.inr ρ) (.inl k) ^ 2 * G L p A 2 {k} {a, b} (insert k {a, b})) =
      ∑ k ∈ ({a, b} : Finset V), u k ^ 2 * (Ua * Fi L p A 2 k {k} - X0 * G L p A 2 ∅ (({a, b} : Finset V).erase k) {a, b}) +
      ∑ k ∈ ({a, b} : Finset V)ᶜ, u k ^ 2 * (Ua * Fi L p A 2 k {k} - X0 * G L p A 2 {k} {a, b} (insert k {a, b})) := by
    rw [← Finset.sum_add_sum_compl ({a, b} : Finset V) (fun k => A (.inr ρ) (.inl k) ^ 2 * Fi L p A 2 k {k})]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
    have r1 : ∀ s : Finset V, ∑ k ∈ s, Ua * (A (.inr ρ) (.inl k) ^ 2 * Fi L p A 2 k {k}) = ∑ k ∈ s, u k ^ 2 * (Ua * Fi L p A 2 k {k}) :=
      fun s => Finset.sum_congr rfl fun k _ => by ring
    have r2 : ∀ (s : Finset V) (f : V → ℝ), ∑ k ∈ s, X0 * (A (.inr ρ) (.inl k) ^ 2 * f k) = ∑ k ∈ s, u k ^ 2 * (X0 * f k) :=
      fun s f => Finset.sum_congr rfl fun k _ => by ring
    rw [r1, r1, r2 _ fun k => G L p A 2 ∅ (({a, b} : Finset V).erase k) {a, b}, r2 _ fun k => G L p A 2 {k} {a, b} (insert k {a, b})]
    ring
  rw [e]
  have b0 : |X0| ≤ 48 * A0 := Xi_le H (by norm_num) _
  have bU := Ua_le H hab
  have hν2 : nu V ^ 2 ≤ nu V := by nlinarith
  have s1 : -(2 * K ^ 2 * K5 B D A0 * nu V) ≤
      ∑ k ∈ ({a, b} : Finset V), u k ^ 2 * (Ua * Fi L p A 2 k {k} - X0 * G L p A 2 ∅ (({a, b} : Finset V).erase k) {a, b}) := by
    have h1 : ∀ k ∈ ({a, b} : Finset V), -(K ^ 2 * K5 B D A0 * nu V) ≤
        u k ^ 2 * (Ua * Fi L p A 2 k {k} - X0 * G L p A 2 ∅ (({a, b} : Finset V).erase k) {a, b}) := by
      intro k hk
      have h2 : |G L p A 2 ∅ (({a, b} : Finset V).erase k) {a, b}| ≤ 48 * (A0 * B) * nu V := by
        have hk' : k = a ∨ k = b := by simpa using hk
        rcases hk' with rfl | rfl
        · rw [Finset.erase_insert (by simpa using hab)]; exact add_one_le H (by norm_num) (by simp) (by simp)
        · rw [Finset.pair_comm, Finset.erase_insert (by simpa using hab.symm)]; exact add_one_le H (by norm_num) (by simp) (by simp)
      have h3 := Fi_le H (r := 2) (by norm_num) k {k}
      have h4 : |Ua * Fi L p A 2 k {k} - X0 * G L p A 2 ∅ (({a, b} : Finset V).erase k) {a, b}| ≤ K5 B D A0 * nu V := by
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul]
        calc _ ≤ (CU B D A0 * nu V) * (48 * A0) + (48 * A0) * (48 * (A0 * B) * nu V) := by
              have : |Ua| ≤ CU B D A0 * nu V := bU.trans (by gcongr)
              gcongr
          _ = _ := by unfold K5; ring
      have h5 : |u k ^ 2 * (Ua * Fi L p A 2 k {k} - X0 * G L p A 2 ∅ (({a, b} : Finset V).erase k) {a, b})| ≤ K ^ 2 * (K5 B D A0 * nu V) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (u k))]
        have := hK k hk
        gcongr
      linarith [(abs_le.1 h5).1]
    have := Finset.sum_le_sum h1
    rw [Finset.sum_const, Finset.card_pair hab, nsmul_eq_mul] at this
    push_cast at this; linarith
  have s2 : -(K3 B D M P A0 * (B ^ 2 + 2 * M * W ^ 2) * nu V ^ 6 +
        K3 B D M P A0 * B ^ 2 * (∑ k ∈ ({c, d} : Finset V), (wL L k a + wL L k b)) * nu V ^ 5) ≤
      ∑ k ∈ ({a, b} : Finset V)ᶜ, u k ^ 2 * (Ua * Fi L p A 2 k {k} - X0 * G L p A 2 {k} {a, b} (insert k {a, b})) := by
    let t : V → ℝ := fun k => K3 B D M P A0 * (u k ^ 2 * nu V ^ 4 + 2 * M * W ^ 2 * nu V ^ 7 + if k ∈ ({c, d} : Finset V) then B ^ 2 * nu V ^ 5 * (wL L k a + wL L k b) else 0)
    have t0 : ∀ k, 0 ≤ t k := fun k => by
      have := h0 k a; have := h0 k b
      simp only [t]; split_ifs <;> positivity
    have h1 : ∀ k ∈ ({a, b} : Finset V)ᶜ, -t k ≤ u k ^ 2 * (Ua * Fi L p A 2 k {k} - X0 * G L p A 2 {k} {a, b} (insert k {a, b})) := by
      intro k hk
      have h2 := U_hit H h0 hd hab (Finset.mem_compl.1 hk)
      have wa := h0 k a; have wb := h0 k b
      have wa' := (le_abs_self _).trans (H.hw k a); have wb' := (le_abs_self _).trans (H.hw k b)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (sq_nonneg (u k)))
      have h3 : u k ^ 2 * ((wL L k a + wL L k b) * nu V ^ 3) ≤ 2 * M * W ^ 2 * nu V ^ 7 +
          if k ∈ ({c, d} : Finset V) then B ^ 2 * nu V ^ 5 * (wL L k a + wL L k b) else 0 := by
        by_cases hc : k ∈ ({c, d} : Finset V)
        · rw [if_pos hc]
          have h4 : u k ^ 2 ≤ (B * nu V) ^ 2 := by
            rw [← sq_abs]
            have : |u k| ≤ B * nu V := by simpa using H.row (.inr ρ) {.inl k}
            gcongr
          calc _ ≤ (B * nu V) ^ 2 * ((wL L k a + wL L k b) * nu V ^ 3) := by gcongr
            _ = B ^ 2 * nu V ^ 5 * (wL L k a + wL L k b) := by ring
            _ ≤ _ := le_add_of_nonneg_left (by positivity)
        · rw [if_neg hc, add_zero]
          have h4 : u k ^ 2 ≤ (W * nu V ^ 2) ^ 2 := by rw [← sq_abs]; have := hu k hc; gcongr
          calc _ ≤ (W * nu V ^ 2) ^ 2 * ((M + M) * nu V ^ 3) := by gcongr
            _ = _ := by ring
      simp only [t]
      have := mul_le_mul_of_nonneg_left h3 hK3
      linarith
    have h2 : ∑ k ∈ ({a, b} : Finset V)ᶜ, t k ≤ K3 B D M P A0 * (B ^ 2 + 2 * M * W ^ 2) * nu V ^ 6 +
        K3 B D M P A0 * B ^ 2 * (∑ k ∈ ({c, d} : Finset V), (wL L k a + wL L k b)) * nu V ^ 5 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => t0 k).trans ?_
      simp only [t]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
        ← Finset.mul_sum]
      have e2 : univ.filter (fun k => k ∈ ({c, d} : Finset V)) = {c, d} := by ext; simp
      have h3 := sq_sum H ρ
      have h4 : ((univ : Finset V).card : ℝ) * (2 * M * W ^ 2 * nu V ^ 7) = 2 * M * W ^ 2 * nu V ^ 6 := by
        rw [Finset.card_univ]
        calc _ = ((Fintype.card V : ℝ) * nu V) * (2 * M * W ^ 2 * nu V ^ 6) := by ring
          _ = _ := by rw [H.card, one_mul]
      rw [e2, h4]
      have h5 : (∑ i, u i ^ 2) * nu V ^ 4 ≤ B ^ 2 * nu V ^ 6 := by
        calc _ ≤ (B ^ 2 * nu V ^ 2) * nu V ^ 4 := by gcongr
          _ = _ := by ring
      calc _ ≤ K3 B D M P A0 * (B ^ 2 * nu V ^ 6 + 2 * M * W ^ 2 * nu V ^ 6 + B ^ 2 * nu V ^ 5 * ∑ k ∈ ({c, d} : Finset V), (wL L k a + wL L k b)) := by gcongr
        _ = _ := by ring
    have h3 := Finset.sum_le_sum h1
    rw [Finset.sum_neg_distrib] at h3
    linarith
  linarith

/-- The main term. -/
theorem main_total (H : Ctx L p A B D M P A0) (h0 : ∀ i j, 0 ≤ wL L i j) (hii : ∀ i, wL L i i = 0) (hd : ∀ i, 0 ≤ A (.inl i) (.inl i))
    (hK2 : 0 ≤ K2 B D M P A0) (hs : K2 B D M P A0 * nu V ≤ 1 / 2) (hX : 1 ≤ Xi L p A 2 ∅) {c1 : ℝ} (hc1 : 0 ≤ c1) {a b c d : V}
    (hdis : Disjoint ({a, b} : Finset V) {c, d})
    (hal : ∀ j ∈ ({a, b} : Finset V), (c1 * nu V) ^ 2 ≤ A (.inr 0) (.inl j) ^ 2) (hga : ∀ k ∈ ({c, d} : Finset V), (c1 * nu V) ^ 2 ≤ A (.inr 1) (.inl k) ^ 2) :
    ∑ j ∈ ({a, b} : Finset V), ∑ k ∈ ({c, d} : Finset V), c1 ^ 4 * nu V ^ 4 * (wL L k j / 2 + ∑ m, wL L j m * wL L k m * A (.inl m) (.inl m) ^ 2) - K2 B D M P A0 * B ^ 4 * nu V ^ 6 ≤
      (∑ j, A (.inr 0) (.inl j) ^ 2 * Fi L p A 2 j {j}) * (∑ k, A (.inr 1) (.inl k) ^ 2 * Fi L p A 2 k {k}) -
      Xi L p A 2 ∅ * ∑ j, A (.inr 0) (.inl j) ^ 2 * ∑ k ∈ ({j} : Finset V)ᶜ, A (.inr 1) (.inl k) ^ 2 * G L p A 2 {k, j} ∅ {k, j} := by
  have hν := H.nu_pos; have hν1 := H.nu_le; have hB := H.hB
  set X0 := Xi L p A 2 ∅
  set al : V → ℝ := fun j => A (.inr 0) (.inl j)
  set ga : V → ℝ := fun j => A (.inr 1) (.inl j)
  set F : V → ℝ := fun j => Fi L p A 2 j {j}
  let I : V → V → ℝ := fun j k => if j ∈ ({a, b} : Finset V) ∧ k ∈ ({c, d} : Finset V) then c1 ^ 4 * nu V ^ 4 * (wL L k j / 2 + ∑ m, wL L j m * wL L k m * A (.inl m) (.inl m) ^ 2) else 0
  have hXsq : 1 ≤ X0 ^ 2 := by nlinarith
  have pt : ∀ j, ∀ k ∈ ({j} : Finset V)ᶜ, I j k - K2 B D M P A0 * nu V ^ 2 * (al j ^ 2 * ga k ^ 2) ≤
      al j ^ 2 * ga k ^ 2 * (F j * F k - X0 * G L p A 2 {k, j} ∅ {k, j}) := by
    intro j k hk
    have hjk : j ≠ k := fun h => by simp [h] at hk
    have h1 := pair_lower H h0 hii hd hjk
    set s := ∑ m, wL L j m * wL L k m * A (.inl m) (.inl m) ^ 2
    have s0 : 0 ≤ s := Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg (h0 _ _) (h0 _ _)) (sq_nonneg _)
    have w0 := h0 k j
    have h2 : wL L k j / 2 + s - K2 B D M P A0 * nu V ^ 2 ≤ F j * F k - X0 * G L p A 2 {k, j} ∅ {k, j} := by
      refine le_trans ?_ h1
      have h3 : wL L k j + s ≤ X0 ^ 2 * (wL L k j + s) := le_mul_of_one_le_left (by positivity) hXsq
      have h4 : wL L k j * (K2 B D M P A0 * nu V) ≤ wL L k j * (1 / 2) := by gcongr
      linarith
    have n1 : 0 ≤ al j ^ 2 * ga k ^ 2 := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 n1)
    have h5 : I j k ≤ al j ^ 2 * ga k ^ 2 * (wL L k j / 2 + s) := by
      simp only [I]
      split_ifs with hc
      · have h6 := hal j hc.1; have h7 := hga k hc.2
        calc _ = (c1 * nu V) ^ 2 * (c1 * nu V) ^ 2 * (wL L k j / 2 + s) := by ring
          _ ≤ _ := by gcongr
      · positivity
    linarith
  have e : (∑ j, al j ^ 2 * F j) * (∑ k, ga k ^ 2 * F k) - X0 * ∑ j, al j ^ 2 * ∑ k ∈ ({j} : Finset V)ᶜ, ga k ^ 2 * G L p A 2 {k, j} ∅ {k, j} =
      ∑ j, ((al j * ga j * F j) ^ 2 + ∑ k ∈ ({j} : Finset V)ᶜ, al j ^ 2 * ga k ^ 2 * (F j * F k - X0 * G L p A 2 {k, j} ∅ {k, j})) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    have hsp : ∑ k, ga k ^ 2 * F k = ga j ^ 2 * F j + ∑ k ∈ ({j} : Finset V)ᶜ, ga k ^ 2 * F k := by
      rw [← Finset.sum_add_sum_compl ({j} : Finset V), Finset.sum_singleton]
    rw [hsp]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
    have r1 : ∑ k ∈ ({j} : Finset V)ᶜ, al j ^ 2 * F j * (ga k ^ 2 * F k) = ∑ k ∈ ({j} : Finset V)ᶜ, al j ^ 2 * ga k ^ 2 * (F j * F k) :=
      Finset.sum_congr rfl fun k _ => by ring
    have r2 : ∑ k ∈ ({j} : Finset V)ᶜ, X0 * (al j ^ 2 * (ga k ^ 2 * G L p A 2 {k, j} ∅ {k, j})) =
        ∑ k ∈ ({j} : Finset V)ᶜ, al j ^ 2 * ga k ^ 2 * (X0 * G L p A 2 {k, j} ∅ {k, j}) := Finset.sum_congr rfl fun k _ => by ring
    rw [r1, r2]; ring
  rw [e]
  have h1 : ∀ j, (∑ k ∈ ({j} : Finset V)ᶜ, I j k) - K2 B D M P A0 * nu V ^ 2 * (al j ^ 2 * (B ^ 2 * nu V ^ 2)) ≤
      (al j * ga j * F j) ^ 2 + ∑ k ∈ ({j} : Finset V)ᶜ, al j ^ 2 * ga k ^ 2 * (F j * F k - X0 * G L p A 2 {k, j} ∅ {k, j}) := by
    intro j
    have h2 := Finset.sum_le_sum (pt j)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h2
    have h3 : ∑ k ∈ ({j} : Finset V)ᶜ, ga k ^ 2 ≤ B ^ 2 * nu V ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => sq_nonneg _).trans (sq_sum H 1)
    have h4 : K2 B D M P A0 * nu V ^ 2 * (al j ^ 2 * ∑ k ∈ ({j} : Finset V)ᶜ, ga k ^ 2) ≤ K2 B D M P A0 * nu V ^ 2 * (al j ^ 2 * (B ^ 2 * nu V ^ 2)) := by gcongr
    linarith [sq_nonneg (al j * ga j * F j)]
  refine le_trans ?_ (Finset.sum_le_sum fun j _ => h1 j)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have h5 : ∑ j, ∑ k ∈ ({j} : Finset V)ᶜ, I j k = ∑ j ∈ ({a, b} : Finset V), ∑ k ∈ ({c, d} : Finset V), c1 ^ 4 * nu V ^ 4 *
      (wL L k j / 2 + ∑ m, wL L j m * wL L k m * A (.inl m) (.inl m) ^ 2) := by
    symm
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset V))]
    · apply Finset.sum_congr rfl; intro j hj
      have hsub : ({c, d} : Finset V) ⊆ ({j} : Finset V)ᶜ := by
        intro k hk; rw [Finset.mem_compl, Finset.mem_singleton]; rintro rfl; exact Finset.disjoint_left.1 hdis hj hk
      rw [← Finset.sum_subset hsub]
      · exact Finset.sum_congr rfl fun k hk => by simp only [I]; rw [if_pos ⟨hj, hk⟩]
      · intro k _ hk; simp only [I]; rw [if_neg fun h => hk h.2]
    · intro j _ hj
      exact Finset.sum_eq_zero fun k _ => by simp only [I]; rw [if_neg fun h => hj h.1]
  rw [h5]
  have h6 := sq_sum H 0
  have h7 : K2 B D M P A0 * nu V ^ 2 * ((∑ j, al j ^ 2) * (B ^ 2 * nu V ^ 2)) ≤ K2 B D M P A0 * B ^ 4 * nu V ^ 6 := by
    calc _ ≤ K2 B D M P A0 * nu V ^ 2 * ((B ^ 2 * nu V ^ 2) * (B ^ 2 * nu V ^ 2)) := by gcongr
      _ = _ := by ring
  linarith

end

section
variable {V : Type u} [DecidableEq V] [Fintype V]

/-- **The exact decomposition** of the correlation gap. -/
theorem gap_eq (p : V → ℝ) (L : List (Ed V)) (h : Matrix (Option V) (Option V) ℝ) {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hdis : Disjoint ({a, b} : Finset V) {c, d}) (hA : ∀ x y, Gh h a b c d x y = Gh h a b c d y x) :
    let A := Gh h a b c d
    let X0 := Xi L p A 2 ∅
    let Ua := G L p A 2 ∅ {a, b} {a, b}
    let Uc := G L p A 2 ∅ {c, d} {c, d}
    let Ae := ∑ j, A (.inr 0) (.inl j) ^ 2 * Fi L p A 2 j {j}
    let Af := ∑ j, A (.inr 1) (.inl j) ^ 2 * Fi L p A 2 j {j}
    let r0 := rr L p A 0 ∅ ∅ ∅
    let r1 := rr L p A 1 ∅ ∅ ∅
    qe p L h a b c d * qf p L h a b c d - q0 p L h a b c d * qef p L h a b c d =
      A (.inr 0) (.inr 1) ^ 2 * X0 ^ 2 +
      (Ae * Af - X0 * ∑ j, A (.inr 0) (.inl j) ^ 2 * ∑ k ∈ ({j} : Finset V)ᶜ, A (.inr 1) (.inl k) ^ 2 * G L p A 2 {k, j} ∅ {k, j}) +
      (Ua * Af - X0 * (∑ k ∈ ({a, b} : Finset V), A (.inr 1) (.inl k) ^ 2 * G L p A 2 ∅ (({a, b} : Finset V).erase k) {a, b} +
        ∑ k ∈ ({a, b} : Finset V)ᶜ, A (.inr 1) (.inl k) ^ 2 * G L p A 2 {k} {a, b} (insert k {a, b}))) +
      (Uc * Ae - X0 * (∑ k ∈ ({c, d} : Finset V), A (.inr 0) (.inl k) ^ 2 * G L p A 2 ∅ (({c, d} : Finset V).erase k) {c, d} +
        ∑ k ∈ ({c, d} : Finset V)ᶜ, A (.inr 0) (.inl k) ^ 2 * G L p A 2 {k} {c, d} (insert k {c, d}))) +
      (Ua * Uc - X0 * G L p A 2 ∅ {a, b, c, d} {a, b, c, d}) +
      (-(r0 * Af) + r0 * r1 - r0 * Uc - r1 * Ae - r1 * Ua + X0 * (∑ j, A (.inr 0) (.inl j) ^ 2 * rr L p A 1 {j} ∅ {j}) - X0 * rho L p A +
        X0 * rr L p A 0 ∅ {c, d} {c, d} + X0 * rr L p A 1 ∅ {a, b} {a, b}) := by
  intro A X0 Ua Uc Ae Af r0 r1
  have w0 := Wm_eq L p hA 0 (Q := ∅) (Y := ∅) (X := ∅) (by simp)
  have w1 := Wm_eq L p hA 1 (Q := ∅) (Y := ∅) (X := ∅) (by simp)
  have w2 := Wm_eq L p hA 0 (Q := ∅) (Y := {c, d}) (X := {c, d}) (by simp)
  have w3 := Wm_eq L p hA 1 (Q := ∅) (Y := {a, b}) (X := {a, b}) (by simp)
  have wj : ∀ j : V, _ := fun j => Wm_eq L p hA 1 (Q := {j}) (Y := ∅) (X := {j}) (by simp)
  simp only [Finset.sum_empty, Finset.compl_empty, sub_zero, insert_empty_eq] at w0 w1 w2 w3 wj
  have hsum : ∑ j, A (.inr 0) (.inl j) ^ 2 * Wm L p A 1 {j} ∅ {j} = A (.inr 1) (.inr 1) * Ae -
      (∑ j, A (.inr 0) (.inl j) ^ 2 * ∑ k ∈ ({j} : Finset V)ᶜ, A (.inr 1) (.inl k) ^ 2 * G L p A 2 {k, j} ∅ {k, j}) +
      ∑ j, A (.inr 0) (.inl j) ^ 2 * rr L p A 1 {j} ∅ {j} := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [wj j, Fi]; ring
  rw [q0_eq, qe_eq p L h a b c d hab, qf_eq p L h a b c d hcd, qef_eq p L h a b c d hab hcd hdis.symm, Wm2_eq L p hA, hsum, w0, w1, w2, w3]
  simp only [Fi, Xi, Ae, Af, X0, Ua, Uc, r0, r1, A]
  ring

end
end Dense
