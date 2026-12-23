import Dense.Exact

/-!
# The exact formula, conclusion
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

/-! ## The empty graph: a birthday identity -/

theorem sum_flag (W : Finset V) (g : Finset V → V → ℝ) :
    ∑ A ∈ W.powerset, ∑ i ∈ W \ A, g A i = ∑ B ∈ W.powerset, ∑ i ∈ B, g (B.erase i) i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_powerset, mem_sdiff] at h ⊢
    exact ⟨Finset.insert_subset h.2.1 h.1, by simp⟩
  · rintro ⟨B, i⟩ h
    simp only [mem_sigma, mem_powerset, mem_sdiff] at h ⊢
    exact ⟨(Finset.erase_subset _ _).trans h.1, h.1 h.2, by simp⟩
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_powerset, mem_sdiff] at h
    simp [Finset.erase_insert h.2.2]
  · rintro ⟨B, i⟩ h
    simp only [mem_sigma, mem_powerset, mem_sdiff] at h
    simp [Finset.insert_erase h.2]
  · rintro ⟨A, i⟩ h
    simp only [mem_sigma, mem_powerset, mem_sdiff] at h
    simp [Finset.erase_insert h.2.2]

theorem sum_erase_powerset (W : Finset V) (g : Finset V → V → ℝ) :
    ∑ i ∈ W, ∑ A ∈ (W.erase i).powerset, g A i = ∑ A ∈ W.powerset, ∑ i ∈ W \ A, g A i := by
  apply Finset.sum_comm'
  intro i A
  simp only [mem_powerset, mem_sdiff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, fun h => by simpa using h2 h⟩, h2.trans (Finset.erase_subset _ _)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun x hx => Finset.mem_erase.2 ⟨fun h => h2 (h ▸ hx), h3 hx⟩⟩

/-- The factor of the marks. -/
noncomputable def rf (k : ℕ) : ℝ := ((k + 1).factorial : ℝ)

theorem birthday (W : Finset V) (p : V → ℝ) (hp : ∑ i ∈ W, p i = 1) :
    ∑ i ∈ W, p i ^ 2 * cf rf p [] (W.erase i) = 1 := by
  have h1 : ∑ i ∈ W, p i ^ 2 * cf rf p [] (W.erase i) =
      ∑ B ∈ W.powerset, (B.card.factorial : ℝ) * (∏ j ∈ B, p j) * ∑ i ∈ B, p i := by
    simp only [cf, mt, mul_one, Finset.mul_sum]
    rw [sum_erase_powerset W (fun A i => p i ^ 2 * (rf A.card * ∏ j ∈ A, p j)), sum_flag]
    apply Finset.sum_congr rfl
    intro B _
    apply Finset.sum_congr rfl
    intro i hi
    have hc : (B.erase i).card + 1 = B.card := Finset.card_erase_add_one hi
    rw [rf, hc, ← Finset.mul_prod_erase B p hi]; ring
  have h2 : ∑ B ∈ W.powerset, (B.card.factorial : ℝ) * (∏ j ∈ B, p j) * ∑ i ∈ W \ B, p i =
      (∑ B ∈ W.powerset, (B.card.factorial : ℝ) * ∏ j ∈ B, p j) - 1 := by
    simp only [Finset.mul_sum]
    rw [sum_flag W (fun A i => (A.card.factorial : ℝ) * (∏ j ∈ A, p j) * p i)]
    have h3 : ∀ B ∈ W.powerset, ∑ i ∈ B, ((B.erase i).card.factorial : ℝ) * (∏ j ∈ B.erase i, p j) * p i =
        (B.card.factorial : ℝ) * ∏ j ∈ B, p j - if B = ∅ then 1 else 0 := by
      intro B _
      split_ifs with h
      · subst h; simp
      · have h4 : ∀ i ∈ B, ((B.erase i).card.factorial : ℝ) * (∏ j ∈ B.erase i, p j) * p i =
            ((B.card - 1).factorial : ℝ) * ∏ j ∈ B, p j := by
          intro i hi
          rw [Finset.card_erase_of_mem hi, ← Finset.mul_prod_erase B p hi]; ring
        rw [Finset.sum_congr rfl h4, Finset.sum_const, nsmul_eq_mul, sub_zero, ← mul_assoc]
        have : B.card ≠ 0 := by simpa using h
        rw [← Nat.mul_factorial_pred this]; push_cast; ring
    rw [Finset.sum_congr rfl h3, Finset.sum_sub_distrib]
    simp
  have h5 : ∑ B ∈ W.powerset, (B.card.factorial : ℝ) * ∏ j ∈ B, p j =
      ∑ B ∈ W.powerset, (B.card.factorial : ℝ) * (∏ j ∈ B, p j) * ∑ i ∈ B, p i +
      ∑ B ∈ W.powerset, (B.card.factorial : ℝ) * (∏ j ∈ B, p j) * ∑ i ∈ W \ B, p i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro B hB
    rw [← mul_add, add_comm, Finset.sum_sdiff (Finset.mem_powerset.1 hB), hp, mul_one]
  linarith

section
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
theorem pm_zero_row {A : Matrix ι ι ℝ} {U : Finset ι} {x : ι} (hx : x ∈ U) (h : ∀ j, A x j = 0) : pm A U = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero x fun j => by simp [mk, hx, h]

theorem pm_dep {A : Matrix ι ι ℝ} {U : Finset ι} {x y : ι} (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) (c : ℝ)
    (h : ∀ j, A x j = c * A y j) : pm A U = 0 := by
  have h1 : mk A U = (mk A U).updateRow x (c • mk A U y) := by
    ext i j
    by_cases hi : i = x
    · subst hi; simp [mk, hx, hy, h]
    · simp [hi]
  rw [pm, h1, det_updateRow_smul, Matrix.det_zero_of_row_eq hxy, mul_zero]
  ext j; simp [Matrix.updateRow_ne hxy.symm]

theorem pm_two (A : Matrix ι ι ℝ) {x y : ι} (hxy : x ≠ y) (c : ℝ) (h1 : A x x = 0) (h2 : A y y = 0) (h3 : A x y = c) (h4 : A y x = c) :
    pm A {x, y} = - c ^ 2 := by
  have e0 : ∀ U : Finset ι, U.Nonempty → pm (0 : Matrix ι ι ℝ) U = 0 := fun U ⟨x, hx⟩ => pm_zero_row hx fun _ => rfl
  let D : Matrix ι ι ℝ := (0 + c • vecMulVec (Pi.single x 1) (Pi.single x 1)) + c • vecMulVec (Pi.single y 1) (Pi.single y 1)
  have a1 : pm A {x, y} = pm (D + (-c) • vecMulVec (bv x y) (bv x y)) {x, y} := by
    apply pm_congr
    intro i hi j hj
    simp only [mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [D, vecMulVec_apply, bv, h1, h2, h3, h4, hxy, hxy.symm]
  have a2 : pm D {x, y} = c ^ 2 := by
    have s1 : ({x, y} : Finset ι).erase y = {x} := by ext z; simp; grind
    have s2 : ({x, y} : Finset ι).erase x = {y} := by ext z; simp; grind
    rw [pm_diag _ (by simp), pm_diag _ (by simp), s1, s2, pm_diag _ (by simp), e0 _ (by simp), e0 _ (by simp), e0 _ (by simp)]
    simp; ring
  have a3 : pm (mrg x y D) (({x, y} : Finset ι).erase y) = 2 * c := by
    have s1 : ({x, y} : Finset ι).erase y = {x} := by ext z; simp; grind
    have : pm (mrg x y D) {x} = pm (0 + (2 * c) • vecMulVec (Pi.single x 1) (Pi.single x 1)) {x} := by
      apply pm_congr
      intro i hi j hj
      simp only [mem_singleton] at hi hj
      subst hi; subst hj
      simp [mrg_apply, D, vecMulVec_apply, hxy, hxy.symm]; ring
    rw [s1, this, pm_diag _ (by simp), e0 _ (by simp)]; simp
  rw [a1, pm_edge_both _ (by simp) (by simp) hxy, a2, a3]; ring
end

variable [Fintype V]

theorem RR_nil (W : Finset V) (p : V → ℝ) (hp : ∑ i ∈ W, p i = 1) : RR rf W p [] = 1 := by
  rw [← birthday W p hp, RR, ← Finset.sum_neg_distrib]
  have h1 : ∑ S ∈ W.powerset, -(cf rf p [] S * pm (LL p []) (up (W \ S))) =
      ∑ U ∈ W.powerset, -(cf rf p [] (W \ U) * pm (LL p []) (up U)) := by
    refine Finset.sum_bij' (fun S _ => W \ S) (fun S _ => W \ S) ?_ ?_ ?_ ?_ ?_
    · intro S _; simp
    · intro S _; simp
    · intro S hS; simpa using Finset.inter_eq_right.2 (Finset.mem_powerset.1 hS)
    · intro S hS; simpa using Finset.inter_eq_right.2 (Finset.mem_powerset.1 hS)
    · intro S hS; simp only [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hS)]
  have h2 : ∀ U ∈ W.powerset, U ∉ Finset.powersetCard 1 W → -(cf rf p [] (W \ U) * pm (LL p []) (up U)) = 0 := by
    intro U hU hc
    have hc' : U.card ≠ 1 := fun h => hc (Finset.mem_powersetCard.2 ⟨Finset.mem_powerset.1 hU, h⟩)
    have : pm (LL p []) (up U) = 0 := by
      rcases Nat.lt_or_ge 1 U.card with h | h
      · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h
        by_cases h0 : p j = 0
        · apply pm_zero_row (x := some j) (some_mem_up.2 hj)
          intro k; cases k <;> simp [LL, bs, h0]
        · apply pm_dep (x := some i) (y := some j) (some_mem_up.2 hi) (some_mem_up.2 hj) (by simpa using hij) (p i / p j)
          intro k; cases k <;> simp [LL, bs]
          field_simp
      · have h0 : U = ∅ := Finset.card_eq_zero.1 (by omega)
        subst h0
        have : pm (LL p []) (up (∅ : Finset V)) = pm 0 (up (∅ : Finset V)) := by
          apply pm_congr
          intro i hi j hj
          rcases i with _ | i
          · rcases j with _ | j
            · simp [LL, bs]
            · simp [some_mem_up] at hj
          · simp [some_mem_up] at hi
        rw [this]
        exact pm_zero_row (x := (none : Option V)) (by simp [up]) fun _ => rfl
    rw [this]; simp
  rw [h1, ← Finset.sum_subset (fun U h => Finset.mem_powerset.2 (Finset.mem_powersetCard.1 h).1) h2, Finset.powersetCard_one,
    Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i hi
  have h3 : up ({i} : Finset V) = ({some i, none} : Finset (Option V)) := by ext x; cases x <;> simp [up]
  simp only [Function.Embedding.coeFn_mk]
  rw [h3, pm_two (LL p []) (c := p i) (by simp) (by simp [LL, bs]) (by simp [LL, bs]) (by simp [LL, bs]) (by simp [LL, bs]),
    ← Finset.erase_eq]
  ring

/-! ## All graphs -/

theorem fs_one_rel {f : V → V} (L : List (Ed V)) : ∀ σ τ : St V, Rp Set.univ f σ τ →
    fs one L σ = fs one (L.map (Ed.mp f)) τ := by
  induction L with
  | nil => intro σ τ _; rfl
  | cons e L ih =>
    intro σ τ h
    simp only [List.map_cons, fs, ih σ τ h, Ed.mp, h e.a trivial e.b trivial]
    split_ifs
    · rfl
    · rw [ih _ _ (mg_rp h trivial trivial)]

/-- **The exact formula.** -/
theorem exact_formula (L : List (Ed V)) : ∀ (W : Finset V) (p : V → ℝ), (∑ i ∈ W, p i = 1) → (∀ e ∈ L, e.a ∈ W ∧ e.b ∈ W) →
    fs one L st0 = RR rf W p L := by
  generalize hn : L.length = n
  induction n generalizing L with
  | zero =>
    intro W p hp _
    rw [List.length_eq_zero_iff.1 hn, RR_nil W p hp]; rfl
  | succ n ih =>
    intro W p hp hL
    obtain ⟨e, L, rfl⟩ : ∃ e L', L = e :: L' := by
      cases L with
      | nil => simp at hn
      | cons e L => exact ⟨e, L, rfl⟩
    have hn' : L.length = n := by simpa using hn
    have hL' : ∀ e ∈ L, e.a ∈ W ∧ e.b ∈ W := fun e' h => hL e' (by simp [h])
    obtain ⟨ha, hb⟩ := hL e (by simp)
    rw [fs, ih L hn' W p hp hL']
    by_cases hab : e.a = e.b
    · have h1 : (st0 : St V).l e.a = (st0 : St V).l e.b := hab
      rw [if_pos h1, add_zero, RR, RR]
      congr 1
      apply Finset.sum_congr rfl
      intro S _
      have : LL p (e :: L) = LL p L := by rw [LL, hab]; ext i j; simp [bv, vecMulVec_apply]
      rw [cf_cons, if_neg (by simp [hab]), sub_zero, this]
    · have h1 : ¬ (st0 : St V).l e.a = (st0 : St V).l e.b := hab
      rw [if_neg h1]
      set W0 := (W.erase e.a).erase e.b with hW0
      have hW : W = insert e.a (insert e.b W0) := by
        rw [hW0, Finset.insert_erase (by simp [hb, Ne.symm hab]), Finset.insert_erase ha]
      have a0 : e.a ∉ W0 := by simp [hW0]
      have b0 : e.b ∉ W0 := by simp [hW0]
      have h2 : fs one L (mg e.a e.b st0) = fs one (L.map (Ed.mp (ctr e.a e.b))) st0 := by
        apply fs_one_rel
        intro x _ y _
        rw [mg_l_iff]
        simp only [st0, ctr, id]
        by_cases hx : x = e.b <;> by_cases hy : y = e.b <;> simp [hx, hy, eq_comm]
      have h3 : ∑ i ∈ insert e.a W0, cp e.a e.b p i = 1 := by
        rw [← hp, hW, Finset.sum_insert a0, Finset.sum_insert (by simp [hab, a0]), Finset.sum_insert b0]
        have : ∑ i ∈ W0, cp e.a e.b p i = ∑ i ∈ W0, p i :=
          Finset.sum_congr rfl fun i hi => by rw [cp, if_neg]; rintro rfl; exact a0 hi
        rw [this]; simp [cp]; ring
      have h4 : ∀ e' ∈ L.map (Ed.mp (ctr e.a e.b)), e'.a ∈ insert e.a W0 ∧ e'.b ∈ insert e.a W0 := by
        intro e' h
        obtain ⟨e'', h5, rfl⟩ := List.mem_map.1 h
        obtain ⟨h6, h7⟩ := hL' e'' h5
        rw [hW] at h6 h7
        simp only [Ed.mp, ctr, mem_insert] at h6 h7 ⊢
        constructor <;> split_ifs <;> tauto
      rw [h2, ih _ (by simpa using hn') _ _ h3 h4, hW, RR_step rf p e L hab a0 b0]

end
end Dense
