import Dense.Coef

/-!
# Minors as sums over permutations; expansion at one or two indices with explicit remainders
-/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Matrix Equiv

namespace Dense
universe u
section
variable {κ : Type u} [Fintype κ] [DecidableEq κ]

/-- `A` on `U × U`, unit rows outside. -/
def m2 (A : Matrix κ κ ℝ) (U : Finset κ) : Matrix κ κ ℝ :=
  fun i j => if i ∈ U then (if j ∈ U then A i j else 0) else if i = j then 1 else 0

/-- The term of the permutation `σ`. -/
def tm (A : Matrix κ κ ℝ) (U : Finset κ) (σ : Perm κ) : ℝ := ((Perm.sign σ : ℤ) : ℝ) * ∏ i, m2 A U i (σ i)
/-- Its absolute value. -/
def wt2 (A : Matrix κ κ ℝ) (U : Finset κ) (σ : Perm κ) : ℝ := ∏ i, |m2 A U i (σ i)|

theorem wt2_nonneg (A : Matrix κ κ ℝ) (U : Finset κ) (σ : Perm κ) : 0 ≤ wt2 A U σ := Finset.prod_nonneg fun _ _ => abs_nonneg _

theorem abs_tm (A : Matrix κ κ ℝ) (U : Finset κ) (σ : Perm κ) : |tm A U σ| = wt2 A U σ := by
  rw [tm, abs_mul, Finset.abs_prod, wt2]
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]

theorem pm_tm (A : Matrix κ κ ℝ) (U : Finset κ) : pm A U = ∑ σ, tm A U σ := by
  have h1 : pm A U = pm (m2 A U) U := pm_congr fun i hi j hj => by simp [m2, hi, hj]
  have h2 : mk (m2 A U) U = m2 A U := by
    ext i j; by_cases hi : i ∈ U <;> simp [mk, m2, hi, Matrix.one_apply]
  rw [h1, pm, h2, ← det_transpose, det_apply]
  exact Finset.sum_congr rfl fun σ _ => by simp [tm, Units.smul_def]

theorem wt2_ne {A : Matrix κ κ ℝ} {U : Finset κ} {σ : Perm κ} (h : wt2 A U σ ≠ 0) (i : κ) : i ∈ U ↔ σ i ∈ U := by
  have h1 : m2 A U i (σ i) ≠ 0 := fun h0 => h (Finset.prod_eq_zero (mem_univ i) (by rw [h0, abs_zero]))
  by_cases hi : i ∈ U
  · simp only [hi, true_iff]
    by_contra h2; exact h1 (by simp [m2, hi, h2])
  · simp only [hi, false_iff]
    have : i = σ i := by by_contra h2; exact h1 (by simp [m2, hi, h2])
    rwa [← this]

theorem tm_eq_zero {A : Matrix κ κ ℝ} {U : Finset κ} {σ : Perm κ} (h : wt2 A U σ = 0) : tm A U σ = 0 := by
  rw [← abs_eq_zero, abs_tm, h]

theorem tm_fix (A : Matrix κ κ ℝ) {U : Finset κ} {x : κ} (hx : x ∉ U) (σ : Perm κ) (h : σ x = x) :
    tm A (insert x U) σ = A x x * tm A U σ := by
  rw [tm, tm, ← Finset.mul_prod_erase univ _ (mem_univ x), ← Finset.mul_prod_erase univ (fun i => m2 A U i (σ i)) (mem_univ x), h]
  have h1 : ∏ i ∈ univ.erase x, m2 A (insert x U) i (σ i) = ∏ i ∈ univ.erase x, m2 A U i (σ i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hix : i ≠ x := (Finset.mem_erase.1 hi).1
    have hsx : σ i ≠ x := fun h' => hix (σ.injective (h'.trans h.symm))
    simp [m2, hix, hsx]
  rw [h1]; simp [m2, hx]; ring

theorem tm_out (A : Matrix κ κ ℝ) {U : Finset κ} {x : κ} (hx : x ∉ U) (σ : Perm κ) (h : σ x ≠ x) : tm A U σ = 0 := by
  rw [tm, Finset.prod_eq_zero (mem_univ x), mul_zero]
  simp [m2, hx, Ne.symm h]

/-- Permutations fixing `x`. -/
theorem fix_sum (A : Matrix κ κ ℝ) {U : Finset κ} {x : κ} (hx : x ∉ U) (Q : Perm κ → Prop) [DecidablePred Q] :
    ∑ σ, (if Q σ ∧ σ x = x then tm A (insert x U) σ else 0) = A x x * ∑ σ, if Q σ then tm A U σ else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : σ x = x
  · by_cases hQ : Q σ <;> simp [h, hQ, tm_fix A hx σ h]
  · simp [h, tm_out A hx σ h]

/-- Permutations with a 2-cycle at `x`. -/
theorem swap_sum (A : Matrix κ κ ℝ) {U : Finset κ} {x j : κ} (hx : x ∉ U) (hj : j ∈ U) :
    ∑ σ : Perm κ, (if σ x = j ∧ σ j = x then tm A (insert x U) σ else 0) = -(A x j * A j x * pm A (U.erase j)) := by
  have hxj : x ≠ j := fun h => hx (h ▸ hj)
  rw [← Equiv.sum_comp (Equiv.mulRight (swap x j)), pm_tm, Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [Equiv.coe_mulRight, Perm.mul_apply, swap_apply_left, swap_apply_right]
  have xU : x ∉ U.erase j := fun h => hx (Finset.mem_of_mem_erase h)
  have jU : j ∉ U.erase j := by simp
  by_cases h1 : τ j = j
  · by_cases h2 : τ x = x
    · rw [if_pos ⟨h1, h2⟩, tm, tm, Perm.sign_mul, Perm.sign_swap hxj]
      have e1 : ∀ f : κ → ℝ, ∏ i, f i = f x * (f j * ∏ i ∈ (univ.erase x).erase j, f i) := fun f => by
        rw [Finset.mul_prod_erase (univ.erase x) f (by simp [hxj.symm]), Finset.mul_prod_erase univ f (mem_univ x)]
      rw [e1, e1 (fun i => m2 A (U.erase j) i (τ i))]
      have h3 : ∏ i ∈ (univ.erase x).erase j, m2 A (insert x U) i ((τ * swap x j) i) =
          ∏ i ∈ (univ.erase x).erase j, m2 A (U.erase j) i (τ i) := by
        apply Finset.prod_congr rfl
        intro i hi
        simp only [mem_erase, mem_univ, and_true] at hi
        have h4 : τ i ≠ x := fun h' => hi.2 (τ.injective (h'.trans h2.symm))
        have h5 : τ i ≠ j := fun h' => hi.1 (τ.injective (h'.trans h1.symm))
        simp [m2, hi.1, hi.2, h4, h5, swap_apply_of_ne_of_ne hi.2 hi.1]
      rw [h3]
      simp [m2, h1, h2, hx, hj, hxj]
      ring
    · rw [if_neg (fun h => h2 h.2), tm_out A xU τ h2]; simp
  · rw [if_neg (fun h => h1 h.1), tm_out A jU τ h1]; simp

/-- The permutations in which `x` lies in a cycle of length at least 3. -/
def Rst (A : Matrix κ κ ℝ) (x : κ) (U : Finset κ) : ℝ := ∑ σ : Perm κ, if σ x ≠ x ∧ σ (σ x) ≠ x then tm A (insert x U) σ else 0

theorem expand_one (A : Matrix κ κ ℝ) {U : Finset κ} {x : κ} (hx : x ∉ U) :
    pm A (insert x U) = A x x * pm A U - ∑ j ∈ U, A x j * A j x * pm A (U.erase j) + Rst A x U := by
  have h1 := fix_sum A hx (fun _ => True)
  simp only [true_and, if_true] at h1
  rw [pm_tm A U, ← h1, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_congr rfl fun j hj => swap_sum A hx hj, Finset.sum_comm, Rst,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, pm_tm]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : σ x = x
  · have : ∀ j ∈ U, (if σ x = j ∧ σ j = x then tm A (insert x U) σ else 0) = 0 := fun j hj => by
      rw [if_neg]; rintro ⟨h2, -⟩; exact hx (by rw [← h, h2]; exact hj)
    rw [Finset.sum_congr rfl this]; simp [h]
  by_cases h2 : σ (σ x) = x
  · by_cases h3 : σ x ∈ U
    · rw [Finset.sum_eq_single_of_mem (σ x) h3 (fun j _ hj => by rw [if_neg]; rintro ⟨h4, -⟩; exact hj h4.symm)]
      simp [h, h2]
    · have h4 : tm A (insert x U) σ = 0 := by
        apply tm_eq_zero
        by_contra h5
        have := (wt2_ne h5 x).1 (by simp)
        simp [h, h3] at this
      simp [h4]
  · have : ∀ j ∈ U, (if σ x = j ∧ σ j = x then tm A (insert x U) σ else 0) = 0 := fun j hj => by
      rw [if_neg]; rintro ⟨h3, h4⟩; exact h2 (by rw [h3, h4])
    rw [Finset.sum_congr rfl this]; simp [h, h2]

/-- Both `x` and `y` move, `x` in a cycle of length at least 3. -/
def Rs2 (A : Matrix κ κ ℝ) (x y : κ) (U : Finset κ) : ℝ :=
  ∑ σ : Perm κ, if (σ x ≠ x ∧ σ (σ x) ≠ x) ∧ σ y ≠ y then tm A (insert x (insert y U)) σ else 0

theorem expand_two (A : Matrix κ κ ℝ) {U : Finset κ} {x y : κ} (hx : x ∉ U) (hy : y ∉ U) (hxy : x ≠ y) :
    Rst A x (insert y U) = A y y * Rst A x U + Rs2 A x y U := by
  have h1 := fix_sum A (U := insert x U) (x := y) (by simp [hy, hxy.symm]) (fun σ => σ x ≠ x ∧ σ (σ x) ≠ x)
  rw [Rst, Rst, ← h1, Rs2, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.insert_comm y x U]
  by_cases h : σ x ≠ x ∧ σ (σ x) ≠ x <;> by_cases h2 : σ y = y <;> simp [h, h2]

/-! ## Bounds -/

variable {A : Matrix κ κ ℝ} {U : Finset κ} {b : ℝ}

theorem spec_bound (hb : 0 < b) (hrow : ∀ i ∈ U, ∑ j ∈ U, |A i j| ≤ b) {R : Finset κ} (hR : R ⊆ U) (φ : κ → κ) :
    b ^ R.card * ∑ σ : Perm κ, (if ∀ i ∈ R, σ i = φ i then wt2 A U σ else 0) ≤ (∏ i ∈ R, |A i (φ i)|) * b ^ U.card := by
  have h1 := perm_sum_le (m2 A U) R φ (fun i => if i ∈ U then b else 1) (by
    intro i _
    by_cases hi : i ∈ U
    · simp only [hi, if_true]
      refine le_trans (le_of_eq ?_) (hrow i hi)
      rw [← Finset.sum_subset (Finset.subset_univ U)]
      · exact Finset.sum_congr rfl fun j hj => by simp [m2, hi, hj]
      · intro j _ hj; simp [m2, hi, hj]
    · simp only [hi, if_false]
      apply le_of_eq
      rw [Finset.sum_eq_single i] <;> simp +contextual [m2, hi, eq_comm])
  have h2 : ∏ i ∈ Rᶜ, (if i ∈ U then b else 1) = b ^ (U \ R).card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 2; ext i; simp [and_comm]
  rw [h2] at h1
  have h3 : ∏ i ∈ R, |m2 A U i (φ i)| ≤ ∏ i ∈ R, |A i (φ i)| := by
    apply Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
    intro i hi
    by_cases h : φ i ∈ U <;> simp [m2, hR hi, h]
  have h4 : b ^ U.card = b ^ R.card * b ^ (U \ R).card := by
    rw [← pow_add, Finset.card_sdiff_of_subset hR, Nat.add_sub_cancel' (Finset.card_le_card hR)]
  calc _ ≤ b ^ R.card * ((∏ i ∈ R, |m2 A U i (φ i)|) * b ^ (U \ R).card) := by gcongr; exact h1
    _ ≤ b ^ R.card * ((∏ i ∈ R, |A i (φ i)|) * b ^ (U \ R).card) := by gcongr
    _ = _ := by rw [h4]; ring

theorem pm_le (hb : 0 < b) (hrow : ∀ i ∈ U, ∑ j ∈ U, |A i j| ≤ b) : |pm A U| ≤ b ^ U.card := by
  have h1 := spec_bound hb hrow (Finset.empty_subset U) id
  simp at h1
  rw [pm_tm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_tm] using h1

theorem rst_bound {x : κ} (hx : x ∉ U) (hb : 0 < b) (hrow : ∀ i ∈ insert x U, ∑ j ∈ insert x U, |A i j| ≤ b) :
    b ^ 2 * |Rst A x U| ≤ b ^ U.card * ∑ j ∈ U, |A x j| * (∑ i ∈ U.erase j, |A i x|) * (∑ k ∈ U.erase j, |A j k|) := by
  have h1 : |Rst A x U| ≤ ∑ j ∈ U, ∑ i ∈ U.erase j, ∑ k ∈ U.erase j,
      ∑ σ : Perm κ, (if σ x = j ∧ σ i = x ∧ σ j = k then wt2 A (insert x U) σ else 0) := by
    have h2 : ∑ j ∈ U, ∑ i ∈ U.erase j, ∑ k ∈ U.erase j,
        ∑ σ : Perm κ, (if σ x = j ∧ σ i = x ∧ σ j = k then wt2 A (insert x U) σ else 0) =
        ∑ σ : Perm κ, ∑ j ∈ U, ∑ i ∈ U.erase j, ∑ k ∈ U.erase j, (if σ x = j ∧ σ i = x ∧ σ j = k then wt2 A (insert x U) σ else 0) := by
      symm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
    rw [h2, Rst]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    have hn : ∀ j i k, 0 ≤ (if σ x = j ∧ σ i = x ∧ σ j = k then wt2 A (insert x U) σ else 0) := fun j i k => by
      split_ifs; exacts [wt2_nonneg _ _ _, le_rfl]
    split_ifs with h
    · by_cases h0 : wt2 A (insert x U) σ = 0
      · rw [abs_tm, h0]
        exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by simp
      have hU := wt2_ne h0
      have a1 : σ x ∈ U := by have := (hU x).1 (by simp); simpa [h.1] using this
      have a2 : σ.symm x ∈ U := by
        have := (hU (σ.symm x)).2 (by simp)
        rw [Finset.mem_insert] at this
        exact this.resolve_left fun h' => h.1 ((Equiv.symm_apply_eq σ).1 h').symm
      have a3 : σ.symm x ≠ σ x := fun h' => h.2 (by rw [← h']; simp)
      have a4 : σ (σ x) ∈ U := by
        have := (hU (σ x)).1 (by simp [a1]); simpa [h.2] using this
      have a5 : σ (σ x) ≠ σ x := fun h' => h.1 (σ.injective h')
      rw [abs_tm]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ i ∈ U.erase j, ∑ k ∈ U.erase j,
        (if σ x = j ∧ σ i = x ∧ σ j = k then wt2 A (insert x U) σ else 0))
        (fun j _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hn j i k) a1)
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ k ∈ U.erase (σ x),
        (if σ x = σ x ∧ σ i = x ∧ σ (σ x) = k then wt2 A (insert x U) σ else 0))
        (fun i _ => Finset.sum_nonneg fun k _ => hn _ i k) (Finset.mem_erase.2 ⟨a3, a2⟩))
      refine le_trans ?_ (Finset.single_le_sum (f := fun k =>
        (if σ x = σ x ∧ σ (σ.symm x) = x ∧ σ (σ x) = k then wt2 A (insert x U) σ else 0))
        (fun k _ => hn _ _ k) (Finset.mem_erase.2 ⟨a5, a4⟩))
      simp
    · rw [abs_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn _ _ _
  have h3 : ∀ j ∈ U, ∀ i ∈ U.erase j, ∀ k ∈ U.erase j,
      b ^ 3 * ∑ σ : Perm κ, (if σ x = j ∧ σ i = x ∧ σ j = k then wt2 A (insert x U) σ else 0) ≤
        |A x j| * |A i x| * |A j k| * b ^ (U.card + 1) := by
    intro j hj i hi k hk
    obtain ⟨hij, hi⟩ := Finset.mem_erase.1 hi
    have hxj : x ≠ j := fun h => hx (h ▸ hj)
    have hxi : x ≠ i := fun h => hx (h ▸ hi)
    have h4 := spec_bound hb hrow (R := {x, i, j}) (by intro y; simp; rintro (rfl | rfl | rfl) <;> simp [hi, hj])
      (fun y => if y = x then j else if y = j then k else x)
    have hc : ({x, i, j} : Finset κ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxi, hxj]), Finset.card_insert_of_notMem (by simp [hij]), Finset.card_singleton]
    rw [hc, Finset.card_insert_of_notMem hx, Finset.prod_insert (by simp [hxi, hxj]), Finset.prod_insert (by simp [hij]),
      Finset.prod_singleton] at h4
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, if_true, hxi.symm, hxj.symm, hij, if_false] at h4
    rw [← mul_assoc] at h4
    exact h4
  have h5 : b ^ 3 * |Rst A x U| ≤ b ^ (U.card + 1) * ∑ j ∈ U, |A x j| * (∑ i ∈ U.erase j, |A i x|) * (∑ k ∈ U.erase j, |A j k|) := by
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun i hi => ?_
    have := h3 j hj i hi k hk
    rw [Finset.mul_sum] at this
    refine this.trans (le_of_eq (by ring))
  have : b * (b ^ 2 * |Rst A x U|) ≤ b * (b ^ U.card * ∑ j ∈ U, |A x j| * (∑ i ∈ U.erase j, |A i x|) * (∑ k ∈ U.erase j, |A j k|)) := by
    calc _ = b ^ 3 * |Rst A x U| := by ring
      _ ≤ _ := h5
      _ = _ := by ring
  exact le_of_mul_le_mul_left this hb

end
end Dense
