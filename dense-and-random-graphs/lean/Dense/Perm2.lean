import Dense.Perm

/-!
# Two marked indices that both move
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
variable {A : Matrix κ κ ℝ} {U0 : Finset κ} {b δ : ℝ} {x y : κ}

/-- Prescribed values on `R`; the rows in `Q` leave the diagonal and avoid `x`, `y`. -/
theorem spec2 (hx : x ∉ U0) (hy : y ∉ U0) (hb : 0 < b) (hδ : 0 ≤ δ)
    (hrow : ∀ i ∈ insert x (insert y U0), ∑ j ∈ insert x (insert y U0), |A i j| ≤ b)
    (hoff : ∀ q ∈ U0, ∑ m ∈ U0.erase q, |A q m| ≤ δ) {R Q : Finset κ} (hR : R ⊆ insert x (insert y U0)) (hQ : Q ⊆ U0) (hRQ : Disjoint R Q)
    (φ : κ → κ) :
    b ^ (R.card + Q.card) * ∑ σ : Perm κ, (if (∀ i ∈ R, σ i = φ i) ∧ ∀ q ∈ Q, σ q ≠ q ∧ σ q ≠ x ∧ σ q ≠ y then
      wt2 A (insert x (insert y U0)) σ else 0) ≤ (∏ i ∈ R, |A i (φ i)|) * δ ^ Q.card * b ^ (insert x (insert y U0)).card := by
  set U := insert x (insert y U0) with hU
  have hQU : Q ⊆ U := hQ.trans ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))
  let M : Matrix κ κ ℝ := fun i j => if i ∈ Q ∧ (j = i ∨ j = x ∨ j = y) then 0 else m2 A U i j
  have h1 := perm_sum_le M R φ (fun i => if i ∈ Q then δ else if i ∈ U then b else 1) (by
    intro i _
    by_cases hq : i ∈ Q
    · simp only [hq, if_true]
      refine le_trans (le_of_eq ?_) (hoff i (hQ hq))
      rw [← Finset.sum_subset (Finset.subset_univ (U0.erase i))]
      · apply Finset.sum_congr rfl
        intro j hj
        obtain ⟨h1, h2⟩ := Finset.mem_erase.1 hj
        have h3 : j ≠ x := fun h => hx (h ▸ h2)
        have h4 : j ≠ y := fun h => hy (h ▸ h2)
        have hiU : i ∈ U := hQU hq
        have hjU : j ∈ U := by simp [hU, h2]
        simp [M, m2, h1, h3, h4, hiU, hjU]
      · intro j _ hj
        rw [abs_eq_zero]
        by_cases h5 : j = i ∨ j = x ∨ j = y
        · simp [M, hq, h5]
        · have h6 : j ∉ U := by
            simp only [not_or] at h5
            simp only [mem_erase, not_and, hU, mem_insert, not_or] at hj ⊢
            exact ⟨h5.2.1, h5.2.2, hj h5.1⟩
          simp [M, h5, m2, hQU hq, h6]
    · simp only [hq, if_false]
      have e : ∀ j, M i j = m2 A U i j := fun j => by simp [M, hq]
      simp only [e]
      by_cases hi : i ∈ U
      · simp only [hi, if_true]
        refine le_trans (le_of_eq ?_) (hrow i hi)
        rw [← Finset.sum_subset (Finset.subset_univ U)]
        · exact Finset.sum_congr rfl fun j hj => by simp [m2, hi, hj]
        · intro j _ hj; simp [m2, hi, hj]
      · simp only [hi, if_false]
        apply le_of_eq
        rw [Finset.sum_eq_single i] <;> simp +contextual [m2, hi, eq_comm])
  have h2 : ∏ i ∈ Rᶜ, (if i ∈ Q then δ else if i ∈ U then b else 1) = δ ^ Q.card * b ^ (U \ (R ∪ Q)).card := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 3
    · ext i; simp only [mem_filter, mem_compl]
      exact ⟨fun h => h.2, fun h => ⟨Finset.disjoint_right.1 hRQ h, h⟩⟩
    · ext i; simp only [mem_filter, mem_compl, mem_sdiff, mem_union]; tauto
  rw [h2] at h1
  have h3 : ∑ σ : Perm κ, (if (∀ i ∈ R, σ i = φ i) ∧ ∀ q ∈ Q, σ q ≠ q ∧ σ q ≠ x ∧ σ q ≠ y then wt2 A U σ else 0) ≤
      ∑ σ : Equiv.Perm κ, (if ∀ i ∈ R, σ i = φ i then ∏ i, |M i (σ i)| else 0) := by
    apply Finset.sum_le_sum
    intro σ _
    by_cases h4 : ∀ i ∈ R, σ i = φ i
    · by_cases h5 : ∀ q ∈ Q, σ q ≠ q ∧ σ q ≠ x ∧ σ q ≠ y
      · rw [if_pos ⟨h4, h5⟩, if_pos h4, wt2]
        apply le_of_eq
        apply Finset.prod_congr rfl
        intro i _
        by_cases hq : i ∈ Q
        · simp [M, h5 i hq]
        · simp [M, hq]
      · rw [if_neg fun h => h5 h.2, if_pos h4]; exact Finset.prod_nonneg fun _ _ => abs_nonneg _
    · rw [if_neg fun h => h4 h.1, if_neg h4]
  have h3' : ∏ i ∈ R, |M i (φ i)| ≤ ∏ i ∈ R, |A i (φ i)| := by
    apply Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
    intro i hi
    have hq : i ∉ Q := Finset.disjoint_left.1 hRQ hi
    by_cases h : φ i ∈ U <;> simp [M, hq, m2, hR hi, h]
  have h4 : b ^ U.card = b ^ (R.card + Q.card) * b ^ (U \ (R ∪ Q)).card := by
    rw [← pow_add, Finset.card_sdiff_of_subset (Finset.union_subset hR hQU), Finset.card_union_of_disjoint hRQ]
    congr 1
    have := Finset.card_le_card (Finset.union_subset hR hQU)
    rw [Finset.card_union_of_disjoint hRQ] at this
    omega
  calc _ ≤ b ^ (R.card + Q.card) * ((∏ i ∈ R, |M i (φ i)|) * (δ ^ Q.card * b ^ (U \ (R ∪ Q)).card)) := by
        gcongr; exact h3.trans h1
    _ ≤ b ^ (R.card + Q.card) * ((∏ i ∈ R, |A i (φ i)|) * (δ ^ Q.card * b ^ (U \ (R ∪ Q)).card)) := by gcongr
    _ = _ := by rw [h4]; ring

/-- `x → j`, `i → x`, `y → l`, `k → y`. -/
def PC (x y i j k l : κ) (σ : Perm κ) : Prop := σ x = j ∧ σ i = x ∧ σ y = l ∧ σ k = y
/-- `x → y → l`, `i → x`. -/
def PA (x y i l : κ) (σ : Perm κ) : Prop := σ x = y ∧ σ i = x ∧ σ y = l
instance (x y i j k l : κ) (σ : Perm κ) : Decidable (PC x y i j k l σ) := by unfold PC; infer_instance
instance (x y i l : κ) (σ : Perm κ) : Decidable (PA x y i l σ) := by unfold PA; infer_instance

theorem casesPC (hx : x ∉ U0) (hy : y ∉ U0) (hxy : x ≠ y) (hb : 0 < b) (hδ : 0 ≤ δ)
    (hrow : ∀ i ∈ insert x (insert y U0), ∑ j ∈ insert x (insert y U0), |A i j| ≤ b)
    (hoff : ∀ q ∈ U0, ∑ m ∈ U0.erase q, |A q m| ≤ δ) {i j k l : κ} (hi : i ∈ U0) (hj : j ∈ U0) (hk : k ∈ U0) (hl : l ∈ U0) (hij : i ≠ j)
    (hik : i ≠ k) (hjl : j ≠ l) :
    b ^ (2 + (({j, l} : Finset κ) \ {i, k}).card) * ∑ σ : Perm κ, (if PC x y i j k l σ then wt2 A (insert x (insert y U0)) σ else 0) ≤
      |A x j| * |A i x| * |A y l| * |A k y| * δ ^ (({j, l} : Finset κ) \ {i, k}).card * b ^ U0.card := by
  have nx : ∀ {z}, z ∈ U0 → z ≠ x := fun h h' => hx (h' ▸ h)
  have ny : ∀ {z}, z ∈ U0 → z ≠ y := fun h h' => hy (h' ▸ h)
  set Q := ({j, l} : Finset κ) \ {i, k} with hQ
  have hQ0 : Q ⊆ U0 := by intro z hz; simp only [hQ, mem_sdiff, mem_insert, mem_singleton] at hz; rcases hz.1 with rfl | rfl <;> assumption
  have h1 := spec2 (A := A) (R := {x, y, i, k}) (Q := Q) hx hy hb hδ hrow hoff
    (by intro z; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl | rfl) <;> simp [hi, hk]) hQ0
    (by rw [Finset.disjoint_left]; intro z hz hz'
        have hz0 := hQ0 hz'
        simp only [hQ, mem_sdiff, mem_insert, mem_singleton] at hz hz'
        rcases hz with rfl | rfl | rfl | rfl
        · exact hx hz0
        · exact hy hz0
        · exact hz'.2 (Or.inl rfl)
        · exact hz'.2 (Or.inr rfl))
    (fun z => if z = x then j else if z = y then l else if z = i then x else y)
  have hc : ({x, y, i, k} : Finset κ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, (nx hi).symm, (nx hk).symm]), Finset.card_insert_of_notMem (by simp [(ny hi).symm, (ny hk).symm]),
      Finset.card_pair hik]
  have hcU : (insert x (insert y U0)).card = U0.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hx]), Finset.card_insert_of_notMem hy]
  rw [hc, hcU, Finset.prod_insert (by simp [hxy, (nx hi).symm, (nx hk).symm]), Finset.prod_insert (by simp [(ny hi).symm, (ny hk).symm]),
    Finset.prod_pair hik] at h1
  simp only [if_true, nx hi, nx hk, ny hi, ny hk, hxy.symm, hik.symm, if_false] at h1
  have h2 : ∑ σ : Perm κ, (if PC x y i j k l σ then wt2 A (insert x (insert y U0)) σ else 0) ≤
      ∑ σ : Perm κ, (if (∀ z ∈ ({x, y, i, k} : Finset κ), σ z = if z = x then j else if z = y then l else if z = i then x else y) ∧
        ∀ q ∈ Q, σ q ≠ q ∧ σ q ≠ x ∧ σ q ≠ y then wt2 A (insert x (insert y U0)) σ else 0) := by
    apply Finset.sum_le_sum; intro σ _
    by_cases h : PC x y i j k l σ
    · rw [if_pos h, if_pos]
      obtain ⟨p1, p2, p3, p4⟩ := h
      refine ⟨?_, ?_⟩
      · intro z; simp only [mem_insert, mem_singleton]
        rintro (rfl | rfl | rfl | rfl)
        · simp [p1]
        · simp [p3, hxy.symm]
        · simp [p2, nx hi, ny hi]
        · simp [p4, nx hk, ny hk, hik.symm]
      · intro q hq
        have hq0 := hQ0 hq
        simp only [hQ, mem_sdiff, mem_insert, mem_singleton, not_or] at hq
        refine ⟨?_, fun h => hq.2.1 (σ.injective (h.trans p2.symm)), fun h => hq.2.2 (σ.injective (h.trans p4.symm))⟩
        rcases hq.1 with rfl | rfl
        · exact fun h => nx hj (σ.injective (h.trans p1.symm))
        · exact fun h => ny hl (σ.injective (h.trans p3.symm))
    · rw [if_neg h]; split_ifs; exacts [wt2_nonneg _ _ _, le_rfl]
  have h3 : b ^ 2 * (b ^ (2 + Q.card) * ∑ σ : Perm κ, (if PC x y i j k l σ then wt2 A (insert x (insert y U0)) σ else 0)) ≤
      b ^ 2 * (|A x j| * |A i x| * |A y l| * |A k y| * δ ^ Q.card * b ^ U0.card) := by
    calc _ = b ^ (4 + Q.card) * ∑ σ : Perm κ, (if PC x y i j k l σ then wt2 A (insert x (insert y U0)) σ else 0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := h1
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 (by positivity)

theorem casesPA (hx : x ∉ U0) (hy : y ∉ U0) (hxy : x ≠ y) (hb : 0 < b) (hδ : 0 ≤ δ)
    (hrow : ∀ i ∈ insert x (insert y U0), ∑ j ∈ insert x (insert y U0), |A i j| ≤ b)
    (hoff : ∀ q ∈ U0, ∑ m ∈ U0.erase q, |A q m| ≤ δ) {i l : κ} (hi : i ∈ U0) (hl : l ∈ U0) :
    b ^ (1 + (({l} : Finset κ) \ {i}).card) * ∑ σ : Perm κ, (if PA x y i l σ then wt2 A (insert x (insert y U0)) σ else 0) ≤
      |A x y| * |A i x| * |A y l| * δ ^ (({l} : Finset κ) \ {i}).card * b ^ U0.card := by
  have nx : ∀ {z}, z ∈ U0 → z ≠ x := fun h h' => hx (h' ▸ h)
  have ny : ∀ {z}, z ∈ U0 → z ≠ y := fun h h' => hy (h' ▸ h)
  set Q := ({l} : Finset κ) \ {i} with hQ
  have hQ0 : Q ⊆ U0 := by intro z hz; simp only [hQ, mem_sdiff, mem_singleton] at hz; rw [hz.1]; exact hl
  have h1 := spec2 (A := A) (R := {x, y, i}) (Q := Q) hx hy hb hδ hrow hoff
    (by intro z; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> simp [hi]) hQ0
    (by rw [Finset.disjoint_left]; intro z hz hz'
        have hz0 := hQ0 hz'
        simp only [hQ, mem_sdiff, mem_insert, mem_singleton] at hz hz'
        rcases hz with rfl | rfl | rfl
        · exact hx hz0
        · exact hy hz0
        · exact hz'.2 rfl)
    (fun z => if z = x then y else if z = y then l else x)
  have hc : ({x, y, i} : Finset κ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, (nx hi).symm]), Finset.card_pair (ny hi).symm]
  have hcU : (insert x (insert y U0)).card = U0.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hxy, hx]), Finset.card_insert_of_notMem hy]
  rw [hc, hcU, Finset.prod_insert (by simp [hxy, (nx hi).symm]), Finset.prod_pair (ny hi).symm] at h1
  simp only [if_true, nx hi, ny hi, hxy.symm, if_false] at h1
  have h2 : ∑ σ : Perm κ, (if PA x y i l σ then wt2 A (insert x (insert y U0)) σ else 0) ≤
      ∑ σ : Perm κ, (if (∀ z ∈ ({x, y, i} : Finset κ), σ z = if z = x then y else if z = y then l else x) ∧
        ∀ q ∈ Q, σ q ≠ q ∧ σ q ≠ x ∧ σ q ≠ y then wt2 A (insert x (insert y U0)) σ else 0) := by
    apply Finset.sum_le_sum; intro σ _
    by_cases h : PA x y i l σ
    · rw [if_pos h, if_pos]
      obtain ⟨p1, p2, p3⟩ := h
      refine ⟨?_, ?_⟩
      · intro z; simp only [mem_insert, mem_singleton]
        rintro (rfl | rfl | rfl)
        · simp [p1]
        · simp [p3, hxy.symm]
        · simp [p2, nx hi, ny hi]
      · intro q hq
        have hq0 := hQ0 hq
        simp only [hQ, mem_sdiff, mem_singleton] at hq
        refine ⟨?_, fun h => hq.2 (σ.injective (h.trans p2.symm)), fun h => nx hq0 (σ.injective (h.trans p1.symm))⟩
        rw [hq.1]
        exact fun h => ny hl (σ.injective (h.trans p3.symm))
    · rw [if_neg h]; split_ifs; exacts [wt2_nonneg _ _ _, le_rfl]
  have h3 : b ^ 2 * (b ^ (1 + Q.card) * ∑ σ : Perm κ, (if PA x y i l σ then wt2 A (insert x (insert y U0)) σ else 0)) ≤
      b ^ 2 * (|A x y| * |A i x| * |A y l| * δ ^ Q.card * b ^ U0.card) := by
    calc _ = b ^ (3 + Q.card) * ∑ σ : Perm κ, (if PA x y i l σ then wt2 A (insert x (insert y U0)) σ else 0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ _ := h1
      _ = _ := by ring
  exact le_of_mul_le_mul_left h3 (by positivity)

theorem PA_swap (x y k j : κ) (σ : Perm κ) : (σ y = x ∧ σ k = y ∧ σ x = j) ↔ PA y x k j σ := Iff.rfl

/-- The remainder is covered by the three patterns. -/
theorem rs2_cover (hx : x ∉ U0) (hy : y ∉ U0) (hxy : x ≠ y) :
    |Rs2 A x y U0| ≤
      (∑ i ∈ U0, ∑ j ∈ U0, ∑ k ∈ U0, ∑ l ∈ U0, if i ≠ j ∧ i ≠ k ∧ j ≠ l then
        ∑ σ : Perm κ, (if PC x y i j k l σ then wt2 A (insert x (insert y U0)) σ else 0) else 0) +
      (∑ i ∈ U0, ∑ l ∈ U0, ∑ σ : Perm κ, (if PA x y i l σ then wt2 A (insert x (insert y U0)) σ else 0)) +
      (∑ i ∈ U0, ∑ l ∈ U0, ∑ σ : Perm κ, (if PA y x i l σ then wt2 A (insert x (insert y U0)) σ else 0)) := by
  have w0 := wt2_nonneg A (insert x (insert y U0))
  have c1 : ∑ i ∈ U0, ∑ j ∈ U0, ∑ k ∈ U0, ∑ l ∈ U0, (if i ≠ j ∧ i ≠ k ∧ j ≠ l then
        ∑ σ : Perm κ, (if PC x y i j k l σ then wt2 A (insert x (insert y U0)) σ else 0) else 0) =
      ∑ σ : Perm κ, ∑ i ∈ U0, ∑ j ∈ U0, ∑ k ∈ U0, ∑ l ∈ U0, (if (i ≠ j ∧ i ≠ k ∧ j ≠ l) ∧ PC x y i j k l σ then
        wt2 A (insert x (insert y U0)) σ else 0) := by
    symm
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro l _
    by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ l
    · simp only [h, true_and, if_true, ne_eq, not_false_eq_true, and_self]
    · simp only [h, false_and, if_false, Finset.sum_const_zero]
  have c2 : ∀ x' y' : κ, ∑ i ∈ U0, ∑ l ∈ U0, ∑ σ : Perm κ, (if PA x' y' i l σ then wt2 A (insert x (insert y U0)) σ else 0) =
      ∑ σ : Perm κ, ∑ i ∈ U0, ∑ l ∈ U0, (if PA x' y' i l σ then wt2 A (insert x (insert y U0)) σ else 0) := by
    intro x' y'
    symm
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
  rw [c1, c2, c2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Rs2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  have n1 : 0 ≤ ∑ i ∈ U0, ∑ j ∈ U0, ∑ k ∈ U0, ∑ l ∈ U0, (if (i ≠ j ∧ i ≠ k ∧ j ≠ l) ∧ PC x y i j k l σ then
        wt2 A (insert x (insert y U0)) σ else 0) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs; exacts [w0 σ, le_rfl]
  have n2 : ∀ x' y' : κ, 0 ≤ ∑ i ∈ U0, ∑ l ∈ U0, (if PA x' y' i l σ then wt2 A (insert x (insert y U0)) σ else 0) := fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs; exacts [w0 σ, le_rfl]
  have big2 : ∀ x' y' i l, i ∈ U0 → l ∈ U0 → PA x' y' i l σ → wt2 A (insert x (insert y U0)) σ ≤
      ∑ i ∈ U0, ∑ l ∈ U0, (if PA x' y' i l σ then wt2 A (insert x (insert y U0)) σ else 0) := by
    intro x' y' i l hi hl h
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ l ∈ U0, (if PA x' y' i l σ then wt2 A (insert x (insert y U0)) σ else 0))
      (fun i _ => Finset.sum_nonneg fun _ _ => by split_ifs; exacts [w0 σ, le_rfl]) hi)
    refine le_trans ?_ (Finset.single_le_sum (f := fun l => (if PA x' y' i l σ then wt2 A (insert x (insert y U0)) σ else 0))
      (fun l _ => by split_ifs; exacts [w0 σ, le_rfl]) hl)
    simp [h]
  split_ifs with h
  swap
  · rw [abs_zero]; linarith [n2 x y, n2 y x]
  obtain ⟨⟨a1, a2⟩, a3⟩ := h
  rw [abs_tm]
  by_cases hw : wt2 A (insert x (insert y U0)) σ = 0
  · rw [hw]; have := n2 x y; have := n2 y x
    simp only [hw] at *; linarith
  have hU := wt2_ne hw
  have sx := (hU x).1 (by simp)
  have sy := (hU y).1 (by simp)
  have tx := (hU (σ.symm x)).2 (by simp)
  have ty := (hU (σ.symm y)).2 (by simp)
  have qx : σ (σ.symm x) = x := by simp
  have qy : σ (σ.symm y) = y := by simp
  set i := σ.symm x
  set k := σ.symm y
  simp only [mem_insert] at sx sy tx ty
  have i1 : i ≠ x := fun h => a1 (by rw [← h, qx, h])
  have k1 : k ≠ y := fun h => a3 (by rw [← h, qy, h])
  by_cases h1 : σ x = y
  · have i2 : i ≠ y := fun h => a2 (by rw [h1, ← h, qx])
    have l1 : σ y ≠ x := by rw [← h1]; exact a2
    have := big2 x y i (σ y) ((tx.resolve_left i1).resolve_left i2) ((sy.resolve_left l1).resolve_left a3) ⟨h1, qx, rfl⟩
    linarith [n2 y x]
  by_cases h2 : σ y = x
  · have k2 : k ≠ x := fun h => h1 (by rw [← h, qy])
    have := big2 y x k (σ x) ((ty.resolve_left k2).resolve_left k1) ((sx.resolve_left a1).resolve_left h1) ⟨h2, qy, rfl⟩
    linarith [n2 x y]
  have i2 : i ≠ y := fun h => h2 (by rw [← h, qx])
  have k2 : k ≠ x := fun h => h1 (by rw [← h, qy])
  have mi := (tx.resolve_left i1).resolve_left i2
  have mk := (ty.resolve_left k2).resolve_left k1
  have mj := (sx.resolve_left a1).resolve_left h1
  have ml := (sy.resolve_left h2).resolve_left a3
  have hij : i ≠ σ x := fun h => a2 (by rw [← h, qx])
  have hik : i ≠ k := fun h => hxy (by rw [← qx, h, qy])
  have hjl : σ x ≠ σ y := fun h => hxy (σ.injective h)
  have : wt2 A (insert x (insert y U0)) σ ≤ ∑ i ∈ U0, ∑ j ∈ U0, ∑ k ∈ U0, ∑ l ∈ U0, (if (i ≠ j ∧ i ≠ k ∧ j ≠ l) ∧ PC x y i j k l σ then
        wt2 A (insert x (insert y U0)) σ else 0) := by
    have nn : ∀ i j k l, 0 ≤ (if (i ≠ j ∧ i ≠ k ∧ j ≠ l) ∧ PC x y i j k l σ then wt2 A (insert x (insert y U0)) σ else 0) := fun i j k l => by
      split_ifs; exacts [w0 σ, le_rfl]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j ∈ U0, ∑ k ∈ U0, ∑ l ∈ U0, (if (i ≠ j ∧ i ≠ k ∧ j ≠ l) ∧ PC x y i j k l σ then
        wt2 A (insert x (insert y U0)) σ else 0))
      (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => nn i j k l) mi)
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ k ∈ U0, ∑ l ∈ U0, (if (i ≠ j ∧ i ≠ k ∧ j ≠ l) ∧ PC x y i j k l σ then
        wt2 A (insert x (insert y U0)) σ else 0))
      (fun j _ => Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => nn i j k l) mj)
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ l ∈ U0, (if (i ≠ σ x ∧ i ≠ k ∧ σ x ≠ l) ∧ PC x y i (σ x) k l σ then
        wt2 A (insert x (insert y U0)) σ else 0))
      (fun k _ => Finset.sum_nonneg fun l _ => nn i _ k l) mk)
    refine le_trans ?_ (Finset.single_le_sum (f := fun l => (if (i ≠ σ x ∧ i ≠ k ∧ σ x ≠ l) ∧ PC x y i (σ x) k l σ then
        wt2 A (insert x (insert y U0)) σ else 0))
      (fun l _ => nn i _ k l) ml)
    rw [if_pos ⟨⟨hij, hik, hjl⟩, rfl, qx, rfl, qy⟩]
  linarith [n2 x y, n2 y x]

end
end Dense
