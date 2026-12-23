import CoverFour.Positivity.EighteenSets

/-!
# `E3` from below by explicit polynomials

`E3det` is at least the sum of the 18 squares of the edge sets `{az, za', a''z'}`; `E3match` and `E3cube` are written out.
-/

open Finset

namespace CoverFour

/-! ## Sums over the six permutations -/

def e0 : Equiv.Perm (Fin 3) := ⟨![0, 1, 2], ![0, 1, 2], by decide, by decide⟩
def e1 : Equiv.Perm (Fin 3) := ⟨![0, 2, 1], ![0, 2, 1], by decide, by decide⟩
def e2 : Equiv.Perm (Fin 3) := ⟨![1, 0, 2], ![1, 0, 2], by decide, by decide⟩
def e3 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
def e4 : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
def e5 : Equiv.Perm (Fin 3) := ⟨![2, 1, 0], ![2, 1, 0], by decide, by decide⟩

lemma sum_perm (f : Equiv.Perm (Fin 3) → ℝ) : ∑ ρ, f ρ = f e0 + f e1 + f e2 + f e3 + f e4 + f e5 := by
  have h : (univ : Finset (Equiv.Perm (Fin 3))) = {e0, e1, e2, e3, e4, e5} := by decide +kernel
  rw [h, sum_insert (by decide +kernel), sum_insert (by decide +kernel), sum_insert (by decide +kernel),
    sum_insert (by decide +kernel), sum_insert (by decide +kernel), sum_singleton]
  ring

lemma perm_val : e0 0 = 0 ∧ e0 1 = 1 ∧ e0 2 = 2 ∧ e1 0 = 0 ∧ e1 1 = 2 ∧ e1 2 = 1 ∧ e2 0 = 1 ∧ e2 1 = 0 ∧ e2 2 = 2 ∧ e3 0 = 1 ∧ e3 1 = 2 ∧ e3 2 = 0 ∧ e4 0 = 2 ∧ e4 1 = 0 ∧ e4 2 = 1 ∧ e5 0 = 2 ∧ e5 1 = 1 ∧ e5 2 = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

lemma eps_val : (eps e0 e0 : ℝ) = 1 ∧ (eps e0 e1 : ℝ) = -1 ∧ (eps e0 e2 : ℝ) = -1 ∧ (eps e0 e3 : ℝ) = -1 ∧ (eps e0 e4 : ℝ) = -1 ∧ (eps e0 e5 : ℝ) = 1 ∧
    (eps e1 e0 : ℝ) = -1 ∧ (eps e1 e1 : ℝ) = 1 ∧ (eps e1 e2 : ℝ) = -1 ∧ (eps e1 e3 : ℝ) = 1 ∧ (eps e1 e4 : ℝ) = -1 ∧ (eps e1 e5 : ℝ) = -1 ∧
    (eps e2 e0 : ℝ) = -1 ∧ (eps e2 e1 : ℝ) = -1 ∧ (eps e2 e2 : ℝ) = 1 ∧ (eps e2 e3 : ℝ) = -1 ∧ (eps e2 e4 : ℝ) = 1 ∧ (eps e2 e5 : ℝ) = -1 ∧
    (eps e3 e0 : ℝ) = -1 ∧ (eps e3 e1 : ℝ) = 1 ∧ (eps e3 e2 : ℝ) = -1 ∧ (eps e3 e3 : ℝ) = 1 ∧ (eps e3 e4 : ℝ) = -1 ∧ (eps e3 e5 : ℝ) = -1 ∧
    (eps e4 e0 : ℝ) = -1 ∧ (eps e4 e1 : ℝ) = -1 ∧ (eps e4 e2 : ℝ) = 1 ∧ (eps e4 e3 : ℝ) = -1 ∧ (eps e4 e4 : ℝ) = 1 ∧ (eps e4 e5 : ℝ) = -1 ∧
    (eps e5 e0 : ℝ) = 1 ∧ (eps e5 e1 : ℝ) = -1 ∧ (eps e5 e2 : ℝ) = -1 ∧ (eps e5 e3 : ℝ) = -1 ∧ (eps e5 e4 : ℝ) = -1 ∧ (eps e5 e5 : ℝ) = 1 := by
  refine ⟨ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide),
    ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide),
    ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)⟩

/-! ## The pieces -/

/-- Order sum for one matching: `f, g, h` are the pairs of opposite orders. -/
def mt (f g h : ℝ) : ℝ := 2 * (f ^ 2 + g ^ 2 + h ^ 2) - (f + g + h) ^ 2

/-- The six matchings written out. -/
def Mx (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ) : ℝ :=
    x 0 1 * x 1 2 * x 2 3 * mt (x 0 0 * x 1 1 * x 2 2 * y 2 + x 2 0 * x 1 3 * x 0 2 * y 0)
        (x 0 0 * x 2 1 * x 1 3 * y 1 + x 1 0 * x 2 2 * x 0 3 * y 0)
        (x 1 0 * x 0 2 * x 2 1 * y 2 + x 2 0 * x 0 3 * x 1 1 * y 1)
    + x 0 1 * x 1 3 * x 2 2 * mt (x 0 0 * x 1 1 * x 2 3 * y 1 + x 2 0 * x 1 2 * x 0 3 * y 0)
        (x 0 0 * x 2 1 * x 1 2 * y 2 + x 1 0 * x 2 3 * x 0 2 * y 0)
        (x 1 0 * x 0 3 * x 2 1 * y 1 + x 2 0 * x 0 2 * x 1 1 * y 2)
    + x 0 2 * x 1 1 * x 2 3 * mt (x 0 0 * x 1 2 * x 2 1 * y 2 + x 2 0 * x 1 3 * x 0 1 * y 1)
        (x 0 0 * x 2 2 * x 1 3 * y 0 + x 1 0 * x 2 1 * x 0 3 * y 1)
        (x 1 0 * x 0 1 * x 2 2 * y 2 + x 2 0 * x 0 3 * x 1 2 * y 0)
    + x 0 2 * x 1 3 * x 2 1 * mt (x 0 0 * x 1 2 * x 2 3 * y 0 + x 2 0 * x 1 1 * x 0 3 * y 1)
        (x 0 0 * x 2 2 * x 1 1 * y 2 + x 1 0 * x 2 3 * x 0 1 * y 1)
        (x 1 0 * x 0 3 * x 2 2 * y 0 + x 2 0 * x 0 1 * x 1 2 * y 2)
    + x 0 3 * x 1 1 * x 2 2 * mt (x 0 0 * x 1 3 * x 2 1 * y 1 + x 2 0 * x 1 2 * x 0 1 * y 2)
        (x 0 0 * x 2 3 * x 1 2 * y 0 + x 1 0 * x 2 1 * x 0 2 * y 2)
        (x 1 0 * x 0 1 * x 2 3 * y 1 + x 2 0 * x 0 2 * x 1 3 * y 0)
    + x 0 3 * x 1 2 * x 2 1 * mt (x 0 0 * x 1 3 * x 2 2 * y 0 + x 2 0 * x 1 1 * x 0 2 * y 2)
        (x 0 0 * x 2 3 * x 1 1 * y 1 + x 1 0 * x 2 2 * x 0 1 * y 2)
        (x 1 0 * x 0 2 * x 2 3 * y 0 + x 2 0 * x 0 1 * x 1 3 * y 1)

lemma E3match_eq (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ) : E3match x y = Mx x y := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17⟩ := perm_val
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35⟩ := eps_val
  have inner : ∀ f : Equiv.Perm (Fin 3) → ℝ, ∑ ρ, ∑ ρ', eps ρ ρ' * (f ρ * f ρ') =
      mt (f e0 + f e5) (f e1 + f e3) (f e2 + f e4) := by
    intro f
    simp only [sum_perm, q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17, q18, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28, q29, q30, q31, q32, q33, q34, q35]
    unfold mt; ring
  unfold E3match
  simp only [inner]
  rw [sum_perm]
  simp only [ordw, Fin.prod_univ_three, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = 3 from rfl]
  unfold Mx; ring

/-- The 18 cubes written out. -/
def Cx (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ) : ℝ :=
    4 * x 0 0 * x 0 1 * x 0 2 * x 1 0 * x 1 1 * x 1 3 * x 2 1 * x 2 2 * x 2 3 * y 1 * y 2
    + 4 * x 0 0 * x 0 1 * x 0 2 * x 1 0 * x 1 2 * x 1 3 * x 2 1 * x 2 2 * x 2 3 * y 0 * y 2
    + 4 * x 0 0 * x 0 1 * x 0 2 * x 1 1 * x 1 2 * x 1 3 * x 2 0 * x 2 1 * x 2 3 * y 1 * y 2
    + 4 * x 0 0 * x 0 1 * x 0 2 * x 1 1 * x 1 2 * x 1 3 * x 2 0 * x 2 2 * x 2 3 * y 0 * y 2
    + 4 * x 0 0 * x 0 1 * x 0 3 * x 1 0 * x 1 1 * x 1 2 * x 2 1 * x 2 2 * x 2 3 * y 1 * y 2
    + 4 * x 0 0 * x 0 1 * x 0 3 * x 1 0 * x 1 2 * x 1 3 * x 2 1 * x 2 2 * x 2 3 * y 0 * y 1
    + 4 * x 0 0 * x 0 1 * x 0 3 * x 1 1 * x 1 2 * x 1 3 * x 2 0 * x 2 1 * x 2 2 * y 1 * y 2
    + 4 * x 0 0 * x 0 1 * x 0 3 * x 1 1 * x 1 2 * x 1 3 * x 2 0 * x 2 2 * x 2 3 * y 0 * y 1
    + 4 * x 0 0 * x 0 2 * x 0 3 * x 1 0 * x 1 1 * x 1 2 * x 2 1 * x 2 2 * x 2 3 * y 0 * y 2
    + 4 * x 0 0 * x 0 2 * x 0 3 * x 1 0 * x 1 1 * x 1 3 * x 2 1 * x 2 2 * x 2 3 * y 0 * y 1
    + 4 * x 0 0 * x 0 2 * x 0 3 * x 1 1 * x 1 2 * x 1 3 * x 2 0 * x 2 1 * x 2 2 * y 0 * y 2
    + 4 * x 0 0 * x 0 2 * x 0 3 * x 1 1 * x 1 2 * x 1 3 * x 2 0 * x 2 1 * x 2 3 * y 0 * y 1
    + 4 * x 0 1 * x 0 2 * x 0 3 * x 1 0 * x 1 1 * x 1 2 * x 2 0 * x 2 1 * x 2 3 * y 1 * y 2
    + 4 * x 0 1 * x 0 2 * x 0 3 * x 1 0 * x 1 1 * x 1 2 * x 2 0 * x 2 2 * x 2 3 * y 0 * y 2
    + 4 * x 0 1 * x 0 2 * x 0 3 * x 1 0 * x 1 1 * x 1 3 * x 2 0 * x 2 1 * x 2 2 * y 1 * y 2
    + 4 * x 0 1 * x 0 2 * x 0 3 * x 1 0 * x 1 1 * x 1 3 * x 2 0 * x 2 2 * x 2 3 * y 0 * y 1
    + 4 * x 0 1 * x 0 2 * x 0 3 * x 1 0 * x 1 2 * x 1 3 * x 2 0 * x 2 1 * x 2 2 * y 0 * y 2
    + 4 * x 0 1 * x 0 2 * x 0 3 * x 1 0 * x 1 2 * x 1 3 * x 2 0 * x 2 1 * x 2 3 * y 0 * y 1

lemma E3cube_eq (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ) : E3cube x y = Cx x y := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17⟩ := perm_val
  unfold E3cube
  simp only [sum_perm, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = 3 from rfl]
  unfold Cx; ring

/-- The 18 squares. -/
noncomputable def Sx (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ) : ℝ :=
    x 0 1 * x 1 1 * x 2 2 * AA x y ![.inl 1, .inl 1, .inl 2] ^ 2 
    + x 0 1 * x 1 1 * x 2 3 * AA x y ![.inl 1, .inl 1, .inl 3] ^ 2 
    + x 0 1 * x 1 2 * x 2 1 * AA x y ![.inl 1, .inl 2, .inl 1] ^ 2 
    + x 0 1 * x 1 2 * x 2 2 * AA x y ![.inl 1, .inl 2, .inl 2] ^ 2 
    + x 0 1 * x 1 3 * x 2 1 * AA x y ![.inl 1, .inl 3, .inl 1] ^ 2 
    + x 0 1 * x 1 3 * x 2 3 * AA x y ![.inl 1, .inl 3, .inl 3] ^ 2 
    + x 0 2 * x 1 1 * x 2 1 * AA x y ![.inl 2, .inl 1, .inl 1] ^ 2 
    + x 0 2 * x 1 1 * x 2 2 * AA x y ![.inl 2, .inl 1, .inl 2] ^ 2 
    + x 0 2 * x 1 2 * x 2 1 * AA x y ![.inl 2, .inl 2, .inl 1] ^ 2 
    + x 0 2 * x 1 2 * x 2 3 * AA x y ![.inl 2, .inl 2, .inl 3] ^ 2 
    + x 0 2 * x 1 3 * x 2 2 * AA x y ![.inl 2, .inl 3, .inl 2] ^ 2 
    + x 0 2 * x 1 3 * x 2 3 * AA x y ![.inl 2, .inl 3, .inl 3] ^ 2 
    + x 0 3 * x 1 1 * x 2 1 * AA x y ![.inl 3, .inl 1, .inl 1] ^ 2 
    + x 0 3 * x 1 1 * x 2 3 * AA x y ![.inl 3, .inl 1, .inl 3] ^ 2 
    + x 0 3 * x 1 2 * x 2 2 * AA x y ![.inl 3, .inl 2, .inl 2] ^ 2 
    + x 0 3 * x 1 2 * x 2 3 * AA x y ![.inl 3, .inl 2, .inl 3] ^ 2 
    + x 0 3 * x 1 3 * x 2 1 * AA x y ![.inl 3, .inl 3, .inl 1] ^ 2 
    + x 0 3 * x 1 3 * x 2 2 * AA x y ![.inl 3, .inl 3, .inl 2] ^ 2

lemma sum_Ix_ge (f : Ix → ℝ) (hf : ∀ s, 0 ≤ f s) : f (.inl 1) + f (.inl 2) + f (.inl 3) ≤ ∑ s, f s := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_four]
  have h1 : 0 ≤ ∑ p : Fin 4 × Fin 4, f (.inr p) := sum_nonneg fun p _ => hf _
  linarith [hf (.inl 0)]

lemma co_nonneg {x : Fin 4 → ℝ} (h : ∀ i, 0 ≤ x i) (s : Ix) : 0 ≤ co x s := by
  rcases s with i | ⟨i, j⟩
  · exact h i
  · simp only [co]; split_ifs
    · exact mul_nonneg (h i) (h j)
    · exact le_rfl

lemma E3det_ge (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ) (hx : ∀ u i, 0 ≤ x u i) (hy : ∀ i, 0 ≤ y i) :
    Sx x y ≤ E3det x y := by
  set F : Ix → Ix → Ix → ℝ := fun s0 s1 s2 => co (x 0) s0 * co (x 1) s1 * co (x 2) s2 *
    ((if isMatch ![s0, s1, s2] then 0 else (∑ j, y j * amp3 x ![s0, s1, s2] j) ^ 2)
      + ∑ j, y j * amp3 x ![s0, s1, s2] j ^ 2) with hF
  have hs : ∀ s0 s1 s2, 0 ≤ ∑ j, y j * amp3 x ![s0, s1, s2] j ^ 2 := fun s0 s1 s2 =>
    sum_nonneg fun j _ => mul_nonneg (hy j) (sq_nonneg _)
  have h0 : ∀ s0 s1 s2, 0 ≤ co (x 0) s0 * co (x 1) s1 * co (x 2) s2 := fun s0 s1 s2 =>
    mul_nonneg (mul_nonneg (co_nonneg (hx 0) s0) (co_nonneg (hx 1) s1)) (co_nonneg (hx 2) s2)
  have F0 : ∀ s0 s1 s2, 0 ≤ F s0 s1 s2 := fun s0 s1 s2 => by
    refine mul_nonneg (h0 _ _ _) (add_nonneg ?_ (hs _ _ _))
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have F1 : ∀ s0 s1 s2, isMatch ![s0, s1, s2] = false →
      co (x 0) s0 * co (x 1) s1 * co (x 2) s2 * AA x y ![s0, s1, s2] ^ 2 ≤ F s0 s1 s2 := fun s0 s1 s2 h => by
    refine mul_le_mul_of_nonneg_left ?_ (h0 _ _ _)
    rw [h]; simp only [Bool.false_eq_true, ite_false]
    have := hs s0 s1 s2
    unfold AA; linarith
  have e : E3det x y = ∑ s0, ∑ s1, ∑ s2, F s0 s1 s2 := rfl
  have G2 : ∀ s0 s1, F s0 s1 (.inl 1) + F s0 s1 (.inl 2) + F s0 s1 (.inl 3) ≤ ∑ s2, F s0 s1 s2 := fun s0 s1 =>
    sum_Ix_ge _ (F0 s0 s1)
  have G1 : ∀ s0, (∑ s2, F s0 (.inl 1) s2) + (∑ s2, F s0 (.inl 2) s2) + (∑ s2, F s0 (.inl 3) s2) ≤ ∑ s1, ∑ s2, F s0 s1 s2 :=
    fun s0 => sum_Ix_ge (fun s1 => ∑ s2, F s0 s1 s2) fun s1 => sum_nonneg fun s2 _ => F0 s0 s1 s2
  have G0 : (∑ s1, ∑ s2, F (.inl 1) s1 s2) + (∑ s1, ∑ s2, F (.inl 2) s1 s2) + (∑ s1, ∑ s2, F (.inl 3) s1 s2)
      ≤ ∑ s0, ∑ s1, ∑ s2, F s0 s1 s2 :=
    sum_Ix_ge (fun s0 => ∑ s1, ∑ s2, F s0 s1 s2) fun s0 => sum_nonneg fun s1 _ => sum_nonneg fun s2 _ => F0 s0 s1 s2
  have H : ∀ i j k : Fin 4, isMatch ![.inl i, .inl j, .inl k] = false →
      x 0 i * x 1 j * x 2 k * AA x y ![.inl i, .inl j, .inl k] ^ 2 ≤ F (.inl i) (.inl j) (.inl k) := fun i j k h => F1 _ _ _ h
  rw [e]; unfold Sx
  have a0 := H 1 1 2 rfl
  have a1 := H 1 1 3 rfl
  have a2 := H 1 2 1 rfl
  have a3 := H 1 2 2 rfl
  have a4 := H 1 3 1 rfl
  have a5 := H 1 3 3 rfl
  have a6 := H 2 1 1 rfl
  have a7 := H 2 1 2 rfl
  have a8 := H 2 2 1 rfl
  have a9 := H 2 2 3 rfl
  have a10 := H 2 3 2 rfl
  have a11 := H 2 3 3 rfl
  have a12 := H 3 1 1 rfl
  have a13 := H 3 1 3 rfl
  have a14 := H 3 2 2 rfl
  have a15 := H 3 2 3 rfl
  have a16 := H 3 3 1 rfl
  have a17 := H 3 3 2 rfl
  have b0 := F0 (.inl 1) (.inl 1) (.inl 1)
  have b1 := F0 (.inl 1) (.inl 2) (.inl 3)
  have b2 := F0 (.inl 1) (.inl 3) (.inl 2)
  have b3 := F0 (.inl 2) (.inl 1) (.inl 3)
  have b4 := F0 (.inl 2) (.inl 2) (.inl 2)
  have b5 := F0 (.inl 2) (.inl 3) (.inl 1)
  have b6 := F0 (.inl 3) (.inl 1) (.inl 2)
  have b7 := F0 (.inl 3) (.inl 2) (.inl 1)
  have b8 := F0 (.inl 3) (.inl 3) (.inl 3)
  have c1 := G1 (.inl 1)
  have d11 := G2 (.inl 1) (.inl 1)
  have d12 := G2 (.inl 1) (.inl 2)
  have d13 := G2 (.inl 1) (.inl 3)
  have c2 := G1 (.inl 2)
  have d21 := G2 (.inl 2) (.inl 1)
  have d22 := G2 (.inl 2) (.inl 2)
  have d23 := G2 (.inl 2) (.inl 3)
  have c3 := G1 (.inl 3)
  have d31 := G2 (.inl 3) (.inl 1)
  have d32 := G2 (.inl 3) (.inl 2)
  have d33 := G2 (.inl 3) (.inl 3)
  clear_value F
  linarith

end CoverFour
