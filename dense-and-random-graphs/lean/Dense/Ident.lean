import Dense.Rho
import Dense.Gap

/-!
# The exact decomposition of the correlation gap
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

theorem reidx {a b : V} (hab : a ≠ b) (ψ : Finset V → Finset V → ℝ) :
    ∑ S : Finset V, (if a ∈ S ∧ b ∈ S then ψ ((S.erase a).erase b) S else 0) =
      ∑ S : Finset V, if Disjoint S {a, b} then ψ S (S ∪ {a, b}) else 0 := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun S => (S.erase a).erase b) (fun S => S ∪ {a, b}) ?_ ?_ ?_ ?_ ?_
  · intro S _
    simp only [mem_filter, mem_univ, true_and]
    rw [Finset.disjoint_left]; intro x hx; simp only [mem_erase] at hx; simp [hx.1, hx.2.1]
  · intro S _; simp
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    ext x; simp only [mem_union, mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro (h | rfl | rfl); exacts [h.2.2, hS.1, hS.2]
    · intro h; by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp [h1, h2, h]
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    have h1 : a ∉ S := fun h => Finset.disjoint_left.1 hS h (by simp)
    have h2 : b ∉ S := fun h => Finset.disjoint_left.1 hS h (by simp)
    ext x; simp only [mem_union, mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h3, h4, h5⟩; tauto
    · intro h; refine ⟨?_, ?_, Or.inl h⟩ <;> rintro rfl <;> contradiction
  · intro S hS
    simp only [mem_filter, mem_univ, true_and] at hS
    have : (S.erase a).erase b ∪ {a, b} = S := by
      ext x; simp only [mem_union, mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro (h | rfl | rfl); exacts [h.2.2, hS.1, hS.2]
      · intro h; by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp [h1, h2, h]
    rw [this]

variable (L : List (Ed V)) (p : V → ℝ) (A : Matrix (V ⊕ Fin 2) (V ⊕ Fin 2) ℝ)

/-- The sum with one marked edge. -/
noncomputable def Wm (ρ : Fin 2) (Q Y X : Finset V) : ℝ :=
  ∑ S : Finset V, if Disjoint S X then co 2 p L (S ∪ Q) * pm A ((S ∪ Y).disjSum {ρ}) else 0

variable {A} (hA : ∀ x y, A x y = A y x)
include hA

theorem expand_mark (ρ : Fin 2) (T : Finset V) :
    pm A (T.disjSum {ρ}) = A (.inr ρ) (.inr ρ) * dd A T - ∑ j ∈ T, A (.inr ρ) (.inl j) ^ 2 * dd A (T.erase j) + Rst A (.inr ρ) (T.disjSum ∅) := by
  have h1 : T.disjSum {ρ} = insert (.inr ρ) (T.disjSum ∅) := by ext x; rcases x with x | x <;> simp
  rw [h1, expand_one A (by simp), Finset.sum_disjSum, Finset.sum_empty, add_zero]
  congr 2
  apply Finset.sum_congr rfl; intro j _
  rw [← ds_erase, hA (.inl j), sq]; rfl

theorem expand_mark2 (T : Finset V) :
    pm A (T.disjSum {0, 1}) = A (.inr 0) (.inr 0) * pm A (T.disjSum {1}) - A (.inr 0) (.inr 1) ^ 2 * dd A T -
      ∑ j ∈ T, A (.inr 0) (.inl j) ^ 2 * pm A ((T.erase j).disjSum {1}) + A (.inr 1) (.inr 1) * Rst A (.inr 0) (T.disjSum ∅) +
      Rs2 A (.inr 0) (.inr 1) (T.disjSum ∅) := by
  have h1 : T.disjSum ({0, 1} : Finset (Fin 2)) = insert (.inr 0) (T.disjSum {1}) := by ext x; rcases x with x | x <;> simp
  have h2 : T.disjSum ({1} : Finset (Fin 2)) = insert (.inr 1) (T.disjSum ∅) := by ext x; rcases x with x | x <;> simp
  have h3 := expand_two A (U := T.disjSum ∅) (x := .inr 0) (y := .inr 1) (by simp) (by simp) (by simp)
  rw [h1, expand_one A (by simp), Finset.sum_disjSum, Finset.sum_singleton]
  have h4 : ∀ j ∈ T, A (.inr 0) (.inl j) * A (.inl j) (.inr 0) * pm A ((T.disjSum {1}).erase (.inl j)) =
      A (.inr 0) (.inl j) ^ 2 * pm A ((T.erase j).disjSum {1}) := fun j _ => by rw [← ds_erase, hA (.inl j), sq]
  have h5 : (T.disjSum ({1} : Finset (Fin 2))).erase (.inr 1) = T.disjSum ∅ := by ext x; rcases x with x | x <;> simp
  rw [Finset.sum_congr rfl h4, h5, hA (.inr 1) (.inr 0), ← h2] at *
  rw [h3]; unfold dd; ring

/-- The marked sum in terms of the vertex sums. -/
theorem Wm_eq (ρ : Fin 2) {Q Y X : Finset V} (hY : Y ⊆ X) :
    Wm L p A ρ Q Y X = A (.inr ρ) (.inr ρ) * G L p A 2 Q Y X - ∑ j ∈ Y, A (.inr ρ) (.inl j) ^ 2 * G L p A 2 Q (Y.erase j) X -
      ∑ j ∈ Xᶜ, A (.inr ρ) (.inl j) ^ 2 * G L p A 2 (insert j Q) Y (insert j X) + rr L p A ρ Q Y X := by
  have h1 : ∑ j ∈ Xᶜ, A (.inr ρ) (.inl j) ^ 2 * G L p A 2 (insert j Q) Y (insert j X) =
      ∑ S : Finset V, (if Disjoint S X then ∑ j ∈ S, A (.inr ρ) (.inl j) ^ 2 * (co 2 p L (S.erase j ∪ insert j Q) * dd A (S.erase j ∪ Y)) else 0) := by
    rw [sum_point (fun j S => A (.inr ρ) (.inl j) ^ 2 * (co 2 p L (S ∪ insert j Q) * dd A (S ∪ Y))) X]
    apply Finset.sum_congr rfl; intro j _
    rw [G, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  have h2 : ∑ j ∈ Y, A (.inr ρ) (.inl j) ^ 2 * G L p A 2 Q (Y.erase j) X =
      ∑ S : Finset V, (if Disjoint S X then ∑ j ∈ Y, A (.inr ρ) (.inl j) ^ 2 * (co 2 p L (S ∪ Q) * dd A (S ∪ Y.erase j)) else 0) := by
    simp only [G, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro S _
    split_ifs <;> simp
  rw [h1, h2, Wm, G, rr, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro S _
  split_ifs with h
  · have hSY : Disjoint S Y := h.mono_right hY
    rw [expand_mark hA, Finset.sum_union hSY]
    have a1 : ∑ j ∈ S, A (.inr ρ) (.inl j) ^ 2 * (co 2 p L (S.erase j ∪ insert j Q) * dd A (S.erase j ∪ Y)) =
        co 2 p L (S ∪ Q) * ∑ j ∈ S, A (.inr ρ) (.inl j) ^ 2 * dd A ((S ∪ Y).erase j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      have : S.erase j ∪ insert j Q = S ∪ Q := by rw [Finset.union_insert, ← Finset.insert_union, Finset.insert_erase hj]
      rw [this, Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_left.1 hSY hj)]; ring
    have a2 : ∑ j ∈ Y, A (.inr ρ) (.inl j) ^ 2 * (co 2 p L (S ∪ Q) * dd A (S ∪ Y.erase j)) =
        co 2 p L (S ∪ Q) * ∑ j ∈ Y, A (.inr ρ) (.inl j) ^ 2 * dd A ((S ∪ Y).erase j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_right.1 hSY hj)]; ring
    rw [a1, a2]; ring
  · simp

/-- The sum with both marked edges. -/
theorem Wm2_eq : ∑ S : Finset V, co 2 p L S * pm A (S.disjSum {0, 1}) =
    A (.inr 0) (.inr 0) * Wm L p A 1 ∅ ∅ ∅ - A (.inr 0) (.inr 1) ^ 2 * Xi L p A 2 ∅ - ∑ j, A (.inr 0) (.inl j) ^ 2 * Wm L p A 1 {j} ∅ {j} +
      A (.inr 1) (.inr 1) * rr L p A 0 ∅ ∅ ∅ + rho L p A := by
  have h1 : ∑ j, A (.inr 0) (.inl j) ^ 2 * Wm L p A 1 {j} ∅ {j} =
      ∑ S : Finset V, ∑ j ∈ S, A (.inr 0) (.inl j) ^ 2 * (co 2 p L (S.erase j ∪ {j}) * pm A ((S.erase j).disjSum {1})) := by
    have := sum_point (fun j S => A (.inr 0) (.inl j) ^ 2 * (co 2 p L (S ∪ {j}) * pm A (S.disjSum {1}))) ∅
    simp only [Finset.disjoint_empty_right, if_true, Finset.compl_empty, insert_empty_eq] at this
    rw [this]
    apply Finset.sum_congr rfl; intro j _
    rw [Wm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  rw [h1, Wm, Xi, G, rr, rho, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro S _
  have a1 : ∑ j ∈ S, A (.inr 0) (.inl j) ^ 2 * (co 2 p L (S.erase j ∪ {j}) * pm A ((S.erase j).disjSum {1})) =
      co 2 p L S * ∑ j ∈ S, A (.inr 0) (.inl j) ^ 2 * pm A ((S.erase j).disjSum {1}) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j hj
    have : S.erase j ∪ {j} = S := by rw [Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hj]
    rw [this]; ring
  rw [a1, expand_mark2 hA]
  simp only [Finset.disjoint_empty_right, if_true, Finset.union_empty]
  ring

end

section
variable {V : Type u} [DecidableEq V] [Fintype V]
variable (p : V → ℝ) (L : List (Ed V)) (h : Matrix (Option V) (Option V) ℝ) (a b c d : V)

theorem q0_eq : q0 p L h a b c d = Xi L p (Gh h a b c d) 2 ∅ := by
  simp [q0, Xi, G, Dt, dd]

theorem qe_eq (hab : a ≠ b) : qe p L h a b c d = Wm L p (Gh h a b c d) 0 ∅ ∅ ∅ - G L p (Gh h a b c d) 2 ∅ {a, b} {a, b} := by
  rw [qe, Finset.sum_sub_distrib, reidx hab (fun T S => co 2 p L T * Dt h a b c d S ∅)]
  simp [Wm, G, Dt, dd]

theorem qf_eq (hcd : c ≠ d) : qf p L h a b c d = Wm L p (Gh h a b c d) 1 ∅ ∅ ∅ - G L p (Gh h a b c d) 2 ∅ {c, d} {c, d} := by
  rw [qf, Finset.sum_sub_distrib, reidx hcd (fun T S => co 2 p L T * Dt h a b c d S ∅)]
  simp [Wm, G, Dt, dd]

theorem qef_eq (hab : a ≠ b) (hcd : c ≠ d) (hdis : Disjoint ({c, d} : Finset V) {a, b}) : qef p L h a b c d = ∑ S : Finset V, co 2 p L S * pm (Gh h a b c d) (S.disjSum {0, 1}) -
    Wm L p (Gh h a b c d) 0 ∅ {c, d} {c, d} - Wm L p (Gh h a b c d) 1 ∅ {a, b} {a, b} + G L p (Gh h a b c d) 2 ∅ {a, b, c, d} {a, b, c, d} := by
  rw [qef, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, reidx hab (fun T S => co 2 p L T * Dt h a b c d S {1}),
    reidx hcd (fun T S => co 2 p L T * Dt h a b c d S {0}),
    reidx hab (fun T S => if c ∈ T ∧ d ∈ T then co 2 p L ((T.erase c).erase d) * Dt h a b c d S ∅ else 0)]
  have h1 : ∑ S : Finset V, (if Disjoint S {a, b} then (if c ∈ S ∧ d ∈ S then co 2 p L ((S.erase c).erase d) * Dt h a b c d (S ∪ {a, b}) ∅ else 0) else 0) =
      G L p (Gh h a b c d) 2 ∅ {a, b, c, d} {a, b, c, d} := by
    have h2 := reidx hcd (fun T S => if Disjoint S {a, b} then co 2 p L T * Dt h a b c d (S ∪ {a, b}) ∅ else 0)
    have h3 : ∀ S : Finset V, (if Disjoint S {a, b} then (if c ∈ S ∧ d ∈ S then co 2 p L ((S.erase c).erase d) * Dt h a b c d (S ∪ {a, b}) ∅ else 0) else 0) =
        (if c ∈ S ∧ d ∈ S then (if Disjoint S {a, b} then co 2 p L ((S.erase c).erase d) * Dt h a b c d (S ∪ {a, b}) ∅ else 0) else 0) := by
      intro S; split_ifs <;> rfl
    rw [Finset.sum_congr rfl fun S _ => h3 S, h2, G]
    have e0 : ({a, b, c, d} : Finset V) = {c, d} ∪ {a, b} := by ext x; simp only [mem_union, mem_insert, mem_singleton]; tauto
    apply Finset.sum_congr rfl; intro S _
    have e1 : Disjoint S ({a, b, c, d} : Finset V) ↔ Disjoint S {c, d} ∧ Disjoint (S ∪ {c, d}) {a, b} := by
      rw [e0, Finset.disjoint_union_right, Finset.disjoint_union_left]; tauto
    have e2 : S ∪ {c, d} ∪ {a, b} = S ∪ ({a, b, c, d} : Finset V) := by rw [e0, Finset.union_assoc]
    rw [e2, Finset.union_empty]
    by_cases h4 : Disjoint S {c, d} <;> by_cases h5 : Disjoint (S ∪ {c, d}) {a, b} <;> simp only [e1, h4, h5, if_true, if_false, and_self, and_true, and_false, false_and] <;> rfl
  rw [h1]
  simp [Wm, G, Dt, dd]

end
end Dense
