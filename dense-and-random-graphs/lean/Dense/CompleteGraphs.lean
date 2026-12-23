import Dense.Statements

/-!
# The hypotheses of `DenseStrict` can be met

Complete graphs of any size are simple and have minimum degree at least `(1/2 + 1/4) n`.
-/

open ForestCorrelations Finset
open scoped Classical

namespace Dense

/-- The complete graph. -/
def K (n : ℕ) : Network (Fin n) {q : Fin n × Fin n // q.1 < q.2} := ⟨fun e => e.1.1, fun e => e.1.2, fun e => ne_of_lt e.2⟩

theorem K_simple (n : ℕ) : Simple (K n) := by
  rintro ⟨⟨a, b⟩, h⟩ ⟨⟨c, d⟩, h'⟩ hl
  rcases hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · change a = c at h1; change b = d at h2; subst h1 h2; rfl
  · change a = d at h1; change b = c at h2; subst h1 h2; exact absurd h (lt_asymm h')

theorem K_deg (n : ℕ) (hn : 4 ≤ n) (x : Fin n) : (1 / 2 + 1 / 4 : ℝ) * Fintype.card (Fin n) ≤ deg (K n) x := by
  have h1 : (univ.erase x).card ≤ deg (K n) x := by
    unfold deg
    refine Finset.card_le_card_of_injOn (fun y => if h : x < y then ⟨(x, y), h⟩ else if h' : y < x then ⟨(y, x), h'⟩ else ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩) ?_ ?_
    · intro y hy
      have hy : y ≠ x := by simpa using hy
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      rcases lt_or_gt_of_ne hy with h | h
      · right; simp [h, not_lt.2 h.le, K]
      · left; simp [h, K]
    · intro y hy z hz hyz
      have hy : y ≠ x := by simpa using hy
      have hz : z ≠ x := by simpa using hz
      rcases lt_or_gt_of_ne hy with h | h <;> rcases lt_or_gt_of_ne hz with h' | h' <;>
        simp [h, h', not_lt.2 h.le, not_lt.2 h'.le] at hyz
      · exact hyz
      · exact absurd hyz.1 hy
      · exact absurd hyz.1.symm hz
      · exact hyz
  rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
  have h2 : (n : ℝ) - 1 ≤ deg (K n) x := by
    have : n ≤ deg (K n) x + 1 := by omega
    have : (n : ℝ) ≤ deg (K n) x + 1 := by exact_mod_cast this
    linarith
  have h3 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Fintype.card_fin]; linarith

end Dense
