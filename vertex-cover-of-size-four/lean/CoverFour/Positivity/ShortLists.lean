import CoverFour.Statements

/-!
# Amplitudes with three special vertices as short lists

For three edge sets `{uz}, {u'z}, {u''z'}` the amplitude `am3` is not zero for six ways to complete the path only.
-/

open Finset

namespace CoverFour

/-- An entry: coefficient, last cover vertex, and the other ends at the three special vertices. -/
abbrev En := ℤ × Fin 3 × Fin 4 × Fin 4 × Fin 4

def evT (L : List En) (j : Fin 3) (a b c : Fin 4) : ℤ := (L.map fun e => if e.2 = (j, a, b, c) then e.1 else 0).sum

/-- The amplitude at `y` for the edge sets `s`. -/
def AA (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ) (s : Fin 3 → Ix) : ℝ := ∑ j, y j * amp3 x s j

lemma am3_cast (s : Fin 3 → Ix) (j : Fin 3) (L : Fin 3 → Fin 4 × Fin 4) :
    (am3 s j L : ℝ) = ((am3 s j L : ℤ) : ℝ) := by
  simp only [am3, or3, dir3]; push_cast; rfl

lemma sum_one (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ) (e : En) :
    ∑ j, y j * ∑ a, x 0 a * ∑ b, x 1 b * ∑ c, x 2 c * ((if e.2 = (j, a, b, c) then e.1 else 0 : ℤ) : ℝ) =
      (e.1 : ℝ) * (y e.2.1 * (x 0 e.2.2.1 * (x 1 e.2.2.2.1 * x 2 e.2.2.2.2))) := by
  obtain ⟨v, j0, a0, b0, c0⟩ := e
  simp only [Prod.mk.injEq]
  rw [Finset.sum_eq_single j0, Finset.sum_eq_single a0, Finset.sum_eq_single b0, Finset.sum_eq_single c0]
  · simp; ring
  all_goals first
    | (intro z _ hz; simp [Ne.symm hz])
    | simp

lemma sum_evT (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ) (L : List En) :
    ∑ j, y j * ∑ a, x 0 a * ∑ b, x 1 b * ∑ c, x 2 c * (evT L j a b c : ℝ) =
      (L.map fun e => (e.1 : ℝ) * (y e.2.1 * (x 0 e.2.2.1 * (x 1 e.2.2.2.1 * x 2 e.2.2.2.2)))).sum := by
  induction L with
  | nil => simp [evT]
  | cons e L ih =>
    have h : ∀ j a b c, evT (e :: L) j a b c = (if e.2 = (j, a, b, c) then e.1 else 0) + evT L j a b c := by
      intros; simp [evT]
    simp only [h, List.map_cons, List.sum_cons, ← ih, Int.cast_add, mul_add, Finset.sum_add_distrib]
    rw [sum_one]

lemma AA_of_list (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ) (i i' i'' : Fin 4) (L : List En)
    (h : ∀ j a b c, am3 (R := ℤ) ![.inl i, .inl i', .inl i''] j ![(i, a), (i', b), (i'', c)] = evT L j a b c) :
    AA x y ![.inl i, .inl i', .inl i''] =
      (L.map fun e => (e.1 : ℝ) * (y e.2.1 * (x 0 e.2.2.1 * (x 1 e.2.2.2.1 * x 2 e.2.2.2.2)))).sum := by
  rw [← sum_evT]
  simp only [← h, ← am3_cast]
  rfl

end CoverFour
