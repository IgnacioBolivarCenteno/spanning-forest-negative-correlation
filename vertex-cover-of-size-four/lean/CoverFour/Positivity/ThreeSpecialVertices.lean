import CoverFour.Positivity.RemoveOneVariable
import CoverFour.Positivity.LowerBound

/-!
# The part of the kernel with three special vertices is nonnegative

It is at least the polynomial `D`.
-/

open ForestCorrelations Finset
open scoped Classical

namespace CoverFour
universe u v

/-- The sum of the 18 squares, the matchings and the cubes is the polynomial `D`. -/
lemma DD_eq_aux (x : Fin 3 → Fin 4 → ℝ) (y a b c : Fin 3 → ℝ) (p q r : ℝ)
    (h0 : x 0 0 = p) (h1 : x 1 0 = q) (h2 : x 2 0 = r) (h3 : x 0 1 = a 0) (h4 : x 0 2 = a 1) (h5 : x 0 3 = a 2) (h6 : x 1 1 = b 0) (h7 : x 1 2 = b 1) (h8 : x 1 3 = b 2) (h9 : x 2 1 = c 0) (h10 : x 2 2 = c 1) (h11 : x 2 3 = c 2) :
    Sx x y + Mx x y + Cx x y = DD p q r a b c y := by
  unfold Sx Mx Cx
  simp only [AA_112, AA_113, AA_121, AA_122, AA_131, AA_133, AA_211, AA_212, AA_221, AA_223, AA_232, AA_233, AA_311, AA_313, AA_322, AA_323, AA_331, AA_332]
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  clear h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  unfold mt DD Pf Qf
  ring

lemma DD_eq (x : Fin 3 → Fin 4 → ℝ) (y : Fin 3 → ℝ) : Sx x y + Mx x y + Cx x y =
    DD (x 0 0) (x 1 0) (x 2 0) ![x 0 1, x 0 2, x 0 3] ![x 1 1, x 1 2, x 1 3] ![x 2 1, x 2 2, x 2 3] y :=
  DD_eq_aux x y ![x 0 1, x 0 2, x 0 3] ![x 1 1, x 1 2, x 1 3] ![x 2 1, x 2 2, x 2 3] (x 0 0) (x 1 0) (x 2 0)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- Stated over a general ring: over `ℝ` the unfolding of `E3` in place is very slow. -/
lemma E3_split {R : Type*} [CommRing R] (x : Fin 3 → Fin 4 → R) (y : Fin 3 → R) :
    E3 x y = E3det x y + E3match x y + E3cube x y := rfl

lemma add_three_nonneg (e d m c s m' c' : ℝ) (h : e = d + m + c) (h1 : s ≤ d) (h2 : m = m') (h3 : c = c')
    (h0 : 0 ≤ s + m' + c') : 0 ≤ e := by
  linarith

lemma vec_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : ∀ i, 0 ≤ (![a, b, c] : Fin 3 → ℝ) i := by
  intro i; fin_cases i
  · exact ha
  · exact hb
  · exact hc

theorem E3_of_tri_pf : tri_st → E3_nonneg_st := by
  intro H x y hx hy
  have h := (DD_nonneg H (x 0 0) (x 1 0) (x 2 0) ![x 0 1, x 0 2, x 0 3] ![x 1 1, x 1 2, x 1 3] ![x 2 1, x 2 2, x 2 3] y
    (hx 0 0) (hx 1 0) (hx 2 0) (vec_nonneg (hx 0 1) (hx 0 2) (hx 0 3)) (vec_nonneg (hx 1 1) (hx 1 2) (hx 1 3))
    (vec_nonneg (hx 2 1) (hx 2 2) (hx 2 3)) hy).trans_eq (DD_eq x y).symm
  exact add_three_nonneg (E3 x y) (E3det x y) (E3match x y) (E3cube x y) (Sx x y) (Mx x y) (Cx x y) (E3_split x y)
    (E3det_ge x y hx hy) (E3match_eq x y) (E3cube_eq x y) h

end CoverFour
