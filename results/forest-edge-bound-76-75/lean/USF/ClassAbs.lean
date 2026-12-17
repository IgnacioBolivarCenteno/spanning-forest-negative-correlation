import Mathlib
import USF.Norm7675
import USF.Prop41

/-!
# The 76/75 bound for abstract class weights

`W` and `W'` are class weights on the terminals in the two orders `(a, b, c, d)` and
`(c, d, a, b)`, so that `W' S = W (pi6 '' S)` (`pi6` exchanges the pairs `ab` and `cd`, and `ad`
and `bc`). From the Rayleigh inequality for both (`RayAll`), the inequality (1) in both
orientations and the pairing inequality, the certificate `const_7675` gives
`nW uW ≤ (76/75) AW BW`. No graph appears in this file.
-/

open Finset Function

namespace USF

/-- Exchange of `e = ab` and `f = cd` on the pair indices (`ab, cd, ac, ad, bc, bd`). -/
def pi6 : Fin 6 → Fin 6 := ![1, 0, 2, 4, 3, 5]

theorem i_full : (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅))))) : Finset (Fin 6)).image pi6
    = insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅))))) := by decide
theorem i_024 : (insert 0 (insert 2 (insert 4 ∅)) : Finset (Fin 6)).image pi6 = insert 1 (insert 2 (insert 3 ∅)) := by decide
theorem i_035 : (insert 0 (insert 3 (insert 5 ∅)) : Finset (Fin 6)).image pi6 = insert 1 (insert 4 (insert 5 ∅)) := by decide
theorem i_123 : (insert 1 (insert 2 (insert 3 ∅)) : Finset (Fin 6)).image pi6 = insert 0 (insert 2 (insert 4 ∅)) := by decide
theorem i_145 : (insert 1 (insert 4 (insert 5 ∅)) : Finset (Fin 6)).image pi6 = insert 0 (insert 3 (insert 5 ∅)) := by decide
theorem i_01 : (insert 0 (insert 1 ∅) : Finset (Fin 6)).image pi6 = insert 0 (insert 1 ∅) := by decide
theorem i_25 : (insert 2 (insert 5 ∅) : Finset (Fin 6)).image pi6 = insert 2 (insert 5 ∅) := by decide
theorem i_34 : (insert 3 (insert 4 ∅) : Finset (Fin 6)).image pi6 = insert 3 (insert 4 ∅) := by decide
theorem i_0 : (insert 0 ∅ : Finset (Fin 6)).image pi6 = insert 1 ∅ := by decide
theorem i_1 : (insert 1 ∅ : Finset (Fin 6)).image pi6 = insert 0 ∅ := by decide
theorem i_2 : (insert 2 ∅ : Finset (Fin 6)).image pi6 = insert 2 ∅ := by decide
theorem i_3 : (insert 3 ∅ : Finset (Fin 6)).image pi6 = insert 4 ∅ := by decide
theorem i_4 : (insert 4 ∅ : Finset (Fin 6)).image pi6 = insert 3 ∅ := by decide
theorem i_5 : (insert 5 ∅ : Finset (Fin 6)).image pi6 = insert 5 ∅ := by decide
theorem i_e : (∅ : Finset (Fin 6)).image pi6 = ∅ := by decide

/-- (4) at `v = 0`, by continuity from `v > 0`. -/
theorem ineq4_closed (W : Finset (Fin 6) → ℝ)
    (hpos : ∀ v : ℝ, 0 < v → g4 W v * V4 W v ≤ H4 W v * K4 W v) :
    ∀ v : ℝ, 0 ≤ v → g4 W v * V4 W v ≤ H4 W v * K4 W v := by
  intro v hv
  rcases hv.lt_or_eq with h | h
  · exact hpos v h
  subst h
  have hc : Continuous fun v => H4 W v * K4 W v - g4 W v * V4 W v := by
    unfold H4 K4 g4 V4; fun_prop
  have ht : Filter.Tendsto (fun v => H4 W v * K4 W v - g4 W v * V4 W v)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (H4 W 0 * K4 W 0 - g4 W 0 * V4 W 0)) :=
    (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have h0 := ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun v hv =>
    sub_nonneg.2 (hpos v hv))
  linarith

/-- **The 76/75 bound in class weights.** -/
theorem class_7675_abs (W W' : Finset (Fin 6) → ℝ) (hW' : ∀ S, W' S = W (S.image pi6))
    (hRay : RayAll W) (hRay' : RayAll W') (hD : 0 < W ∅) (hnn : ∀ S, 0 ≤ W S)
    (h1B : uW W * W (insert 0 ∅) + (W ∅ + (W (insert 2 ∅) + W (insert 3 ∅))) *
        (W ∅ + (W (insert 4 ∅) + W (insert 5 ∅))) ≤ BW W * W ∅)
    (h1A : uW W * W (insert 1 ∅) + (W ∅ + (W (insert 2 ∅) + W (insert 4 ∅))) *
        (W ∅ + (W (insert 3 ∅) + W (insert 5 ∅))) ≤ AW W * W ∅)
    (hP : W (insert 0 (insert 1 ∅)) * W ∅ ≤ W (insert 0 ∅) * W (insert 1 ∅)) :
    nW W * uW W ≤ 76 / 75 * AW W * BW W := by
  refine norm_7675 W W' hD hnn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h1B h1A
    (fun m α hm => ineq3 W hRay m α hm) (fun m α hm => ineq3 W' hRay' m α hm)
    (fun v hv _ => ineq4_closed W (fun v hv => ineq4 W hRay v hv) v hv) hP
    (prop41 W hRay hD hnn h1B)
  all_goals
    simp only [nW, AW, BW, uW, hW', i_full, i_024, i_035, i_123, i_145, i_01, i_25, i_34, i_0, i_1,
      i_2, i_3, i_4, i_5, i_e]
  all_goals ring

end USF

#print axioms USF.class_7675_abs
