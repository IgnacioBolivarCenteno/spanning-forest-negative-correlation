import CoverFour.Meaning.TwoSpecialA
import CoverFour.Meaning.TwoSpecialB
import CoverFour.Meaning.TwoSpecialC
import CoverFour.Meaning.TwoSpecialD

/-!
# Two special vertices, empty list: the ten kernel checks together
-/

open Finset

namespace CoverFour.Automaton
open En Formulas

section
variable {R : Type*} [CommRing R]

theorem ckF2 : ∀ k < 10, chF2 k = true := by
  intro k hk
  interval_cases k
  exacts [ckF2_0, ckF2_1, ckF2_2, ckF2_3, ckF2_4, ckF2_5, ckF2_6, ckF2_7, ckF2_8, ckF2_9]
theorem F2 (y : Fin 3 → R) (x v : Fin 5 → R) {k k' a : ℕ} (hk : k < 10) (hk' : k' < 10) (ha : a < 52) (j : Fin 3) :
    sum1 x (sp0.getD k []) a (fun c => sum1 v (sp1.getD k' []) c fun d => gy 2 y d j) =
      lin (w4 x) (ix k) fun p q => lin (w4 v) (ix k') fun p' q' => am2 (y + xz (w4 x) + xz (w4 v)) j p q p' q' (lab a) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (ckF2 k hk) k'
    (List.mem_range.mpr hk')) a (List.mem_range.mpr ha)) j (List.mem_range.mpr j.isLt)
  have h2 := ev_eq (fun c d e => mon x c * (mon v d * mon (yv y) e)) h
  rw [ev_cmp3, F2L, ev_map] at h2
  rw [lin_eq x hk]
  refine h2.trans (congrArg List.sum (List.map_congr_left fun r hr => ?_))
  rw [ev_map, lin_eq v hk', ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun r' hr' => ?_)
  rw [ev_ex2 y x v hk hk' hr hr' _ (in8_L2 _ _ _ _ _ _), am2_eq _ ha]

end
end CoverFour.Automaton
