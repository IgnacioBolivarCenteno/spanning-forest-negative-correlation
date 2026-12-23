import CoverFour.PathIdentities.FirstPart1
import CoverFour.PathIdentities.FirstPart2
import CoverFour.PathIdentities.FirstPart3
import CoverFour.PathIdentities.FirstPart4
import CoverFour.PathIdentities.FirstPart5
import CoverFour.PathIdentities.FirstPart6
import CoverFour.PathIdentities.FirstPart7
import CoverFour.PathIdentities.FirstPart8
import CoverFour.Automaton.Soundness

/-!
# The certificate for (I1): the functional of every list vanishes on the start pair
-/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton

theorem nilR : chkD blN ruR pvR 32 tmR = true := by decide +kernel
theorem goodR : Good blR ruR pvR 32 256 where
  blk := by decide +kernel
  len := by decide +kernel
  idx := by decide +kernel
  bnd := by decide +kernel
  start := by decide +kernel
theorem goodNR : blN.all (·.all okB) = true := by decide +kernel

theorem ckR : ∀ i < 16, chk blR ruR pvR 32 (16 * i) 16 = true := by
  intro i hi
  interval_cases i
  · exact ckR0
  · exact ckR1
  · exact ckR2
  · exact ckR3
  · exact ckR4
  · exact ckR5
  · exact ckR6
  · exact ckR7
  · exact ckR8
  · exact ckR9
  · exact ckR10
  · exact ckR11
  · exact ckR12
  · exact ckR13
  · exact ckR14
  · exact ckR15

theorem tmR_le (L a c : ℕ) : (((tmR.getD L []).getD a []).getD c Num.z).v.natAbs ≤ 2 := by
  have h : ∀ M ∈ tmR, ∀ r ∈ M, ∀ u ∈ r, u.v.natAbs ≤ 2 := by simp [tmR, Num.v]
  rcases getD_mem_or ((tmR.getD L []).getD a []) c Num.z with h1 | h1
  · rcases getD_mem_or (tmR.getD L []) a [] with h2 | h2
    · rcases getD_mem_or tmR L [] with h3 | h3
      · exact h _ h3 _ h2 _ h1
      · rw [h3] at h2; simp at h2
    · rw [h2] at h1; simp at h1
  · rw [h1]; simp

/-- For every commutative ring, all `y` and every list of outside vertices (weights in places 0 to 3, mass in place 4). -/
theorem certR {R : Type*} [CommRing R] (y : Fin 3 → R) (l : List (Fin 5 → R)) : run blR (ini tmR y) l 0 0 0 = 0 :=
  cert_sound (g := 16) (m := 16) goodR goodNR tmR_le (by decide +kernel) nilR (by norm_num) ckR y l

end CoverFour.Automaton
