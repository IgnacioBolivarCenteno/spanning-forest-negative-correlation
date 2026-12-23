import CoverFour.PathIdentities.SecondPart01
import CoverFour.PathIdentities.SecondPart02
import CoverFour.PathIdentities.SecondPart03
import CoverFour.PathIdentities.SecondPart04
import CoverFour.PathIdentities.SecondPart05
import CoverFour.PathIdentities.SecondPart06
import CoverFour.PathIdentities.SecondPart07
import CoverFour.PathIdentities.SecondPart08
import CoverFour.PathIdentities.SecondPart09
import CoverFour.PathIdentities.SecondPart10
import CoverFour.PathIdentities.SecondPart11
import CoverFour.PathIdentities.SecondPart12
import CoverFour.Automaton.Soundness

/-!
# The certificate for (I2): the functional of every list vanishes on the start pair
-/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton

theorem nilZ : chkD blN ruZ pvZ 40 tmZ = true := by decide +kernel
theorem goodZ : Good blZ ruZ pvZ 40 824 where
  blk := by decide +kernel
  len := by decide +kernel
  idx := by decide +kernel
  bnd := by decide +kernel
  start := by decide +kernel
theorem goodNZ : blN.all (·.all okB) = true := by decide +kernel

theorem ckZ : ∀ i < 35, chk blZ ruZ pvZ 40 (24 * i) 24 = true := by
  intro i hi
  interval_cases i
  · exact ckZ0
  · exact ckZ1
  · exact ckZ2
  · exact ckZ3
  · exact ckZ4
  · exact ckZ5
  · exact ckZ6
  · exact ckZ7
  · exact ckZ8
  · exact ckZ9
  · exact ckZ10
  · exact ckZ11
  · exact ckZ12
  · exact ckZ13
  · exact ckZ14
  · exact ckZ15
  · exact ckZ16
  · exact ckZ17
  · exact ckZ18
  · exact ckZ19
  · exact ckZ20
  · exact ckZ21
  · exact ckZ22
  · exact ckZ23
  · exact ckZ24
  · exact ckZ25
  · exact ckZ26
  · exact ckZ27
  · exact ckZ28
  · exact ckZ29
  · exact ckZ30
  · exact ckZ31
  · exact ckZ32
  · exact ckZ33
  · exact ckZ34

theorem tmZ_le (L a c : ℕ) : (((tmZ.getD L []).getD a []).getD c Num.z).v.natAbs ≤ 2 := by
  have h : ∀ M ∈ tmZ, ∀ r ∈ M, ∀ u ∈ r, u.v.natAbs ≤ 2 := by simp [tmZ, Num.v]
  rcases getD_mem_or ((tmZ.getD L []).getD a []) c Num.z with h1 | h1
  · rcases getD_mem_or (tmZ.getD L []) a [] with h2 | h2
    · rcases getD_mem_or tmZ L [] with h3 | h3
      · exact h _ h3 _ h2 _ h1
      · rw [h3] at h2; simp at h2
    · rw [h2] at h1; simp at h1
  · rw [h1]; simp

/-- For every commutative ring, all `y` and every list of outside vertices (weights in places 0 to 3, mass in place 4). -/
theorem certZ {R : Type*} [CommRing R] (y : Fin 3 → R) (l : List (Fin 5 → R)) : run blZ (ini tmZ y) l 0 0 0 = 0 :=
  cert_sound (g := 24) (m := 35) goodZ goodNZ tmZ_le (by decide +kernel) nilZ (by norm_num) ckZ y l

end CoverFour.Automaton
