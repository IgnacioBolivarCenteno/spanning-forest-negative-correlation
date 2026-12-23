import CoverFour.Statements
import CoverFour.PathIdentities.FirstCertificate
import CoverFour.PathIdentities.SecondCertificate

/-!
# (I1) and (I2) from the meaning of the automaton

The certificates say that the functionals vanish. `semR_st` and `semZ_st` say that their values are the defects of (I1) and (I2).
-/

open Finset

namespace CoverFour.Automaton

/-- The value of the first functional is twice the defect of (I1). -/
def semR_st : Prop := ∀ (N : ℕ) (x : Fin N → Fin 4 → ℝ) (y : Fin 3 → ℝ) (m : Fin N → ℝ),
  run blR (ini tmR y) (rest x ∅ m) 0 0 0 = 2 * (Rf (PS x y m) - Ker x y m m)
/-- The value of the second functional is the defect of (I2). -/
def semZ_st : Prop := ∀ (N : ℕ) (x : Fin N → Fin 4 → ℝ) (y : Fin 3 → ℝ) (m : Fin N → ℝ),
  run blZ (ini tmZ y) (rest x ∅ m) 0 0 0 = Zf (PS x y 0) * PS x y m 1 - Ker x y 0 m

theorem ident1_of_sem (h : semR_st) : ident1_st := fun N x y m => by
  have := h N x y m
  rw [certR] at this
  linarith
theorem ident2_of_sem (h : semZ_st) : ident2_st := fun N x y m => by
  have := h N x y m
  rw [certZ] at this
  linarith

end CoverFour.Automaton
