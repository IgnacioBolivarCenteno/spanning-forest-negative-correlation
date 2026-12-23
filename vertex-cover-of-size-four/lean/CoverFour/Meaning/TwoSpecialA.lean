import CoverFour.Meaning.FiniteChecks

/-! The check F2 of `FiniteChecks.lean` for some of the ten edge sets at the first special vertex. -/

set_option maxRecDepth 100000
namespace CoverFour.Automaton
theorem ckF2_0 : chF2 0 = true := by decide +kernel
theorem ckF2_1 : chF2 1 = true := by decide +kernel
end CoverFour.Automaton
