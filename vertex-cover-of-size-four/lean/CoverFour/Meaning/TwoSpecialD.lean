import CoverFour.Meaning.FiniteChecks

/-! The check F2 of `FiniteChecks.lean` for some of the ten edge sets at the first special vertex. -/

set_option maxRecDepth 100000
namespace CoverFour.Automaton
theorem ckF2_7 : chF2 7 = true := by decide +kernel
theorem ckF2_8 : chF2 8 = true := by decide +kernel
theorem ckF2_9 : chF2 9 = true := by decide +kernel
end CoverFour.Automaton
