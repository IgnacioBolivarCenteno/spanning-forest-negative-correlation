import CoverFour.Meaning.FiniteChecks

/-! The check F2 of `FiniteChecks.lean` for some of the ten edge sets at the first special vertex. -/

set_option maxRecDepth 100000
namespace CoverFour.Automaton
theorem ckF2_4 : chF2 4 = true := by decide +kernel
theorem ckF2_5 : chF2 5 = true := by decide +kernel
theorem ckF2_6 : chF2 6 = true := by decide +kernel
end CoverFour.Automaton
