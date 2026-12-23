import CoverFour.Meaning.FiniteChecks

/-! The check F2 of `FiniteChecks.lean` for some of the ten edge sets at the first special vertex. -/

set_option maxRecDepth 100000
namespace CoverFour.Automaton
theorem ckF2_2 : chF2 2 = true := by decide +kernel
theorem ckF2_3 : chF2 3 = true := by decide +kernel
end CoverFour.Automaton
