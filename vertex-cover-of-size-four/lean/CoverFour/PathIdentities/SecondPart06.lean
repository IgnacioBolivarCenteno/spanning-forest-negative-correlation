import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.SecondData

/-! Kernel check of the certificate for (I2): groups 15 to 17, 24 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckZ15 : chk blZ ruZ pvZ 40 (24 * 15) 24 = true := by decide +kernel
theorem ckZ16 : chk blZ ruZ pvZ 40 (24 * 16) 24 = true := by decide +kernel
theorem ckZ17 : chk blZ ruZ pvZ 40 (24 * 17) 24 = true := by decide +kernel
end CoverFour.Automaton
