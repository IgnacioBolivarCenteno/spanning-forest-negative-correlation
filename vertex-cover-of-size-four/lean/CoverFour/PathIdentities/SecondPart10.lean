import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.SecondData

/-! Kernel check of the certificate for (I2): groups 27 to 29, 24 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckZ27 : chk blZ ruZ pvZ 40 (24 * 27) 24 = true := by decide +kernel
theorem ckZ28 : chk blZ ruZ pvZ 40 (24 * 28) 24 = true := by decide +kernel
theorem ckZ29 : chk blZ ruZ pvZ 40 (24 * 29) 24 = true := by decide +kernel
end CoverFour.Automaton
