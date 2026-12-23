import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.SecondData

/-! Kernel check of the certificate for (I2): groups 6 to 8, 24 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckZ6 : chk blZ ruZ pvZ 40 (24 * 6) 24 = true := by decide +kernel
theorem ckZ7 : chk blZ ruZ pvZ 40 (24 * 7) 24 = true := by decide +kernel
theorem ckZ8 : chk blZ ruZ pvZ 40 (24 * 8) 24 = true := by decide +kernel
end CoverFour.Automaton
