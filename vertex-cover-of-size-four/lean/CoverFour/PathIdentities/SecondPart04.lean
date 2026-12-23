import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.SecondData

/-! Kernel check of the certificate for (I2): groups 9 to 11, 24 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckZ9 : chk blZ ruZ pvZ 40 (24 * 9) 24 = true := by decide +kernel
theorem ckZ10 : chk blZ ruZ pvZ 40 (24 * 10) 24 = true := by decide +kernel
theorem ckZ11 : chk blZ ruZ pvZ 40 (24 * 11) 24 = true := by decide +kernel
end CoverFour.Automaton
