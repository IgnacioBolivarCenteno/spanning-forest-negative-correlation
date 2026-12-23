import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.SecondData

/-! Kernel check of the certificate for (I2): groups 21 to 23, 24 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckZ21 : chk blZ ruZ pvZ 40 (24 * 21) 24 = true := by decide +kernel
theorem ckZ22 : chk blZ ruZ pvZ 40 (24 * 22) 24 = true := by decide +kernel
theorem ckZ23 : chk blZ ruZ pvZ 40 (24 * 23) 24 = true := by decide +kernel
end CoverFour.Automaton
