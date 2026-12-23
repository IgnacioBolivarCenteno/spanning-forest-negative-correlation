import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.SecondData

/-! Kernel check of the certificate for (I2): groups 12 to 14, 24 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckZ12 : chk blZ ruZ pvZ 40 (24 * 12) 24 = true := by decide +kernel
theorem ckZ13 : chk blZ ruZ pvZ 40 (24 * 13) 24 = true := by decide +kernel
theorem ckZ14 : chk blZ ruZ pvZ 40 (24 * 14) 24 = true := by decide +kernel
end CoverFour.Automaton
