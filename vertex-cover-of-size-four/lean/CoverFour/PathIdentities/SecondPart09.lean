import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.SecondData

/-! Kernel check of the certificate for (I2): groups 24 to 26, 24 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckZ24 : chk blZ ruZ pvZ 40 (24 * 24) 24 = true := by decide +kernel
theorem ckZ25 : chk blZ ruZ pvZ 40 (24 * 25) 24 = true := by decide +kernel
theorem ckZ26 : chk blZ ruZ pvZ 40 (24 * 26) 24 = true := by decide +kernel
end CoverFour.Automaton
