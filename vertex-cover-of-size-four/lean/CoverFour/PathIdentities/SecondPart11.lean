import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.SecondData

/-! Kernel check of the certificate for (I2): groups 30 to 32, 24 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckZ30 : chk blZ ruZ pvZ 40 (24 * 30) 24 = true := by decide +kernel
theorem ckZ31 : chk blZ ruZ pvZ 40 (24 * 31) 24 = true := by decide +kernel
theorem ckZ32 : chk blZ ruZ pvZ 40 (24 * 32) 24 = true := by decide +kernel
end CoverFour.Automaton
