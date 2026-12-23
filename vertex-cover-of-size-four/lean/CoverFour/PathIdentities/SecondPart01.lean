import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.SecondData

/-! Kernel check of the certificate for (I2): groups 0 to 2, 24 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckZ0 : chk blZ ruZ pvZ 40 (24 * 0) 24 = true := by decide +kernel
theorem ckZ1 : chk blZ ruZ pvZ 40 (24 * 1) 24 = true := by decide +kernel
theorem ckZ2 : chk blZ ruZ pvZ 40 (24 * 2) 24 = true := by decide +kernel
end CoverFour.Automaton
