import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.SecondData

/-! Kernel check of the certificate for (I2): groups 3 to 5, 24 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckZ3 : chk blZ ruZ pvZ 40 (24 * 3) 24 = true := by decide +kernel
theorem ckZ4 : chk blZ ruZ pvZ 40 (24 * 4) 24 = true := by decide +kernel
theorem ckZ5 : chk blZ ruZ pvZ 40 (24 * 5) 24 = true := by decide +kernel
end CoverFour.Automaton
