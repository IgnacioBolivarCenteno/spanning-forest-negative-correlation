import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.SecondData

/-! Kernel check of the certificate for (I2): groups 33 to 34, 24 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckZ33 : chk blZ ruZ pvZ 40 (24 * 33) 24 = true := by decide +kernel
theorem ckZ34 : chk blZ ruZ pvZ 40 (24 * 34) 24 = true := by decide +kernel
end CoverFour.Automaton
