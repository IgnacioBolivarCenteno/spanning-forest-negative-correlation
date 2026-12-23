import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.SecondData

/-! Kernel check of the certificate for (I2): groups 18 to 20, 24 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckZ18 : chk blZ ruZ pvZ 40 (24 * 18) 24 = true := by decide +kernel
theorem ckZ19 : chk blZ ruZ pvZ 40 (24 * 19) 24 = true := by decide +kernel
theorem ckZ20 : chk blZ ruZ pvZ 40 (24 * 20) 24 = true := by decide +kernel
end CoverFour.Automaton
