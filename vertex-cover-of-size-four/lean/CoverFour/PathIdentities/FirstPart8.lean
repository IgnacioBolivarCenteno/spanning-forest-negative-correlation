import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.FirstData

/-! Kernel check of the certificate for (I1): groups 14 to 15, 16 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckR14 : chk blR ruR pvR 32 (16 * 14) 16 = true := by decide +kernel
theorem ckR15 : chk blR ruR pvR 32 (16 * 15) 16 = true := by decide +kernel
end CoverFour.Automaton
