import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.FirstData

/-! Kernel check of the certificate for (I1): groups 0 to 1, 16 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckR0 : chk blR ruR pvR 32 (16 * 0) 16 = true := by decide +kernel
theorem ckR1 : chk blR ruR pvR 32 (16 * 1) 16 = true := by decide +kernel
end CoverFour.Automaton
