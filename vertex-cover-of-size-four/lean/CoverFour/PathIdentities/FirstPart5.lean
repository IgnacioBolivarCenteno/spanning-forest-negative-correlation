import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.FirstData

/-! Kernel check of the certificate for (I1): groups 8 to 9, 16 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckR8 : chk blR ruR pvR 32 (16 * 8) 16 = true := by decide +kernel
theorem ckR9 : chk blR ruR pvR 32 (16 * 9) 16 = true := by decide +kernel
end CoverFour.Automaton
