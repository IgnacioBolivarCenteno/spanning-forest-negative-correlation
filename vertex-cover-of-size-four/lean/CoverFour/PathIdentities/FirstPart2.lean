import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.FirstData

/-! Kernel check of the certificate for (I1): groups 2 to 3, 16 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckR2 : chk blR ruR pvR 32 (16 * 2) 16 = true := by decide +kernel
theorem ckR3 : chk blR ruR pvR 32 (16 * 3) 16 = true := by decide +kernel
end CoverFour.Automaton
