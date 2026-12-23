import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.FirstData

/-! Kernel check of the certificate for (I1): groups 12 to 13, 16 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckR12 : chk blR ruR pvR 32 (16 * 12) 16 = true := by decide +kernel
theorem ckR13 : chk blR ruR pvR 32 (16 * 13) 16 = true := by decide +kernel
end CoverFour.Automaton
