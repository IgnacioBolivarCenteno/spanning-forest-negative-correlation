import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.FirstData

/-! Kernel check of the certificate for (I1): groups 10 to 11, 16 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckR10 : chk blR ruR pvR 32 (16 * 10) 16 = true := by decide +kernel
theorem ckR11 : chk blR ruR pvR 32 (16 * 11) 16 = true := by decide +kernel
end CoverFour.Automaton
