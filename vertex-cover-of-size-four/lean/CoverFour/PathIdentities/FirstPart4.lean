import CoverFour.Automaton.Machine
import CoverFour.PathIdentities.FirstData

/-! Kernel check of the certificate for (I1): groups 6 to 7, 16 pivots each. -/

set_option maxRecDepth 1000000
namespace CoverFour.Automaton
theorem ckR6 : chk blR ruR pvR 32 (16 * 6) 16 = true := by decide +kernel
theorem ckR7 : chk blR ruR pvR 32 (16 * 7) 16 = true := by decide +kernel
end CoverFour.Automaton
