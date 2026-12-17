import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_111000011 : chk (.leaf 12 25 125 9) 9 (((((((((box0.half 0 true).half 1 true).half 2 true).half 3 false).half 4 false).half 5 false).half 6 false).half 7 true).half 8 true) = true := by
  decide +kernel

theorem L_1110001 : chk (.leaf 11 20 0 0) 7 (((((((box0.half 0 true).half 1 true).half 2 true).half 3 false).half 4 false).half 5 false).half 6 true) = true := by
  decide +kernel

end USF.C7675
