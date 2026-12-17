import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_101 : chk (.leaf 9 25 125 8) 3 (((box0.half 0 true).half 1 false).half 2 true) = true := by
  decide +kernel

theorem L_110 : chk (.leaf 9 25 125 8) 3 (((box0.half 0 true).half 1 true).half 2 false) = true := by
  decide +kernel

end USF.C7675
