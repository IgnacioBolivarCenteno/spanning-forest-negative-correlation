import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_111011 : chk (.leaf 16 25 0 0) 6 ((((((box0.half 0 true).half 1 true).half 2 true).half 3 false).half 4 true).half 5 true) = true := by
  decide +kernel

theorem L_1111 : chk (.leaf 12 20 0 0) 4 ((((box0.half 0 true).half 1 true).half 2 true).half 3 true) = true := by
  decide +kernel

end USF.C7675
