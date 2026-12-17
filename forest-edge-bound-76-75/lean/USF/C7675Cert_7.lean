import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_0110000 : chk (.leaf 5 25 0 0) 7 (((((((box0.half 0 false).half 1 true).half 2 true).half 3 false).half 4 false).half 5 false).half 6 false) = true := by
  decide +kernel

theorem L_01100010 : chk (.leaf 8 50 25 25) 8 ((((((((box0.half 0 false).half 1 true).half 2 true).half 3 false).half 4 false).half 5 false).half 6 true).half 7 false) = true := by
  decide +kernel

end USF.C7675
