import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_0101011 : chk (.leaf 8 40 75 19) 7 (((((((box0.half 0 false).half 1 true).half 2 false).half 3 true).half 4 false).half 5 true).half 6 true) = true := by
  decide +kernel

theorem L_01011 : chk (.leaf 8 35 100 21) 5 (((((box0.half 0 false).half 1 true).half 2 false).half 3 true).half 4 true) = true := by
  decide +kernel

end USF.C7675
