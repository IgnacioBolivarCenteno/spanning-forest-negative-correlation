import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_01010100 : chk (.leaf 7 40 25 19) 8 ((((((((box0.half 0 false).half 1 true).half 2 false).half 3 true).half 4 false).half 5 true).half 6 false).half 7 false) = true := by
  decide +kernel

theorem L_01010101 : chk (.leaf 8 35 75 19) 8 ((((((((box0.half 0 false).half 1 true).half 2 false).half 3 true).half 4 false).half 5 true).half 6 false).half 7 true) = true := by
  decide +kernel

end USF.C7675
