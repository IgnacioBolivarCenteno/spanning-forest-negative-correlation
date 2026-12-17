import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_01110000110 : chk (.leaf 9 40 75 23) 11 (((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 false).half 7 false).half 8 true).half 9 true).half 10 false) = true := by
  decide +kernel

theorem L_01110000111 : chk (.leaf 11 45 75 19) 11 (((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 false).half 7 false).half 8 true).half 9 true).half 10 true) = true := by
  decide +kernel

end USF.C7675
