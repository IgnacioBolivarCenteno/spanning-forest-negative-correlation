import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_01110000011111 : chk (.leaf 10 40 75 21) 14 ((((((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 false).half 7 false).half 8 false).half 9 true).half 10 true).half 11 true).half 12 true).half 13 true) = true := by
  decide +kernel

theorem L_0111000010 : chk (.leaf 9 50 75 28) 10 ((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 false).half 7 false).half 8 true).half 9 false) = true := by
  decide +kernel

end USF.C7675
