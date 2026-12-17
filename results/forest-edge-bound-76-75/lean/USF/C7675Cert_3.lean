import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_0011101 : chk (.leaf 8 40 75 19) 7 (((((((box0.half 0 false).half 1 false).half 2 true).half 3 true).half 4 true).half 5 false).half 6 true) = true := by
  decide +kernel

theorem L_001111 : chk (.leaf 8 35 100 21) 6 ((((((box0.half 0 false).half 1 false).half 2 true).half 3 true).half 4 true).half 5 true) = true := by
  decide +kernel

end USF.C7675
