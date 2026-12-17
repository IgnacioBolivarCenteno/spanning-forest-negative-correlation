import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_0111001010100 : chk (.leaf 11 40 75 18) 13 (((((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 true).half 7 false).half 8 true).half 9 false).half 10 true).half 11 false).half 12 false) = true := by
  decide +kernel

theorem L_0111001010101 : chk (.leaf 11 35 100 18) 13 (((((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 true).half 7 false).half 8 true).half 9 false).half 10 true).half 11 false).half 12 true) = true := by
  decide +kernel

end USF.C7675
