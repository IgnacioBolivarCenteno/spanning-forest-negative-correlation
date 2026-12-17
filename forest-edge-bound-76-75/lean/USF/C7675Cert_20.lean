import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_0111001000110 : chk (.leaf 10 40 75 21) 13 (((((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 true).half 7 false).half 8 false).half 9 false).half 10 true).half 11 true).half 12 false) = true := by
  decide +kernel

theorem L_0111001000111 : chk (.leaf 10 40 75 19) 13 (((((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 true).half 7 false).half 8 false).half 9 false).half 10 true).half 11 true).half 12 true) = true := by
  decide +kernel

end USF.C7675
