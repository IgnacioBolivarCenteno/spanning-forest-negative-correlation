import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_0111000100 : chk (.leaf 9 50 75 28) 10 ((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 false).half 7 true).half 8 false).half 9 false) = true := by
  decide +kernel

theorem L_011100010100 : chk (.leaf 9 40 75 22) 12 ((((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 false).half 7 true).half 8 false).half 9 true).half 10 false).half 11 false) = true := by
  decide +kernel

end USF.C7675
