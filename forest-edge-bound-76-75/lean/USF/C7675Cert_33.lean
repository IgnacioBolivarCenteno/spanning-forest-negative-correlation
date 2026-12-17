import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_11100000 : chk (.leaf 11 30 75 10) 8 ((((((((box0.half 0 true).half 1 true).half 2 true).half 3 false).half 4 false).half 5 false).half 6 false).half 7 false) = true := by
  decide +kernel

theorem L_111000010 : chk (.leaf 10 30 125 20) 9 (((((((((box0.half 0 true).half 1 true).half 2 true).half 3 false).half 4 false).half 5 false).half 6 false).half 7 true).half 8 false) = true := by
  decide +kernel

end USF.C7675
