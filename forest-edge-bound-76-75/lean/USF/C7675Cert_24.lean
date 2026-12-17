import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_011100110000 : chk (.leaf 9 40 75 22) 12 ((((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 true).half 7 true).half 8 false).half 9 false).half 10 false).half 11 false) = true := by
  decide +kernel

theorem L_0111001100010 : chk (.leaf 11 40 75 18) 13 (((((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 true).half 7 true).half 8 false).half 9 false).half 10 false).half 11 true).half 12 false) = true := by
  decide +kernel

end USF.C7675
