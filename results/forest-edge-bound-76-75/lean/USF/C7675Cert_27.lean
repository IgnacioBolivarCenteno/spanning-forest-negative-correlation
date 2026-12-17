import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_01110011100001 : chk (.leaf 11 40 100 22) 14 ((((((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 true).half 7 true).half 8 true).half 9 false).half 10 false).half 11 false).half 12 false).half 13 true) = true := by
  decide +kernel

theorem L_0111001110001 : chk (.leaf 12 35 100 16) 13 (((((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 true).half 7 true).half 8 true).half 9 false).half 10 false).half 11 false).half 12 true) = true := by
  decide +kernel

end USF.C7675
