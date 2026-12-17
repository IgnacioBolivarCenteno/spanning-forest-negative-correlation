import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_01110000010 : chk (.leaf 9 40 50 18) 11 (((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 false).half 7 false).half 8 false).half 9 true).half 10 false) = true := by
  decide +kernel

theorem L_011100000110 : chk (.leaf 9 40 50 18) 12 ((((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 false).half 7 false).half 8 false).half 9 true).half 10 true).half 11 false) = true := by
  decide +kernel

end USF.C7675
