import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_011100011101 : chk (.leaf 11 40 125 23) 12 ((((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 false).half 7 true).half 8 true).half 9 true).half 10 false).half 11 true) = true := by
  decide +kernel

theorem L_01110001111 : chk (.leaf 12 35 125 18) 11 (((((((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 false).half 5 false).half 6 false).half 7 true).half 8 true).half 9 true).half 10 true) = true := by
  decide +kernel

end USF.C7675
