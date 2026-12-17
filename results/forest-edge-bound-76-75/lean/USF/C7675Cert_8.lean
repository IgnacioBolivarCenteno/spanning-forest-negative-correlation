import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_01100011 : chk (.leaf 9 45 75 26) 8 ((((((((box0.half 0 false).half 1 true).half 2 true).half 3 false).half 4 false).half 5 false).half 6 true).half 7 true) = true := by
  decide +kernel

theorem L_011001 : chk (.leaf 6 50 125 52) 6 ((((((box0.half 0 false).half 1 true).half 2 true).half 3 false).half 4 false).half 5 true) = true := by
  decide +kernel

end USF.C7675
