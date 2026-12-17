import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_00111000 : chk (.leaf 8 25 0 0) 8 ((((((((box0.half 0 false).half 1 false).half 2 true).half 3 true).half 4 true).half 5 false).half 6 false).half 7 false) = true := by
  decide +kernel

theorem L_00111001 : chk (.leaf 9 40 25 14) 8 ((((((((box0.half 0 false).half 1 false).half 2 true).half 3 true).half 4 true).half 5 false).half 6 false).half 7 true) = true := by
  decide +kernel

end USF.C7675
