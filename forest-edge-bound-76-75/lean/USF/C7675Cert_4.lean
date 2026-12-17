import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_0100 : chk (.leaf 10 25 0 0) 4 ((((box0.half 0 false).half 1 true).half 2 false).half 3 false) = true := by
  decide +kernel

theorem L_010100 : chk (.leaf 5 20 0 0) 6 ((((((box0.half 0 false).half 1 true).half 2 false).half 3 true).half 4 false).half 5 false) = true := by
  decide +kernel

end USF.C7675
