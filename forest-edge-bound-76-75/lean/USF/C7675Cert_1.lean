import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_0010 : chk (.leaf 10 25 0 0) 4 ((((box0.half 0 false).half 1 false).half 2 true).half 3 false) = true := by
  decide +kernel

theorem L_00110 : chk (.leaf 7 25 0 0) 5 (((((box0.half 0 false).half 1 false).half 2 true).half 3 true).half 4 false) = true := by
  decide +kernel

end USF.C7675
