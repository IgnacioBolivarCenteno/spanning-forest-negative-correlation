import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_0000 : chk (.leaf 4 25 0 0) 4 ((((box0.half 0 false).half 1 false).half 2 false).half 3 false) = true := by
  decide +kernel

theorem L_0001 : chk (.leaf 7 20 0 0) 4 ((((box0.half 0 false).half 1 false).half 2 false).half 3 true) = true := by
  decide +kernel

end USF.C7675
