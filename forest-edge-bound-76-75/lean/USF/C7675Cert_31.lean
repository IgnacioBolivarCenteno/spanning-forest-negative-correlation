import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_011111 : chk (.leaf 16 35 200 12) 6 ((((((box0.half 0 false).half 1 true).half 2 true).half 3 true).half 4 true).half 5 true) = true := by
  decide +kernel

theorem L_100 : chk (.leaf 6 20 0 0) 3 (((box0.half 0 true).half 1 false).half 2 false) = true := by
  decide +kernel

end USF.C7675
