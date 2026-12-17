import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_011010 : chk (.leaf 6 50 125 52) 6 ((((((box0.half 0 false).half 1 true).half 2 true).half 3 false).half 4 true).half 5 false) = true := by
  decide +kernel

theorem L_011011 : chk (.leaf 8 50 200 74) 6 ((((((box0.half 0 false).half 1 true).half 2 true).half 3 false).half 4 true).half 5 true) = true := by
  decide +kernel

end USF.C7675
