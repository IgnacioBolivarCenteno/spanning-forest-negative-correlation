import Mathlib
import USF.C7675Poly

/-! Leaves of the 76/75 certificate, checked by the kernel. -/

namespace USF.C7675

theorem L_111001 : chk (.leaf 14 25 0 0) 6 ((((((box0.half 0 true).half 1 true).half 2 true).half 3 false).half 4 false).half 5 true) = true := by
  decide +kernel

theorem L_111010 : chk (.leaf 14 25 0 0) 6 ((((((box0.half 0 true).half 1 true).half 2 true).half 3 false).half 4 true).half 5 false) = true := by
  decide +kernel

end USF.C7675
