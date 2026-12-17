import Mathlib
import USF.C7675Poly

/-! Affinity of the certificate polynomial in `e` (one lemma per module to bound memory). -/

namespace USF.C7675

lemma aff_e (m Z v lam R u a b i j e th : ℝ) : coreR m Z v lam R u a b i j e th =
    coreR m Z v lam R u a b i j 0 th + e * (coreR m Z v lam R u a b i j 1 th - coreR m Z v lam R u a b i j 0 th) := by
  simp only [coreR, core, half, RC]; push_cast; ring

end USF.C7675
