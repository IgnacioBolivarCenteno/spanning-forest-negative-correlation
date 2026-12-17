import Mathlib
import USF.C7675Poly

/-! Affinity of the certificate polynomial in `a` (one lemma per module to bound memory). -/

namespace USF.C7675

lemma aff_a (m Z v lam R u a b i j e th : ℝ) : coreR m Z v lam R u a b i j e th =
    coreR m Z v lam R u 0 b i j e th + a * (coreR m Z v lam R u 1 b i j e th - coreR m Z v lam R u 0 b i j e th) := by
  simp only [coreR, core, half, RC]; push_cast; ring

end USF.C7675
