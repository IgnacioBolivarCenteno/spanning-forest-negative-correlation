import Mathlib
import USF.C7675Poly

/-! Affinity of the certificate polynomial in `i` (one lemma per module to bound memory). -/

namespace USF.C7675

lemma aff_i (m Z v lam R u a b i j e th : ℝ) : coreR m Z v lam R u a b i j e th =
    coreR m Z v lam R u a b 0 j e th + i * (coreR m Z v lam R u a b 1 j e th - coreR m Z v lam R u a b 0 j e th) := by
  simp only [coreR, core, half, RC]; push_cast; ring

end USF.C7675
