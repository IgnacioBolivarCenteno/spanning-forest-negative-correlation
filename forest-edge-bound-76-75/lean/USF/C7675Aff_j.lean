import Mathlib
import USF.C7675Poly

/-! Affinity of the certificate polynomial in `j` (one lemma per module to bound memory). -/

namespace USF.C7675

lemma aff_j (m Z v lam R u a b i j e th : ℝ) : coreR m Z v lam R u a b i j e th =
    coreR m Z v lam R u a b i 0 e th + j * (coreR m Z v lam R u a b i 1 e th - coreR m Z v lam R u a b i 0 e th) := by
  simp only [coreR, core, half, RC]; push_cast; ring

end USF.C7675
