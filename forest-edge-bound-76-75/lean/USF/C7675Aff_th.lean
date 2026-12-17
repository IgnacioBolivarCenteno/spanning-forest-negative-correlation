import Mathlib
import USF.C7675Poly

/-! Affinity of the certificate polynomial in `th` (one lemma per module to bound memory). -/

namespace USF.C7675

lemma aff_th (m Z v lam R u a b i j e th : ℝ) : coreR m Z v lam R u a b i j e th =
    coreR m Z v lam R u a b i j e 0 + th * (coreR m Z v lam R u a b i j e 1 - coreR m Z v lam R u a b i j e 0) := by
  simp only [coreR, core, half, RC]; push_cast; ring

end USF.C7675
