import Mathlib
import USF.PWCore

/-!
# Inequality (4) of the paper on the constant 76/75 (doi:10.5281/zenodo.25341014, Section 6)

Shift `S = -11^T/v` with the directions `L_ab`, `L_cd`; the four coefficients multiplied by `v`
are `g', H', K', V'` (`g4, H4, K4, V4`), homogenised: `W(a|b|c|d) = D` instead of `1`.
Statement `ineq4`: `g' V' ≤ H' K'` for `v > 0`, for any class weights `W` satisfying the Rayleigh
inequality `RayAll W`. Notation of that paper: `n` total, `A` weight with
`a, b` separated, `B` with `c, d` separated, `u = D + W(ac|b|d) + W(ad|b|c) + W(bc|a|d) + W(bd|a|c)`,
`z = W(ab|c|d)`, `d = W(cd|a|b)`, `W5 = W(ab|cd)`, `X = W(ac|bd)`, `Y = W(ad|bc)`. The partition
`π` is `W S` with `S` the set of connected terminal pairs (indices: 0 ab, 1 cd, 2 ac, 3 ad, 4 bc, 5 bd).
-/

open Finset Function

namespace USF

set_option maxRecDepth 50000 in
/-- `P(p, q)` at `S = -l 11^T`. -/
theorem PW4 (W : Finset (Fin 6) → ℝ) (l p q : ℝ) :
    PW W (kpq (fun _ => l) p q) (fun _ => -4 * l) =
    W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅)))))) * (1 - 16*l) +
    W (insert 0 (insert 2 (insert 4 ∅))) * (-16*l*q - 10*l + 2*q + 1) +
    W (insert 0 (insert 3 (insert 5 ∅))) * (-16*l*q - 10*l + 2*q + 1) +
    W (insert 1 (insert 2 (insert 3 ∅))) * (-16*l*p - 10*l + 2*p + 1) +
    W (insert 1 (insert 4 (insert 5 ∅))) * (-16*l*p - 10*l + 2*p + 1) +
    W (insert 0 (insert 1 ∅)) * (1 - 8*l) +
    W (insert 2 (insert 5 ∅)) * (-16*l*p - 16*l*q - 8*l + 2*p + 2*q + 1) +
    W (insert 3 (insert 4 ∅)) * (-16*l*p - 16*l*q - 8*l + 2*p + 2*q + 1) +
    W (insert 0 ∅) * (-12*l*q - 6*l + 2*q + 1) +
    W (insert 2 ∅) * (-16*l*p*q - 11*l*p - 11*l*q - 6*l + 3*p*q + 2*p + 2*q + 1) +
    W (insert 3 ∅) * (-16*l*p*q - 11*l*p - 11*l*q - 6*l + 3*p*q + 2*p + 2*q + 1) +
    W (insert 4 ∅) * (-16*l*p*q - 11*l*p - 11*l*q - 6*l + 3*p*q + 2*p + 2*q + 1) +
    W (insert 5 ∅) * (-16*l*p*q - 11*l*p - 11*l*q - 6*l + 3*p*q + 2*p + 2*q + 1) +
    W (insert 1 ∅) * (-12*l*p - 6*l + 2*p + 1) +
    W (∅) * (-16*l*p*q - 8*l*p - 8*l*q - 4*l + 4*p*q + 2*p + 2*q + 1) := by
  unfold PW kpq
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero]
  ring

noncomputable def nW (W : Finset (Fin 6) → ℝ) : ℝ := W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅)))))) + W (insert 0 (insert 2 (insert 4 ∅))) + W (insert 0 (insert 3 (insert 5 ∅))) + W (insert 1 (insert 2 (insert 3 ∅))) + W (insert 1 (insert 4 (insert 5 ∅))) + W (insert 0 (insert 1 ∅)) + W (insert 2 (insert 5 ∅)) + W (insert 3 (insert 4 ∅)) + W (insert 0 ∅) + W (insert 2 ∅) + W (insert 3 ∅) + W (insert 4 ∅) + W (insert 5 ∅) + W (insert 1 ∅) + W (∅)
noncomputable def AW (W : Finset (Fin 6) → ℝ) : ℝ := W (insert 1 (insert 2 (insert 3 ∅))) + W (insert 1 (insert 4 (insert 5 ∅))) + W (insert 2 (insert 5 ∅)) + W (insert 3 (insert 4 ∅)) + W (insert 2 ∅) + W (insert 3 ∅) + W (insert 4 ∅) + W (insert 5 ∅) + W (insert 1 ∅) + W (∅)
noncomputable def BW (W : Finset (Fin 6) → ℝ) : ℝ := W (insert 0 (insert 2 (insert 4 ∅))) + W (insert 0 (insert 3 (insert 5 ∅))) + W (insert 2 (insert 5 ∅)) + W (insert 3 (insert 4 ∅)) + W (insert 0 ∅) + W (insert 2 ∅) + W (insert 3 ∅) + W (insert 4 ∅) + W (insert 5 ∅) + W (∅)
noncomputable def uW (W : Finset (Fin 6) → ℝ) : ℝ := (W (∅) + W (insert 2 ∅) + W (insert 3 ∅) + W (insert 4 ∅) + W (insert 5 ∅))
noncomputable def g4 (W : Finset (Fin 6) → ℝ) (v : ℝ) : ℝ :=
  (v - 16) * nW W + 6 * (AW W + BW W) + 4 * (W (insert 1 ∅) + W (insert 0 ∅)) + 8 * W (insert 0 (insert 1 ∅))
    - 4 * (W (insert 2 (insert 5 ∅)) + W (insert 3 (insert 4 ∅))) + 2 * W (∅) - 2 * uW W
noncomputable def H4 (W : Finset (Fin 6) → ℝ) (v : ℝ) : ℝ :=
  (2 * v - 16) * AW W + 4 * W (insert 1 ∅) + 5 * uW W + 3 * W (∅)
noncomputable def K4 (W : Finset (Fin 6) → ℝ) (v : ℝ) : ℝ :=
  (2 * v - 16) * BW W + 4 * W (insert 0 ∅) + 5 * uW W + 3 * W (∅)
noncomputable def V4 (W : Finset (Fin 6) → ℝ) (v : ℝ) : ℝ := (3 * uW W + W (∅)) * v - 16 * uW W

set_option maxHeartbeats 1000000 in
/-- **Inequality (4).** -/
theorem ineq4 (W : Finset (Fin 6) → ℝ) (hRay : RayAll W) (v : ℝ) (hv : 0 < v) :
    g4 W v * V4 W v ≤ H4 W v * K4 W v := by
  have h : PW W (kpq (fun _ => 1 / v) 0 0) (fun _ => -4 * (1 / v)) *
      (PW W (kpq (fun _ => 1 / v) 1 1) (fun _ => -4 * (1 / v)) - PW W (kpq (fun _ => 1 / v) 1 0) (fun _ => -4 * (1 / v)) -
        PW W (kpq (fun _ => 1 / v) 0 1) (fun _ => -4 * (1 / v)) + PW W (kpq (fun _ => 1 / v) 0 0) (fun _ => -4 * (1 / v))) ≤
      (PW W (kpq (fun _ => 1 / v) 1 0) (fun _ => -4 * (1 / v)) - PW W (kpq (fun _ => 1 / v) 0 0) (fun _ => -4 * (1 / v))) *
      (PW W (kpq (fun _ => 1 / v) 0 1) (fun _ => -4 * (1 / v)) - PW W (kpq (fun _ => 1 / v) 0 0) (fun _ => -4 * (1 / v))) :=
    hRay (fun _ => 1 / v) (fun _ => -4 * (1 / v))
  have hid : H4 W v * K4 W v - g4 W v * V4 W v = v ^ 2 * (
      (PW W (kpq (fun _ => 1 / v) 1 0) (fun _ => -4 * (1 / v)) - PW W (kpq (fun _ => 1 / v) 0 0) (fun _ => -4 * (1 / v))) *
      (PW W (kpq (fun _ => 1 / v) 0 1) (fun _ => -4 * (1 / v)) - PW W (kpq (fun _ => 1 / v) 0 0) (fun _ => -4 * (1 / v))) -
      PW W (kpq (fun _ => 1 / v) 0 0) (fun _ => -4 * (1 / v)) *
      (PW W (kpq (fun _ => 1 / v) 1 1) (fun _ => -4 * (1 / v)) - PW W (kpq (fun _ => 1 / v) 1 0) (fun _ => -4 * (1 / v)) -
        PW W (kpq (fun _ => 1 / v) 0 1) (fun _ => -4 * (1 / v)) + PW W (kpq (fun _ => 1 / v) 0 0) (fun _ => -4 * (1 / v)))) := by
    rw [PW4, PW4, PW4, PW4]
    unfold g4 H4 K4 V4 nW AW BW uW
    field_simp
    ring
  have hR : 0 ≤ (PW W (kpq (fun _ => 1 / v) 1 0) (fun _ => -4 * (1 / v)) - PW W (kpq (fun _ => 1 / v) 0 0) (fun _ => -4 * (1 / v))) *
      (PW W (kpq (fun _ => 1 / v) 0 1) (fun _ => -4 * (1 / v)) - PW W (kpq (fun _ => 1 / v) 0 0) (fun _ => -4 * (1 / v))) -
      PW W (kpq (fun _ => 1 / v) 0 0) (fun _ => -4 * (1 / v)) *
      (PW W (kpq (fun _ => 1 / v) 1 1) (fun _ => -4 * (1 / v)) - PW W (kpq (fun _ => 1 / v) 1 0) (fun _ => -4 * (1 / v)) -
        PW W (kpq (fun _ => 1 / v) 0 1) (fun _ => -4 * (1 / v)) + PW W (kpq (fun _ => 1 / v) 0 0) (fun _ => -4 * (1 / v))) := by
    linarith
  have := mul_nonneg (sq_nonneg v) hR
  linarith

end USF

#print axioms USF.ineq4
