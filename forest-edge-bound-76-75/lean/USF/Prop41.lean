import Mathlib
import USF.ShiftIneq4

/-!
# Proposition 4.1 of Kortchemski et al. (hexagon:2612.02026), in class weights

`W` class weights (in the application: the partition masses on the terminals `a, b, c, d` of the
forests avoiding `e = ab` and `f = cd`), `D = W ∅` (all four separated), `z = W{ab}`, `r0 = W{ac} + W{ad}`,
`r1 = W{bc} + W{bd}`, and `nW, AW, BW, uW` as in `ShiftIneq4.lean`. With the inequality
`(1)`, `uW z + (D + r0)(D + r1) ≤ BW D` (the lower three-point bound on the contraction, taken
here as a hypothesis), the Rayleigh inequality `RayAll W` at the diagonal shift
`diag(-2(1 + r0), -2(1 + r1), 0, 0)` (normalised by `D`) gives, homogenised,
`4 (uW² + uW D + D²) (nW uW - AW BW) ≤ nW (uW - D) D²`,
which is (4.2) of the paper. The exact identity behind it is
`D² (H K - G V) = nW (uW - D) D² - 4 (uW² + uW D + D²)(nW uW - AW BW) - 4 (uW + D) AW E`,
`E = BW D - uW z - (D + r0)(D + r1)`.
-/

open Finset Function

namespace USF

/-- Diagonal shift `diag(x, y, 0, 0)`. -/
noncomputable def t41 (x y : ℝ) : Fin 4 → ℝ := ![x, y, 0, 0]

theorem t41_0 (x y : ℝ) : t41 x y 0 = x := rfl
theorem t41_1 (x y : ℝ) : t41 x y 1 = y := rfl
theorem t41_2 (x y : ℝ) : t41 x y 2 = 0 := rfl
theorem t41_3 (x y : ℝ) : t41 x y 3 = 0 := rfl

noncomputable def zW (W : Finset (Fin 6) → ℝ) : ℝ := W (insert 0 ∅)
noncomputable def r0W (W : Finset (Fin 6) → ℝ) : ℝ := W (insert 2 ∅) + W (insert 3 ∅)
noncomputable def r1W (W : Finset (Fin 6) → ℝ) : ℝ := W (insert 4 ∅) + W (insert 5 ∅)

/-- The four coefficients of `P(p, q)` at `diag(x, y, 0, 0)` (Lemma 4.3 of the paper). -/
noncomputable def G41 (W : Finset (Fin 6) → ℝ) (x y : ℝ) : ℝ := nW W * (1 + x + y) + AW W * x * y
noncomputable def H41 (W : Finset (Fin 6) → ℝ) (x y : ℝ) : ℝ := AW W * (2 + x + y)
noncomputable def K41 (W : Finset (Fin 6) → ℝ) (x y : ℝ) : ℝ :=
  2 * BW W + (BW W + W ∅ + zW W + r1W W) * x + (BW W + W ∅ + zW W + r0W W) * y
    + (uW W + W ∅) * x * y
noncomputable def V41 (W : Finset (Fin 6) → ℝ) (x y : ℝ) : ℝ :=
  3 * uW W + W ∅ + (uW W + W ∅) * (x + y)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 50000 in
theorem PW41 (W : Finset (Fin 6) → ℝ) (x y p q : ℝ) :
    PW W (kpq (fun _ => 0) p q) (t41 x y) =
      G41 W x y + H41 W x y * p + K41 W x y * q + V41 W x y * p * q := by
  unfold PW kpq
  simp only [t41_0, t41_1, t41_2, t41_3, Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, zero_add]
  unfold G41 H41 K41 V41 nW AW BW uW zW r0W r1W
  ring

set_option maxHeartbeats 4000000 in
/-- The polynomial identity (4.7), homogenised. -/
theorem id41 (W : Finset (Fin 6) → ℝ) (hD : W ∅ ≠ 0) :
    W ∅ ^ 2 * (H41 W (-2 * (W ∅ + r0W W) / W ∅) (-2 * (W ∅ + r1W W) / W ∅) *
        K41 W (-2 * (W ∅ + r0W W) / W ∅) (-2 * (W ∅ + r1W W) / W ∅) -
      G41 W (-2 * (W ∅ + r0W W) / W ∅) (-2 * (W ∅ + r1W W) / W ∅) *
        V41 W (-2 * (W ∅ + r0W W) / W ∅) (-2 * (W ∅ + r1W W) / W ∅)) =
    nW W * (uW W - W ∅) * W ∅ ^ 2
      - 4 * (uW W ^ 2 + uW W * W ∅ + W ∅ ^ 2) * (nW W * uW W - AW W * BW W)
      - 4 * (uW W + W ∅) * AW W *
          (BW W * W ∅ - uW W * zW W - (W ∅ + r0W W) * (W ∅ + r1W W)) := by
  have huW : uW W = W ∅ + r0W W + r1W W := by unfold uW r0W r1W; ring
  unfold G41 H41 K41 V41
  rw [huW]
  field_simp
  ring

/-- **Proposition 4.1** (homogenised), from the Rayleigh inequality and the hypothesis (1). -/
theorem prop41 (W : Finset (Fin 6) → ℝ) (hRay : RayAll W) (hD : 0 < W ∅)
    (hnn : ∀ S, 0 ≤ W S)
    (h1 : uW W * zW W + (W ∅ + r0W W) * (W ∅ + r1W W) ≤ BW W * W ∅) :
    4 * (uW W ^ 2 + uW W * W ∅ + W ∅ ^ 2) * (nW W * uW W - AW W * BW W) ≤
      nW W * (uW W - W ∅) * W ∅ ^ 2 := by
  have hD0 : W ∅ ≠ 0 := hD.ne'
  set x := -2 * (W ∅ + r0W W) / W ∅ with hx
  set y := -2 * (W ∅ + r1W W) / W ∅ with hy
  have h := hRay (fun _ => 0) (t41 x y)
  simp only [PW41] at h
  have hR : 0 ≤ H41 W x y * K41 W x y - G41 W x y * V41 W x y := by
    nlinarith [h]
  have hA : 0 ≤ AW W := by
    unfold AW
    have := hnn
    linarith [this (insert 1 (insert 2 (insert 3 ∅))), this (insert 1 (insert 4 (insert 5 ∅))),
      this (insert 2 (insert 5 ∅)), this (insert 3 (insert 4 ∅)), this (insert 2 ∅),
      this (insert 3 ∅), this (insert 4 ∅), this (insert 5 ∅), this (insert 1 ∅), this ∅]
  have hu : 0 ≤ uW W := by
    unfold uW
    have := hnn
    linarith [this (insert 2 ∅), this (insert 3 ∅), this (insert 4 ∅), this (insert 5 ∅), this ∅]
  have hid := id41 W hD0
  have hE : 0 ≤ 4 * (uW W + W ∅) * AW W *
      (BW W * W ∅ - uW W * zW W - (W ∅ + r0W W) * (W ∅ + r1W W)) := by
    apply mul_nonneg (mul_nonneg (by linarith) hA)
    linarith [h1]
  have := mul_nonneg (sq_nonneg (W ∅)) hR
  linarith

end USF

#print axioms USF.prop41
