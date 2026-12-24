import Stars.BaseCases.Means

/-!
# One leaf, pointwise in the marks: lists of monomials and entries of the table

The lists were written by a program; Lean checks every identity.
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- `Psi` at a hub with one leaf. -/
theorem psi1 (E q a p n : Fin 4 → ℝ) (u : ℝ) : Psi ((hub E q a).shift p u n) =
    ((1 + tot q + u * tot p) * (det4 E + (1 - u) / (1 + tot p) * ka E n n)
      + (ka E a a + u * (ka E a n + ka E n a) + u ^ 2 * ka E n n + (1 - u) / (1 + tot p) * (dx a n * dy a n))
      + u * (1 - u) / (1 + tot p) * ka E n n) ^ 2
      + u * (1 - u) / (1 + tot p) * (ka E a n - ka E n a) ^ 2 := by
  have e : (hub E q a).shift p u n = ⟨fun i => E i + (1 - u) / (1 + tot p) * cross n i, 1 + tot q + u * tot p,
      fun i => a i + u * n i, fun i j => u * (1 - u) / (1 + tot p) * (n i * n j) + 0 * ((0 : Fin 4 → ℝ) i * (0 :
      Fin 4 → ℝ) j)
        + 0 * ((0 : Fin 4 → ℝ) i * (0 : Fin 4 → ℝ) j)⟩ := by
    simp only [hub, St.shift, St.mk.injEq, true_and]
    funext i j; ring
  rw [e, Psi_rk]
  generalize (1 - u) / (1 + tot p) = t
  generalize u * (1 - u) / (1 + tot p) = b
  generalize 1 + tot q + u * tot p = H
  simp only [ka, det4, dx, dy, cross, Matrix.cons_val]
  ring

/-- The coefficient of `u²`. -/
theorem top1 (E q a n : Fin 4 → ℝ) {p : Fin 4 → ℝ} (hr : 1 + tot p ≠ 0) :
    (Psi ((hub E q a).shift p 2 n) - 2 * Psi ((hub E q a).shift p 1 n) + Psi ((hub E q a).shift p 0 n)) / 2 =
    (((1 + tot p) * (1 + tot p - 1) * det4 E + (1 + tot p - (1 + tot q)) * ka E n n
      + (1 + tot p) * (ka E a n + ka E n a) - dx a n * dy a n) ^ 2
      - (1 + tot p) * (ka E a n - ka E n a) ^ 2) / (1 + tot p) ^ 2 := by
  simp only [psi1]
  obtain ⟨r, hr'⟩ : ∃ r, r = 1 + tot p := ⟨_, rfl⟩
  have ht : tot p = r - 1 := by rw [hr']; ring
  rw [← hr'] at hr ⊢
  rw [ht]
  generalize ka E a a = k00
  generalize ka E a n = k01
  generalize ka E n a = k10
  generalize ka E n n = k11
  generalize dx a n = x
  generalize dy a n = y
  generalize det4 E = D
  generalize 1 + tot q = H
  field_simp
  ring

/-- Table of one `top`, times `1 + tot p`. -/
def Z1 (p q : Fin 4 → ℝ) : Three.Tab :=
  ![p 0 ^ 2 * p 1 * p 2 * p 3 + p 0 ^ 2 * p 1 * p 2 * q 3 + p 0 ^ 2 * p 1 * p 3 * q 2 + p 0 ^ 2 * p 1 * q 2 * q 3 +
      p 0 ^ 2 * p 2 * p 3 * q 1 + p 0 ^ 2 * p 2 * q 1 * q 3 + p 0 ^ 2 * p 3 * q 1 * q 2 + p 0 ^ 2 * q 1 * q 2 * q 3
      + p 0 * p 1 ^ 2 * p 2 * p 3 + p 0 * p 1 ^ 2 * p 2 * q 3 + p 0 * p 1 ^ 2 * p 3 * q 2 + p 0 * p 1 ^ 2 * q 2 * q
      3 + p 0 * p 1 * p 2 ^ 2 * p 3 + p 0 * p 1 * p 2 ^ 2 * q 3 + p 0 * p 1 * p 2 * p 3 ^ 2 + p 0 * p 1 * p 2 * q 3
      + p 0 * p 1 * p 3 ^ 2 * q 2 + p 0 * p 1 * p 3 * q 2 + p 0 * p 1 * q 2 * q 3 + p 0 * p 2 ^ 2 * p 3 * q 1 + p 0
      * p 2 ^ 2 * q 1 * q 3 + p 0 * p 2 * p 3 ^ 2 * q 1 + p 0 * p 2 * p 3 * q 1 + p 0 * p 2 * q 1 * q 3 + p 0 * p 3
      ^ 2 * q 1 * q 2 + p 0 * p 3 * q 1 * q 2 + p 0 * q 1 * q 2 * q 3 + p 1 ^ 2 * p 2 * p 3 * q 0 + p 1 ^ 2 * p 2 *
      q 0 * q 3 + p 1 ^ 2 * p 3 * q 0 * q 2 + p 1 ^ 2 * q 0 * q 2 * q 3 + p 1 * p 2 ^ 2 * p 3 * q 0 + p 1 * p 2 ^ 2
      * q 0 * q 3 + p 1 * p 2 * p 3 ^ 2 * q 0 + p 1 * p 2 * p 3 * q 0 + p 1 * p 2 * q 0 * q 3 + p 1 * p 3 ^ 2 * q 0
      * q 2 + p 1 * p 3 * q 0 * q 2 + p 1 * q 0 * q 2 * q 3 + p 2 ^ 2 * p 3 * q 0 * q 1 + p 2 ^ 2 * q 0 * q 1 * q 3
      + p 2 * p 3 ^ 2 * q 0 * q 1 + p 2 * p 3 * q 0 * q 1 + p 2 * q 0 * q 1 * q 3 + p 3 ^ 2 * q 0 * q 1 * q 2 + p 3
      * q 0 * q 1 * q 2,
    p 0 ^ 2 * p 1 * p 2 + p 0 ^ 2 * p 1 * q 2 + p 0 ^ 2 * p 2 * q 1 + p 0 ^ 2 * q 1 * q 2 + p 0 * p 1 ^ 2 * p 2 + p
      0 * p 1 ^ 2 * q 2 + p 0 * p 1 * p 2 ^ 2 + p 0 * p 1 * p 2 * p 3 - p 0 * p 1 * p 2 * q 3 + p 0 * p 1 * p 3 * q
      2 + p 0 * p 1 * q 2 + p 0 * p 2 ^ 2 * q 1 + p 0 * p 2 * p 3 * q 1 + p 0 * p 2 * q 1 + p 0 * p 3 * q 1 * q 2 +
      p 0 * q 1 * q 2 + p 1 ^ 2 * p 2 * q 0 + p 1 ^ 2 * q 0 * q 2 + p 1 * p 2 ^ 2 * q 0 + p 1 * p 2 * p 3 * q 0 + p
      1 * p 2 * q 0 + p 1 * p 3 * q 0 * q 2 + p 1 * q 0 * q 2 + p 2 ^ 2 * q 0 * q 1 + p 2 * p 3 * q 0 * q 1 + p 2 *
      q 0 * q 1,
    p 0 ^ 2 * p 1 * p 3 + p 0 ^ 2 * p 1 * q 3 + p 0 ^ 2 * p 3 * q 1 + p 0 ^ 2 * q 1 * q 3 + p 0 * p 1 ^ 2 * p 3 + p
      0 * p 1 ^ 2 * q 3 + p 0 * p 1 * p 2 * p 3 + p 0 * p 1 * p 2 * q 3 + p 0 * p 1 * p 3 ^ 2 - p 0 * p 1 * p 3 * q
      2 + p 0 * p 1 * q 3 + p 0 * p 2 * p 3 * q 1 + p 0 * p 2 * q 1 * q 3 + p 0 * p 3 ^ 2 * q 1 + p 0 * p 3 * q 1 +
      p 0 * q 1 * q 3 + p 1 ^ 2 * p 3 * q 0 + p 1 ^ 2 * q 0 * q 3 + p 1 * p 2 * p 3 * q 0 + p 1 * p 2 * q 0 * q 3 +
      p 1 * p 3 ^ 2 * q 0 + p 1 * p 3 * q 0 + p 1 * q 0 * q 3 + p 2 * p 3 * q 0 * q 1 + p 3 ^ 2 * q 0 * q 1 + p 3 *
      q 0 * q 1,
    - p 0 * p 1 * q 2 * q 3 - p 2 * p 3 * q 0 * q 1,
    p 0 ^ 2 * p 1 + p 0 ^ 2 * q 1 + p 0 * p 1 ^ 2 + p 0 * p 1 * p 2 + p 0 * p 1 * p 3 - p 0 * p 1 * q 2 - p 0 * p 1
      * q 3 + p 0 * p 2 * q 1 + p 0 * p 3 * q 1 + p 0 * q 1 + p 1 ^ 2 * q 0 + p 1 * p 2 * q 0 + p 1 * p 3 * q 0 + p
      1 * q 0,
    p 0 ^ 2 * p 2 * p 3 + p 0 ^ 2 * p 2 * q 3 + p 0 ^ 2 * p 3 * q 2 + p 0 ^ 2 * q 2 * q 3 + p 0 * p 1 * p 2 * p 3 +
      p 0 * p 1 * p 2 * q 3 + p 0 * p 1 * p 3 * q 2 + p 0 * p 1 * q 2 * q 3 + p 0 * p 2 ^ 2 * p 3 + p 0 * p 2 ^ 2 *
      q 3 + p 0 * p 2 * p 3 ^ 2 - p 0 * p 2 * p 3 * q 1 + p 0 * p 2 * q 3 + p 0 * p 3 ^ 2 * q 2 + p 0 * p 3 * q 2 +
      p 0 * q 2 * q 3 + p 1 * p 2 * p 3 * q 0 + p 1 * p 2 * q 0 * q 3 + p 1 * p 3 * q 0 * q 2 + p 2 ^ 2 * p 3 * q 0
      + p 2 ^ 2 * q 0 * q 3 + p 2 * p 3 ^ 2 * q 0 + p 2 * p 3 * q 0 + p 2 * q 0 * q 3 + p 3 ^ 2 * q 0 * q 2 + p 3 *
      q 0 * q 2,
    - p 0 * p 2 * q 1 * q 3 - p 1 * p 3 * q 0 * q 2,
    p 0 ^ 2 * p 2 + p 0 ^ 2 * q 2 + p 0 * p 1 * p 2 + p 0 * p 1 * q 2 + p 0 * p 2 ^ 2 + p 0 * p 2 * p 3 - p 0 * p 2
      * q 1 - p 0 * p 2 * q 3 + p 0 * p 3 * q 2 + p 0 * q 2 + p 1 * p 2 * q 0 + p 2 ^ 2 * q 0 + p 2 * p 3 * q 0 + p
      2 * q 0,
    - p 0 * p 3 * q 1 * q 2 - p 1 * p 2 * q 0 * q 3,
    p 0 * p 1 * p 2 * p 3 + p 0 * p 1 * p 2 * q 3 + p 0 * p 1 * p 3 * q 2 + p 0 * p 1 * q 2 * q 3 + p 0 * p 2 * p 3
      * q 1 + p 0 * p 2 * q 1 * q 3 + p 0 * p 3 * q 1 * q 2 + p 1 ^ 2 * p 2 * p 3 + p 1 ^ 2 * p 2 * q 3 + p 1 ^ 2 *
      p 3 * q 2 + p 1 ^ 2 * q 2 * q 3 + p 1 * p 2 ^ 2 * p 3 + p 1 * p 2 ^ 2 * q 3 + p 1 * p 2 * p 3 ^ 2 - p 1 * p 2
      * p 3 * q 0 + p 1 * p 2 * q 3 + p 1 * p 3 ^ 2 * q 2 + p 1 * p 3 * q 2 + p 1 * q 2 * q 3 + p 2 ^ 2 * p 3 * q 1
      + p 2 ^ 2 * q 1 * q 3 + p 2 * p 3 ^ 2 * q 1 + p 2 * p 3 * q 1 + p 2 * q 1 * q 3 + p 3 ^ 2 * q 1 * q 2 + p 3 *
      q 1 * q 2,
    p 0 * p 1 * p 2 + p 0 * p 1 * q 2 + p 0 * p 2 * q 1 + p 1 ^ 2 * p 2 + p 1 ^ 2 * q 2 + p 1 * p 2 ^ 2 + p 1 * p 2
      * p 3 - p 1 * p 2 * q 0 - p 1 * p 2 * q 3 + p 1 * p 3 * q 2 + p 1 * q 2 + p 2 ^ 2 * q 1 + p 2 * p 3 * q 1 + p
      2 * q 1,
    p 0 ^ 2 * p 3 + p 0 ^ 2 * q 3 + p 0 * p 1 * p 3 + p 0 * p 1 * q 3 + p 0 * p 2 * p 3 + p 0 * p 2 * q 3 + p 0 * p
      3 ^ 2 - p 0 * p 3 * q 1 - p 0 * p 3 * q 2 + p 0 * q 3 + p 1 * p 3 * q 0 + p 2 * p 3 * q 0 + p 3 ^ 2 * q 0 + p
      3 * q 0,
    p 0 * p 1 * p 3 + p 0 * p 1 * q 3 + p 0 * p 3 * q 1 + p 1 ^ 2 * p 3 + p 1 ^ 2 * q 3 + p 1 * p 2 * p 3 + p 1 * p
      2 * q 3 + p 1 * p 3 ^ 2 - p 1 * p 3 * q 0 - p 1 * p 3 * q 2 + p 1 * q 3 + p 2 * p 3 * q 1 + p 3 ^ 2 * q 1 + p
      3 * q 1,
    p 0 * p 2 * p 3 + p 0 * p 2 * q 3 + p 0 * p 3 * q 2 + p 1 * p 2 * p 3 + p 1 * p 2 * q 3 + p 1 * p 3 * q 2 + p 2
      ^ 2 * p 3 + p 2 ^ 2 * q 3 + p 2 * p 3 ^ 2 - p 2 * p 3 * q 0 - p 2 * p 3 * q 1 + p 2 * q 3 + p 3 ^ 2 * q 2 + p
      3 * q 2,
    p 0 ^ 2 + 2 * p 0 * p 1 + 2 * p 0 * p 2 + 2 * p 0 * p 3 + p 0 + p 1 ^ 2 + 2 * p 1 * p 2 + 2 * p 1 * p 3 + p 1 +
      p 2 ^ 2 + 2 * p 2 * p 3 + p 2 + p 3 ^ 2 + p 3]

theorem tabOp1 {p : Fin 4 → ℝ} (hr : 1 + tot p ≠ 0) (q : Fin 4 → ℝ) :
    tabOp [Op.top p] q = (1 / (1 + tot p)) • Z1 p q := by
  have key : (1 + tot p) • Lam (q + p) - tmul (Lam p) (Lam q) = Z1 p q := by
    rw [Three.tmul_eq]
    funext k
    fin_cases k <;> simp [Z1, Lam, tot] <;> ring
  rw [← key, smul_sub, smul_smul, one_div_mul_cancel hr, one_smul]
  rfl

/-! ## The coefficients of the monomials in the bundles `E` -/

/-- Coefficient of `1` in `QE`. -/
def gapCoeff_0 (T : Three.Tab) : ℝ := - T 0 * T 7 - T 0 * T 10 - T 0 * T 11 - T 0 * T 12 - T 0 * T 14 + T 1 * T 5 + T 1 *
      T 6 + T 1 * T 8 + T 1 * T 9 + T 1 * T 13 + T 2 * T 5 + T 2 * T 6 + T 2 * T 8 + T 2 * T 9 + T 2 * T 13 - T 3 *
      T 7 - T 3 * T 10 - T 3 * T 11 - T 3 * T 12 - T 3 * T 14 + T 4 * T 5 + T 4 * T 6 + T 4 * T 8 + T 4 * T 9 + T 4
      * T 13 + T 5 * T 6 + T 5 * T 8 + T 6 ^ 2 + T 6 * T 7 + 2 * T 6 * T 8 + T 6 * T 9 + T 6 * T 10 + T 6 * T 11 +
      T 6 * T 12 + T 6 * T 13 + T 6 * T 14 + T 7 * T 8 + T 8 ^ 2 + T 8 * T 9 + T 8 * T 10 + T 8 * T 11 + T 8 * T 12
      + T 8 * T 13 + T 8 * T 14

noncomputable def oneLeafRight_0 (H r : ℝ) : List Mono :=
   [(1, (.z, .t, .z, .t), (.t, .z, .t, .z)),
    (- 2, (.z, .t, .o, .o), (.t, .z, .o, .o)),
    (1, (.z, .t, .t, .z), (.t, .z, .z, .t)),
    (- 2, (.o, .o, .z, .t), (.o, .o, .t, .z)),
    (4, (.o, .o, .o, .o), (.o, .o, .o, .o)),
    (- 2, (.o, .o, .t, .z), (.o, .o, .z, .t)),
    (1, (.t, .z, .z, .t), (.z, .t, .t, .z)),
    (- 2, (.t, .z, .o, .o), (.z, .t, .o, .o)),
    (1, (.t, .z, .t, .z), (.z, .t, .z, .t))]

/-- Coefficient of `E 3` in `QE`. -/
def gapCoeff_1 (T : Three.Tab) : ℝ := - T 0 * T 14 - T 1 * T 11 - T 1 * T 12 + T 1 * T 13 + T 2 * T 7 + T 2 * T 10 + T 2
      * T 13 - T 3 * T 7 - T 3 * T 10 - T 3 * T 11 - T 3 * T 12 - T 3 * T 14 + T 4 * T 5 + T 4 * T 6 + T 4 * T 8 +
      T 4 * T 9 + T 4 * T 13 - T 5 * T 10 - T 5 * T 12 + 2 * T 6 * T 7 + T 6 * T 10 + T 6 * T 11 + T 6 * T 13 + T 6
      * T 14 + T 7 * T 8 + T 7 * T 9 + T 7 * T 12 - T 8 * T 12 + T 8 * T 13 + T 8 * T 14 + T 9 * T 11 - T 10 * T 11

noncomputable def oneLeafRight_1 (H r : ℝ) : List Mono :=
   [(2 * H - 2 * r, (.z, .o, .z, .o), (.t, .z, .t, .z)),
    (- 2 * H + 2 * r, (.z, .o, .o, .z), (.t, .z, .o, .o)),
    (- 2 * r, (.z, .o, .o, .o), (.t, .z, .o, .z)),
    (2 * r, (.z, .o, .t, .z), (.t, .z, .z, .o)),
    (- 2 * H + 2 * r, (.o, .z, .z, .o), (.o, .o, .t, .z)),
    (2 * H - 2 * r, (.o, .z, .o, .z), (.o, .o, .o, .o)),
    (2 * r, (.o, .z, .o, .o), (.o, .o, .o, .z)),
    (- 2 * r, (.o, .z, .t, .z), (.o, .o, .z, .o)),
    (- 2 * r, (.o, .o, .z, .o), (.o, .z, .t, .z)),
    (2 * r, (.o, .o, .o, .z), (.o, .z, .o, .o)),
    (2 * r, (.t, .z, .z, .o), (.z, .o, .t, .z)),
    (- 2 * r, (.t, .z, .o, .z), (.z, .o, .o, .o))]

/-- Coefficient of `E 3 ^ 2` in `QE`. -/
def gapCoeff_2 (T : Three.Tab) : ℝ := - T 1 * T 14 - T 3 * T 14 + T 4 * T 7 + T 4 * T 10 + T 4 * T 13 - T 5 * T 14 + T 7
      ^ 2 + T 7 * T 10 + T 7 * T 11 + T 7 * T 13 + T 7 * T 14 - T 8 * T 14 + T 10 * T 11 + T 11 * T 13

noncomputable def oneLeafRight_2 (H r : ℝ) : List Mono :=
   [(H ^ 2 - 2 * H * r + r ^ 2, (.z, .z, .z, .z), (.t, .z, .t, .z)),
    (- 2 * H * r + 2 * r ^ 2, (.z, .z, .o, .z), (.t, .z, .o, .z)),
    (r ^ 2 - r, (.z, .z, .t, .z), (.t, .z, .z, .z)),
    (- 2 * H * r + 2 * r ^ 2, (.o, .z, .z, .z), (.o, .z, .t, .z)),
    (2 * r ^ 2 + 2 * r, (.o, .z, .o, .z), (.o, .z, .o, .z)),
    (r ^ 2 - r, (.t, .z, .z, .z), (.z, .z, .t, .z))]

/-- Coefficient of `E 2` in `QE`. -/
def gapCoeff_3 (T : Three.Tab) : ℝ := - T 0 * T 14 + T 1 * T 11 + T 1 * T 12 + T 1 * T 13 - T 2 * T 7 - T 2 * T 10 + T 2
      * T 13 - T 3 * T 7 - T 3 * T 10 - T 3 * T 11 - T 3 * T 12 - T 3 * T 14 + T 4 * T 5 + T 4 * T 6 + T 4 * T 8 +
      T 4 * T 9 + T 4 * T 13 - T 5 * T 10 - T 5 * T 12 - T 6 * T 10 + T 6 * T 11 + T 6 * T 13 + T 6 * T 14 + T 7 *
      T 8 + T 7 * T 9 - T 7 * T 12 + 2 * T 8 * T 11 + T 8 * T 12 + T 8 * T 13 + T 8 * T 14 + T 9 * T 11 + T 10 * T
      11

noncomputable def oneLeafRight_3 (H r : ℝ) : List Mono :=
   [(- 2 * H + 2 * r, (.z, .o, .z, .o), (.t, .z, .o, .o)),
    (2 * r, (.z, .o, .z, .t), (.t, .z, .o, .z)),
    (2 * H - 2 * r, (.z, .o, .o, .z), (.t, .z, .z, .t)),
    (- 2 * r, (.z, .o, .o, .o), (.t, .z, .z, .o)),
    (2 * H - 2 * r, (.o, .z, .z, .o), (.o, .o, .o, .o)),
    (- 2 * r, (.o, .z, .z, .t), (.o, .o, .o, .z)),
    (- 2 * H + 2 * r, (.o, .z, .o, .z), (.o, .o, .z, .t)),
    (2 * r, (.o, .z, .o, .o), (.o, .o, .z, .o)),
    (2 * r, (.o, .o, .z, .o), (.o, .z, .o, .o)),
    (- 2 * r, (.o, .o, .o, .z), (.o, .z, .z, .t)),
    (- 2 * r, (.t, .z, .z, .o), (.z, .o, .o, .o)),
    (2 * r, (.t, .z, .o, .z), (.z, .o, .z, .t))]

/-- Coefficient of `E 2 * E 3` in `QE`. -/
def gapCoeff_4 (T : Three.Tab) : ℝ := - 2 * T 3 * T 14 + 2 * T 4 * T 13 - 2 * T 5 * T 14 + 2 * T 7 * T 13 + 2 * T 11 * T
      13

noncomputable def oneLeafRight_4 (H r : ℝ) : List Mono :=
   [(- 2 * H ^ 2 + 4 * H * r - 2 * r ^ 2, (.z, .z, .z, .z), (.t, .z, .o, .o)),
    (2 * H * r - 2 * r ^ 2, (.z, .z, .z, .o), (.t, .z, .o, .z)),
    (2 * H * r - 2 * r ^ 2, (.z, .z, .o, .z), (.t, .z, .z, .o)),
    (- 2 * r ^ 2 + 2 * r, (.z, .z, .o, .o), (.t, .z, .z, .z)),
    (4 * H * r - 4 * r ^ 2, (.o, .z, .z, .z), (.o, .z, .o, .o)),
    (- 2 * r ^ 2 - 2 * r, (.o, .z, .z, .o), (.o, .z, .o, .z)),
    (- 2 * r ^ 2 - 2 * r, (.o, .z, .o, .z), (.o, .z, .z, .o)),
    (- 2 * r ^ 2 + 2 * r, (.t, .z, .z, .z), (.z, .z, .o, .o))]

/-- Coefficient of `E 2 ^ 2` in `QE`. -/
def gapCoeff_5 (T : Three.Tab) : ℝ := - T 2 * T 14 - T 3 * T 14 + T 4 * T 11 + T 4 * T 12 + T 4 * T 13 - T 5 * T 14 - T 6
      * T 14 + T 7 * T 11 + T 7 * T 12 + T 7 * T 13 + T 11 ^ 2 + T 11 * T 12 + T 11 * T 13 + T 11 * T 14

noncomputable def oneLeafRight_5 (H r : ℝ) : List Mono :=
   [(H ^ 2 - 2 * H * r + r ^ 2, (.z, .z, .z, .z), (.t, .z, .z, .t)),
    (- 2 * H * r + 2 * r ^ 2, (.z, .z, .z, .o), (.t, .z, .z, .o)),
    (r ^ 2 - r, (.z, .z, .z, .t), (.t, .z, .z, .z)),
    (- 2 * H * r + 2 * r ^ 2, (.o, .z, .z, .z), (.o, .z, .z, .t)),
    (2 * r ^ 2 + 2 * r, (.o, .z, .z, .o), (.o, .z, .z, .o)),
    (r ^ 2 - r, (.t, .z, .z, .z), (.z, .z, .z, .t))]

/-- Coefficient of `E 1` in `QE`. -/
def gapCoeff_6 (T : Three.Tab) : ℝ := - T 0 * T 14 - T 1 * T 11 - T 1 * T 12 + T 1 * T 13 + T 2 * T 7 + T 2 * T 10 + T 2
      * T 13 - T 3 * T 7 - T 3 * T 10 - T 3 * T 11 - T 3 * T 12 - T 3 * T 14 + T 4 * T 5 + T 4 * T 6 + T 4 * T 8 +
      T 4 * T 9 + T 4 * T 13 + T 5 * T 10 + T 5 * T 12 + T 6 * T 10 - T 6 * T 11 + T 6 * T 13 + T 6 * T 14 + T 7 *
      T 8 - T 7 * T 9 - T 7 * T 12 + 2 * T 8 * T 10 + T 8 * T 12 + T 8 * T 13 + T 8 * T 14 - T 9 * T 11 + T 10 * T
      11

noncomputable def oneLeafRight_6 (H r : ℝ) : List Mono :=
   [(- 2 * H + 2 * r, (.z, .o, .z, .o), (.o, .o, .t, .z)),
    (2 * H - 2 * r, (.z, .o, .o, .z), (.o, .o, .o, .o)),
    (2 * r, (.z, .o, .o, .o), (.o, .o, .o, .z)),
    (- 2 * r, (.z, .o, .t, .z), (.o, .o, .z, .o)),
    (2 * r, (.z, .t, .z, .o), (.o, .z, .t, .z)),
    (- 2 * r, (.z, .t, .o, .z), (.o, .z, .o, .o)),
    (2 * H - 2 * r, (.o, .z, .z, .o), (.z, .t, .t, .z)),
    (- 2 * H + 2 * r, (.o, .z, .o, .z), (.z, .t, .o, .o)),
    (- 2 * r, (.o, .z, .o, .o), (.z, .t, .o, .z)),
    (2 * r, (.o, .z, .t, .z), (.z, .t, .z, .o)),
    (- 2 * r, (.o, .o, .z, .o), (.z, .o, .t, .z)),
    (2 * r, (.o, .o, .o, .z), (.z, .o, .o, .o))]

/-- Coefficient of `E 1 * E 3` in `QE`. -/
def gapCoeff_7 (T : Three.Tab) : ℝ := - 2 * T 1 * T 14 - 2 * T 3 * T 14 + 2 * T 4 * T 7 + 2 * T 4 * T 10 + 2 * T 4 * T 13

noncomputable def oneLeafRight_7 (H r : ℝ) : List Mono :=
   [(- 2 * H ^ 2 + 4 * H * r - 2 * r ^ 2, (.z, .z, .z, .z), (.o, .o, .t, .z)),
    (4 * H * r - 4 * r ^ 2, (.z, .z, .o, .z), (.o, .o, .o, .z)),
    (- 2 * r ^ 2 + 2 * r, (.z, .z, .t, .z), (.o, .o, .z, .z)),
    (2 * H * r - 2 * r ^ 2, (.z, .o, .z, .z), (.o, .z, .t, .z)),
    (- 2 * r ^ 2 - 2 * r, (.z, .o, .o, .z), (.o, .z, .o, .z)),
    (2 * H * r - 2 * r ^ 2, (.o, .z, .z, .z), (.z, .o, .t, .z)),
    (- 2 * r ^ 2 - 2 * r, (.o, .z, .o, .z), (.z, .o, .o, .z)),
    (- 2 * r ^ 2 + 2 * r, (.o, .o, .z, .z), (.z, .z, .t, .z))]

/-- Coefficient of `E 1 * E 2` in `QE`. -/
def gapCoeff_8 (T : Three.Tab) : ℝ := - 2 * T 3 * T 14 + 2 * T 4 * T 13 - 2 * T 7 * T 12 + 2 * T 8 * T 14 + 2 * T 10 * T
      11

noncomputable def oneLeafRight_8 (H r : ℝ) : List Mono :=
   [(2 * H ^ 2 - 4 * H * r + 2 * r ^ 2, (.z, .z, .z, .z), (.o, .o, .o, .o)),
    (- 2 * H * r + 2 * r ^ 2, (.z, .z, .z, .o), (.o, .o, .o, .z)),
    (- 2 * H * r + 2 * r ^ 2, (.z, .z, .o, .z), (.o, .o, .z, .o)),
    (2 * r ^ 2 - 2 * r, (.z, .z, .o, .o), (.o, .o, .z, .z)),
    (- 2 * H * r + 2 * r ^ 2, (.z, .o, .z, .z), (.o, .z, .o, .o)),
    (4 * r ^ 2, (.z, .o, .z, .o), (.o, .z, .o, .z)),
    (- 2 * r ^ 2 + 2 * r, (.z, .o, .o, .z), (.o, .z, .z, .o)),
    (- 2 * H * r + 2 * r ^ 2, (.o, .z, .z, .z), (.z, .o, .o, .o)),
    (- 2 * r ^ 2 + 2 * r, (.o, .z, .z, .o), (.z, .o, .o, .z)),
    (4 * r ^ 2, (.o, .z, .o, .z), (.z, .o, .z, .o)),
    (2 * r ^ 2 - 2 * r, (.o, .o, .z, .z), (.z, .z, .o, .o))]

/-- Coefficient of `E 1 * E 2 * E 3` in `QE`. -/
def gapCoeff_9 (T : Three.Tab) : ℝ := - 2 * T 7 * T 14

noncomputable def oneLeafRight_9 (H r : ℝ) : List Mono :=
   [(2 * H * r ^ 2 - 2 * H * r - 2 * r ^ 3 + 2 * r ^ 2, (.z, .z, .z, .z), (.o, .z, .o, .z)),
    (- 2 * r ^ 3 + 2 * r ^ 2, (.z, .z, .o, .z), (.o, .z, .z, .z)),
    (- 2 * r ^ 3 + 2 * r ^ 2, (.o, .z, .z, .z), (.z, .z, .o, .z))]

/-- Coefficient of `E 1 * E 2 ^ 2` in `QE`. -/
def gapCoeff_10 (T : Three.Tab) : ℝ := 2 * T 11 * T 14

noncomputable def oneLeafRight_10 (H r : ℝ) : List Mono :=
   [(- 2 * H * r ^ 2 + 2 * H * r + 2 * r ^ 3 - 2 * r ^ 2, (.z, .z, .z, .z), (.o, .z, .z, .o)),
    (2 * r ^ 3 - 2 * r ^ 2, (.z, .z, .z, .o), (.o, .z, .z, .z)),
    (2 * r ^ 3 - 2 * r ^ 2, (.o, .z, .z, .z), (.z, .z, .z, .o))]

/-- Coefficient of `E 1 ^ 2` in `QE`. -/
def gapCoeff_11 (T : Three.Tab) : ℝ := - T 1 * T 14 - T 3 * T 14 + T 4 * T 7 + T 4 * T 10 + T 4 * T 13 - T 6 * T 14 + T 7
      * T 10 + T 7 * T 12 - T 9 * T 14 + T 10 ^ 2 + T 10 * T 12 + T 10 * T 13 + T 10 * T 14 + T 12 * T 13

noncomputable def oneLeafRight_11 (H r : ℝ) : List Mono :=
   [(H ^ 2 - 2 * H * r + r ^ 2, (.z, .z, .z, .z), (.z, .t, .t, .z)),
    (- 2 * H * r + 2 * r ^ 2, (.z, .z, .o, .z), (.z, .t, .o, .z)),
    (r ^ 2 - r, (.z, .z, .t, .z), (.z, .t, .z, .z)),
    (- 2 * H * r + 2 * r ^ 2, (.z, .o, .z, .z), (.z, .o, .t, .z)),
    (2 * r ^ 2 + 2 * r, (.z, .o, .o, .z), (.z, .o, .o, .z)),
    (r ^ 2 - r, (.z, .t, .z, .z), (.z, .z, .t, .z))]

/-- Coefficient of `E 1 ^ 2 * E 2` in `QE`. -/
def gapCoeff_12 (T : Three.Tab) : ℝ := 2 * T 10 * T 14

noncomputable def oneLeafRight_12 (H r : ℝ) : List Mono :=
   [(- 2 * H * r ^ 2 + 2 * H * r + 2 * r ^ 3 - 2 * r ^ 2, (.z, .z, .z, .z), (.z, .o, .o, .z)),
    (2 * r ^ 3 - 2 * r ^ 2, (.z, .z, .o, .z), (.z, .o, .z, .z)),
    (2 * r ^ 3 - 2 * r ^ 2, (.z, .o, .z, .z), (.z, .z, .o, .z))]

/-- Coefficient of `E 1 ^ 2 * E 2 ^ 2` in `QE`. -/
def gapCoeff_13 (T : Three.Tab) : ℝ := T 14 ^ 2

noncomputable def oneLeafRight_13 (H r : ℝ) : List Mono :=
   [(r ^ 4 - 2 * r ^ 3 + r ^ 2, (.z, .z, .z, .z), (.z, .z, .z, .z))]

/-- Coefficient of `E 0` in `QE`. -/
def gapCoeff_14 (T : Three.Tab) : ℝ := - T 0 * T 14 + T 1 * T 11 + T 1 * T 12 + T 1 * T 13 - T 2 * T 7 - T 2 * T 10 + T 2
      * T 13 - T 3 * T 7 - T 3 * T 10 - T 3 * T 11 - T 3 * T 12 - T 3 * T 14 + T 4 * T 5 + T 4 * T 6 + T 4 * T 8 +
      T 4 * T 9 + T 4 * T 13 + T 5 * T 10 + T 5 * T 12 + T 6 * T 10 + T 6 * T 11 + 2 * T 6 * T 12 + T 6 * T 13 + T
      6 * T 14 - T 7 * T 8 - T 7 * T 9 + T 7 * T 12 + T 8 * T 12 + T 8 * T 13 + T 8 * T 14 - T 9 * T 11 - T 10 * T
      11

noncomputable def oneLeafRight_14 (H r : ℝ) : List Mono :=
   [(2 * H - 2 * r, (.z, .o, .z, .o), (.o, .o, .o, .o)),
    (- 2 * r, (.z, .o, .z, .t), (.o, .o, .o, .z)),
    (- 2 * H + 2 * r, (.z, .o, .o, .z), (.o, .o, .z, .t)),
    (2 * r, (.z, .o, .o, .o), (.o, .o, .z, .o)),
    (- 2 * r, (.z, .t, .z, .o), (.o, .z, .o, .o)),
    (2 * r, (.z, .t, .o, .z), (.o, .z, .z, .t)),
    (- 2 * H + 2 * r, (.o, .z, .z, .o), (.z, .t, .o, .o)),
    (2 * r, (.o, .z, .z, .t), (.z, .t, .o, .z)),
    (2 * H - 2 * r, (.o, .z, .o, .z), (.z, .t, .z, .t)),
    (- 2 * r, (.o, .z, .o, .o), (.z, .t, .z, .o)),
    (2 * r, (.o, .o, .z, .o), (.z, .o, .o, .o)),
    (- 2 * r, (.o, .o, .o, .z), (.z, .o, .z, .t))]

/-- Coefficient of `E 0 * E 3` in `QE`. -/
def gapCoeff_15 (T : Three.Tab) : ℝ := - 2 * T 3 * T 14 + 2 * T 4 * T 13 + 2 * T 6 * T 14 + 2 * T 7 * T 12 - 2 * T 10 * T
      11

noncomputable def oneLeafRight_15 (H r : ℝ) : List Mono :=
   [(2 * H ^ 2 - 4 * H * r + 2 * r ^ 2, (.z, .z, .z, .z), (.o, .o, .o, .o)),
    (- 2 * H * r + 2 * r ^ 2, (.z, .z, .z, .o), (.o, .o, .o, .z)),
    (- 2 * H * r + 2 * r ^ 2, (.z, .z, .o, .z), (.o, .o, .z, .o)),
    (2 * r ^ 2 - 2 * r, (.z, .z, .o, .o), (.o, .o, .z, .z)),
    (- 2 * H * r + 2 * r ^ 2, (.z, .o, .z, .z), (.o, .z, .o, .o)),
    (- 2 * r ^ 2 + 2 * r, (.z, .o, .z, .o), (.o, .z, .o, .z)),
    (4 * r ^ 2, (.z, .o, .o, .z), (.o, .z, .z, .o)),
    (- 2 * H * r + 2 * r ^ 2, (.o, .z, .z, .z), (.z, .o, .o, .o)),
    (4 * r ^ 2, (.o, .z, .z, .o), (.z, .o, .o, .z)),
    (- 2 * r ^ 2 + 2 * r, (.o, .z, .o, .z), (.z, .o, .z, .o)),
    (2 * r ^ 2 - 2 * r, (.o, .o, .z, .z), (.z, .z, .o, .o))]

/-- Coefficient of `E 0 * E 3 ^ 2` in `QE`. -/
def gapCoeff_16 (T : Three.Tab) : ℝ := 2 * T 7 * T 14

noncomputable def oneLeafRight_16 (H r : ℝ) : List Mono :=
   [(- 2 * H * r ^ 2 + 2 * H * r + 2 * r ^ 3 - 2 * r ^ 2, (.z, .z, .z, .z), (.o, .z, .o, .z)),
    (2 * r ^ 3 - 2 * r ^ 2, (.z, .z, .o, .z), (.o, .z, .z, .z)),
    (2 * r ^ 3 - 2 * r ^ 2, (.o, .z, .z, .z), (.z, .z, .o, .z))]

/-- Coefficient of `E 0 * E 2` in `QE`. -/
def gapCoeff_17 (T : Three.Tab) : ℝ := - 2 * T 2 * T 14 - 2 * T 3 * T 14 + 2 * T 4 * T 11 + 2 * T 4 * T 12 + 2 * T 4 * T
      13

noncomputable def oneLeafRight_17 (H r : ℝ) : List Mono :=
   [(- 2 * H ^ 2 + 4 * H * r - 2 * r ^ 2, (.z, .z, .z, .z), (.o, .o, .z, .t)),
    (4 * H * r - 4 * r ^ 2, (.z, .z, .z, .o), (.o, .o, .z, .o)),
    (- 2 * r ^ 2 + 2 * r, (.z, .z, .z, .t), (.o, .o, .z, .z)),
    (2 * H * r - 2 * r ^ 2, (.z, .o, .z, .z), (.o, .z, .z, .t)),
    (- 2 * r ^ 2 - 2 * r, (.z, .o, .z, .o), (.o, .z, .z, .o)),
    (2 * H * r - 2 * r ^ 2, (.o, .z, .z, .z), (.z, .o, .z, .t)),
    (- 2 * r ^ 2 - 2 * r, (.o, .z, .z, .o), (.z, .o, .z, .o)),
    (- 2 * r ^ 2 + 2 * r, (.o, .o, .z, .z), (.z, .z, .z, .t))]

/-- Coefficient of `E 0 * E 2 * E 3` in `QE`. -/
def gapCoeff_18 (T : Three.Tab) : ℝ := - 2 * T 11 * T 14

noncomputable def oneLeafRight_18 (H r : ℝ) : List Mono :=
   [(2 * H * r ^ 2 - 2 * H * r - 2 * r ^ 3 + 2 * r ^ 2, (.z, .z, .z, .z), (.o, .z, .z, .o)),
    (- 2 * r ^ 3 + 2 * r ^ 2, (.z, .z, .z, .o), (.o, .z, .z, .z)),
    (- 2 * r ^ 3 + 2 * r ^ 2, (.o, .z, .z, .z), (.z, .z, .z, .o))]

/-- Coefficient of `E 0 * E 1` in `QE`. -/
def gapCoeff_19 (T : Three.Tab) : ℝ := - 2 * T 3 * T 14 + 2 * T 4 * T 13 - 2 * T 9 * T 14 + 2 * T 10 * T 13 + 2 * T 12 *
      T 13

noncomputable def oneLeafRight_19 (H r : ℝ) : List Mono :=
   [(- 2 * H ^ 2 + 4 * H * r - 2 * r ^ 2, (.z, .z, .z, .z), (.z, .t, .o, .o)),
    (2 * H * r - 2 * r ^ 2, (.z, .z, .z, .o), (.z, .t, .o, .z)),
    (2 * H * r - 2 * r ^ 2, (.z, .z, .o, .z), (.z, .t, .z, .o)),
    (- 2 * r ^ 2 + 2 * r, (.z, .z, .o, .o), (.z, .t, .z, .z)),
    (4 * H * r - 4 * r ^ 2, (.z, .o, .z, .z), (.z, .o, .o, .o)),
    (- 2 * r ^ 2 - 2 * r, (.z, .o, .z, .o), (.z, .o, .o, .z)),
    (- 2 * r ^ 2 - 2 * r, (.z, .o, .o, .z), (.z, .o, .z, .o)),
    (- 2 * r ^ 2 + 2 * r, (.z, .t, .z, .z), (.z, .z, .o, .o))]

/-- Coefficient of `E 0 * E 1 * E 3` in `QE`. -/
def gapCoeff_20 (T : Three.Tab) : ℝ := - 2 * T 10 * T 14

noncomputable def oneLeafRight_20 (H r : ℝ) : List Mono :=
   [(2 * H * r ^ 2 - 2 * H * r - 2 * r ^ 3 + 2 * r ^ 2, (.z, .z, .z, .z), (.z, .o, .o, .z)),
    (- 2 * r ^ 3 + 2 * r ^ 2, (.z, .z, .o, .z), (.z, .o, .z, .z)),
    (- 2 * r ^ 3 + 2 * r ^ 2, (.z, .o, .z, .z), (.z, .z, .o, .z))]

/-- Coefficient of `E 0 * E 1 * E 2` in `QE`. -/
def gapCoeff_21 (T : Three.Tab) : ℝ := - 2 * T 12 * T 14

noncomputable def oneLeafRight_21 (H r : ℝ) : List Mono :=
   [(2 * H * r ^ 2 - 2 * H * r - 2 * r ^ 3 + 2 * r ^ 2, (.z, .z, .z, .z), (.z, .o, .z, .o)),
    (- 2 * r ^ 3 + 2 * r ^ 2, (.z, .z, .z, .o), (.z, .o, .z, .z)),
    (- 2 * r ^ 3 + 2 * r ^ 2, (.z, .o, .z, .z), (.z, .z, .z, .o))]

/-- Coefficient of `E 0 * E 1 * E 2 * E 3` in `QE`. -/
def gapCoeff_22 (T : Three.Tab) : ℝ := - 2 * T 14 ^ 2

noncomputable def oneLeafRight_22 (H r : ℝ) : List Mono :=
   [(- 2 * r ^ 4 + 4 * r ^ 3 - 2 * r ^ 2, (.z, .z, .z, .z), (.z, .z, .z, .z))]

/-- Coefficient of `E 0 ^ 2` in `QE`. -/
def gapCoeff_23 (T : Three.Tab) : ℝ := - T 2 * T 14 - T 3 * T 14 + T 4 * T 11 + T 4 * T 12 + T 4 * T 13 - T 8 * T 14 - T
      9 * T 14 + T 10 * T 11 + T 10 * T 12 + T 10 * T 13 + T 11 * T 12 + T 12 ^ 2 + T 12 * T 13 + T 12 * T 14

noncomputable def oneLeafRight_23 (H r : ℝ) : List Mono :=
   [(H ^ 2 - 2 * H * r + r ^ 2, (.z, .z, .z, .z), (.z, .t, .z, .t)),
    (- 2 * H * r + 2 * r ^ 2, (.z, .z, .z, .o), (.z, .t, .z, .o)),
    (r ^ 2 - r, (.z, .z, .z, .t), (.z, .t, .z, .z)),
    (- 2 * H * r + 2 * r ^ 2, (.z, .o, .z, .z), (.z, .o, .z, .t)),
    (2 * r ^ 2 + 2 * r, (.z, .o, .z, .o), (.z, .o, .z, .o)),
    (r ^ 2 - r, (.z, .t, .z, .z), (.z, .z, .z, .t))]

/-- Coefficient of `E 0 ^ 2 * E 3` in `QE`. -/
def gapCoeff_24 (T : Three.Tab) : ℝ := 2 * T 12 * T 14

noncomputable def oneLeafRight_24 (H r : ℝ) : List Mono :=
   [(- 2 * H * r ^ 2 + 2 * H * r + 2 * r ^ 3 - 2 * r ^ 2, (.z, .z, .z, .z), (.z, .o, .z, .o)),
    (2 * r ^ 3 - 2 * r ^ 2, (.z, .z, .z, .o), (.z, .o, .z, .z)),
    (2 * r ^ 3 - 2 * r ^ 2, (.z, .o, .z, .z), (.z, .z, .z, .o))]

/-- Coefficient of `E 0 ^ 2 * E 3 ^ 2` in `QE`. -/
def gapCoeff_25 (T : Three.Tab) : ℝ := T 14 ^ 2

noncomputable def oneLeafRight_25 (H r : ℝ) : List Mono :=
   [(r ^ 4 - 2 * r ^ 3 + r ^ 2, (.z, .z, .z, .z), (.z, .z, .z, .z))]

noncomputable def oneLeafRight (E : Fin 4 → ℝ) (H r : ℝ) : List (ℝ × List Mono) :=
  [(1, oneLeafRight_0 H r), (E 3, oneLeafRight_1 H r), (E 3 ^ 2, oneLeafRight_2 H r), (E 2, oneLeafRight_3 H r), (E 2 * E 3, oneLeafRight_4 H r), (E 2 ^ 2, oneLeafRight_5 H
      r), (E 1, oneLeafRight_6 H r), (E 1 * E 3, oneLeafRight_7 H r), (E 1 * E 2, oneLeafRight_8 H r), (E 1 * E 2 * E 3, oneLeafRight_9 H r), (E 1 * E 2 ^
      2, oneLeafRight_10 H r), (E 1 ^ 2, oneLeafRight_11 H r), (E 1 ^ 2 * E 2, oneLeafRight_12 H r), (E 1 ^ 2 * E 2 ^ 2, oneLeafRight_13 H r), (E 0, oneLeafRight_14
      H r), (E 0 * E 3, oneLeafRight_15 H r), (E 0 * E 3 ^ 2, oneLeafRight_16 H r), (E 0 * E 2, oneLeafRight_17 H r), (E 0 * E 2 * E 3, oneLeafRight_18 H
      r), (E 0 * E 1, oneLeafRight_19 H r), (E 0 * E 1 * E 3, oneLeafRight_20 H r), (E 0 * E 1 * E 2, oneLeafRight_21 H r), (E 0 * E 1 * E 2 * E
      3, oneLeafRight_22 H r), (E 0 ^ 2, oneLeafRight_23 H r), (E 0 ^ 2 * E 3, oneLeafRight_24 H r), (E 0 ^ 2 * E 3 ^ 2, oneLeafRight_25 H r)]

theorem oneLeafRight_eq (E a n : Fin 4 → ℝ) (H r : ℝ) :
    (r * (r - 1) * det4 E + (r - H) * ka E n n + r * (ka E a n + ka E n a) - dx a n * dy a n) ^ 2
      - r * (ka E a n - ka E n a) ^ 2 = evv (oneLeafRight E H r) a n := by
  simp only [oneLeafRight, evv, ev, pw, ka, dx, dy, det4, oneLeafRight_0, oneLeafRight_1, oneLeafRight_2, oneLeafRight_3, oneLeafRight_4, oneLeafRight_5, oneLeafRight_6, oneLeafRight_7, oneLeafRight_8, oneLeafRight_9, oneLeafRight_10,
      oneLeafRight_11, oneLeafRight_12, oneLeafRight_13, oneLeafRight_14, oneLeafRight_15, oneLeafRight_16, oneLeafRight_17, oneLeafRight_18, oneLeafRight_19, oneLeafRight_20, oneLeafRight_21, oneLeafRight_22, oneLeafRight_23, oneLeafRight_24, oneLeafRight_25]
  ring

theorem QE_split (E : Fin 4 → ℝ) (T : Three.Tab) : QE E T =
    1 * gapCoeff_0 T + E 3 * gapCoeff_1 T + E 3 ^ 2 * gapCoeff_2 T + E 2 * gapCoeff_3 T + E 2 * E 3 * gapCoeff_4 T + E 2 ^ 2 * gapCoeff_5 T + E 1 *
      gapCoeff_6 T + E 1 * E 3 * gapCoeff_7 T + E 1 * E 2 * gapCoeff_8 T + E 1 * E 2 * E 3 * gapCoeff_9 T + E 1 * E 2 ^ 2 * gapCoeff_10 T + E 1 ^
      2 * gapCoeff_11 T + E 1 ^ 2 * E 2 * gapCoeff_12 T + E 1 ^ 2 * E 2 ^ 2 * gapCoeff_13 T + E 0 * gapCoeff_14 T + E 0 * E 3 * gapCoeff_15 T + E
      0 * E 3 ^ 2 * gapCoeff_16 T + E 0 * E 2 * gapCoeff_17 T + E 0 * E 2 * E 3 * gapCoeff_18 T + E 0 * E 1 * gapCoeff_19 T + E 0 * E 1 * E
      3 * gapCoeff_20 T + E 0 * E 1 * E 2 * gapCoeff_21 T + E 0 * E 1 * E 2 * E 3 * gapCoeff_22 T + E 0 ^ 2 * gapCoeff_23 T + E 0 ^ 2 * E 3
      * gapCoeff_24 T + E 0 ^ 2 * E 3 ^ 2 * gapCoeff_25 T := by
  simp only [QE, det4, gapCoeff_0, gapCoeff_1, gapCoeff_2, gapCoeff_3, gapCoeff_4, gapCoeff_5, gapCoeff_6, gapCoeff_7, gapCoeff_8, gapCoeff_9, gapCoeff_10, gapCoeff_11, gapCoeff_12, gapCoeff_13,
      gapCoeff_14, gapCoeff_15, gapCoeff_16, gapCoeff_17, gapCoeff_18, gapCoeff_19, gapCoeff_20, gapCoeff_21, gapCoeff_22, gapCoeff_23, gapCoeff_24, gapCoeff_25]
  ring

end Stars
