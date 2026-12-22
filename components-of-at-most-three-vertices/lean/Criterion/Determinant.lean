import Criterion.Defs

/-!
# The quintic as the determinant of a Hermitian matrix

* `omegaCore_homog`, `phi_eq_omegaRat`: `Phi(T) = Z^5 * omegaRat(normalised coordinates)`, without square roots.
* `omegaForm_eq_omegaRat`: the same identity with the square roots `B_i`, `h`; this is formula (5.1) of the paper.
* `det_Dmat`: `det D = g * Omega/4` when `g^2 + h^2 = 1` (Lemma 5.1 of the paper).
-/

namespace KGW

open Complex

section Homog

variable {K : Type*} [Field K] [CharZero K]

theorem omegaCore_homog (Z a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : K) :
    omegaCore Z (Z * a1) (Z * a2) (Z * a3) (Z * a4) (Z * a5) (Z * a6) (Z * a7) (Z * a8) (Z * a9)
      (Z * a10) (Z * a11) (Z * a12) (Z * a13) (Z * a14)
      = Z ^ 6 * omegaCore 1 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 := by
  simp only [omegaCore]; ring

set_option maxRecDepth 20000 in
/-- The rational form: at `Z = 1`, `o` equals four times the form of (5.1) with all square roots cleared. -/
theorem omegaCore_one (p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 w f1 f2 f3 : K) :
    omegaCore 1 p01 p02 p03 p12 p13 p23 h0 h1 h2 h3 w f1 f2 f3
      = omegaRat p23 p13 p12 h0 p01 p02 p03 h1 h2 h3
          (Cof (p23 * p01) (p13 * p02) (p12 * p03) w f1 f2 f3 (p23 * p01) f1)
          (Cof (p23 * p01) (p13 * p02) (p12 * p03) w f1 f2 f3 (p13 * p02) f2)
          (Cof (p23 * p01) (p13 * p02) (p12 * p03) w f1 f2 f3 (p12 * p03) f3) := by
  simp only [omegaCore, omegaRat, Cof]; ring

set_option maxRecDepth 20000 in
/-- `Phi(T) = Z^5 * omegaRat` of the normalised coordinates (star = terminal 0). -/
theorem phi_eq_omegaRat (T : Table K) (hZ : Zt T ≠ 0) :
    phi T = Zt T ^ 5 * omegaRat (np1 T) (np2 T) (np3 T) (nq T) (nx1 T) (nx2 T) (nx3 T)
      (nH1 T) (nH2 T) (nH3 T) (nC1 T) (nC2 T) (nC3 T) := by
  have key : omega T = Zt T ^ 6 * omegaCore 1 (P01 T / Zt T) (P02 T / Zt T) (P03 T / Zt T)
      (P12 T / Zt T) (P13 T / Zt T) (P23 T / Zt T) (H0 T / Zt T) (H1 T / Zt T) (H2 T / Zt T)
      (H3 T / Zt T) (Wt T / Zt T) (F1 T / Zt T) (F2 T / Zt T) (F3 T / Zt T) := by
    rw [← omegaCore_homog]
    simp only [omega, mul_div_cancel₀ _ hZ]
  rw [phi, key, omegaCore_one]
  simp only [np1, np2, np3, nq, nx1, nx2, nx3, nH1, nH2, nH3, nC1, nC2, nC3, nu1, nu2, nu3,
    nW, nF1, nF2, nF3]
  field_simp

end Homog

section Sqrt

/-- Formula (5.1) of the paper: with `p_i = s_i^2`, `B_i = H_i s_j s_k / s_i`, `h = q / (s1 s2 s3)`,
four times `omegaForm u B C h` is the cleared rational form. -/
theorem omegaForm_eq_omegaRat (s1 s2 s3 q x1 x2 x3 H1 H2 H3 c1 c2 c3 : ℝ)
    (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (h3 : s3 ≠ 0) :
    4 * omegaForm ![s1 ^ 2 * x1, s2 ^ 2 * x2, s3 ^ 2 * x3]
        ![H1 * (s2 * s3 / s1), H2 * (s3 * s1 / s2), H3 * (s1 * s2 / s3)] ![c1, c2, c3]
        (q / (s1 * s2 * s3))
      = omegaRat (s1 ^ 2) (s2 ^ 2) (s3 ^ 2) q x1 x2 x3 H1 H2 H3 c1 c2 c3 := by
  simp only [omegaForm, omegaRat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

end Sqrt

section Det

theorem Dmat_isHermitian (a b c : Fin 3 → ℝ) (g h : ℝ) : (Dmat a b c g h).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Dmat, Matrix.conjTranspose_apply]

/-- `det D = g * Omega/4` whenever `g^2 + h^2 = 1`, with the convention
`D_23 = (g + i h) z_1`, `D_31 = z_2`, `D_12 = z_3`. -/
theorem det_Dmat (a b c : Fin 3 → ℝ) (g h : ℝ) (hgh : g ^ 2 + h ^ 2 = 1) :
    (Dmat a b c g h).det = ((g * omegaForm a b c h : ℝ) : ℂ) := by
  rw [Matrix.det_fin_three]
  apply Complex.ext
  · rw [Complex.ofReal_re]
    simp [Dmat, zc, omegaForm, Complex.mul_re, Complex.mul_im]
    linear_combination (g * (a 0 * a 1 * a 2 - a 0 * b 0 ^ 2 * g ^ 2 - a 0 * b 0 ^ 2 * h ^ 2
      - a 0 * b 0 ^ 2 - 2 * a 0 * b 0 * c 0 * h - a 0 * c 0 ^ 2 - a 1 * b 1 ^ 2 - a 2 * b 2 ^ 2
      - 4 * b 0 * b 1 * b 2 * h - 2 * b 0 * b 1 * c 2 - 2 * b 0 * b 2 * c 1
      - 2 * b 1 * b 2 * c 0)) * hgh
  · rw [Complex.ofReal_im]
    simp [Dmat, zc, Complex.mul_re, Complex.mul_im]
    ring

/-- The `2 x 2` principal minor on rows/columns `j, k` (index `i` of the off-diagonal `z_i`). -/
theorem minor_Dmat_12 (a b c : Fin 3 → ℝ) (g h : ℝ) (hgh : g ^ 2 + h ^ 2 = 1) :
    Dmat a b c g h 1 1 * Dmat a b c g h 2 2 - Dmat a b c g h 1 2 * Dmat a b c g h 2 1
      = (((1 - h ^ 2) * a 1 * a 2 - (c 0 ^ 2 + 2 * h * b 0 * c 0 + b 0 ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    simp [Dmat, zc, Complex.mul_re, Complex.mul_im]
    linear_combination (a 1 * a 2 - b 0 ^ 2 * g ^ 2 - b 0 ^ 2 * h ^ 2 - b 0 ^ 2
      - 2 * b 0 * c 0 * h - c 0 ^ 2) * hgh
  · rw [Complex.ofReal_im]
    simp [Dmat, zc, Complex.mul_re, Complex.mul_im]
    ring

theorem minor_Dmat_02 (a b c : Fin 3 → ℝ) (g h : ℝ) (hgh : g ^ 2 + h ^ 2 = 1) :
    Dmat a b c g h 0 0 * Dmat a b c g h 2 2 - Dmat a b c g h 0 2 * Dmat a b c g h 2 0
      = (((1 - h ^ 2) * a 0 * a 2 - (c 1 ^ 2 + 2 * h * b 1 * c 1 + b 1 ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    simp [Dmat, zc, Complex.mul_re, Complex.mul_im]
    linear_combination (a 0 * a 2 - b 1 ^ 2) * hgh
  · rw [Complex.ofReal_im]
    simp [Dmat, zc, Complex.mul_re, Complex.mul_im]
    ring

theorem minor_Dmat_01 (a b c : Fin 3 → ℝ) (g h : ℝ) (hgh : g ^ 2 + h ^ 2 = 1) :
    Dmat a b c g h 0 0 * Dmat a b c g h 1 1 - Dmat a b c g h 0 1 * Dmat a b c g h 1 0
      = (((1 - h ^ 2) * a 0 * a 1 - (c 2 ^ 2 + 2 * h * b 2 * c 2 + b 2 ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [Complex.ofReal_re]
    simp [Dmat, zc, Complex.mul_re, Complex.mul_im]
    linear_combination (a 0 * a 1 - b 2 ^ 2) * hgh
  · rw [Complex.ofReal_im]
    simp [Dmat, zc, Complex.mul_re, Complex.mul_im]
    ring

end Det

/-- An identity for the minors: `m * minor_i = (m - q^2)(u_j u_k - C_i^2) - (m v_i + q C_i)^2`. -/
theorem minorRat_identity (m q uj uk ci vi : ℝ) (hm : m ≠ 0) :
    m * minorRat m q uj uk ci vi = (m - q ^ 2) * (uj * uk - ci ^ 2) - (m * vi + q * ci) ^ 2 := by
  simp only [minorRat]; field_simp; ring

end KGW
