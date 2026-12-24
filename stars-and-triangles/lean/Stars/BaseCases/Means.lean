import Stars.StarFormula.DegreeTwo
import Stars.BaseCases.NoLeaf
import ThreeVertices.TableProduct

/-!
# Tools for the base identities with one, two and three leaves

* `mean_ev`: the mean of a polynomial in the marks of two vertices, given as a list of monomials.
* `Psi_rk`: `Psi` at a state whose `B` is a sum of three matrices `n nᵀ`: a sum of squares.
* `ka`, `dx`, `dy`: the brackets `x cof(N) y'`, `det (x, x')`, `det (y, y')` of the marks.
-/

open KGW
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem one_tot_ne {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) : 1 + tot p ≠ 0 := by
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2; have h3 := hp 3
  unfold tot; positivity

/-! ## Means of polynomials given as lists -/

/-- Exponents 0, 1, 2. -/
inductive De where
  | z | o | t

/-- Power of a mark. -/
def pw : De → ℝ → ℝ
  | .z, _ => 1
  | .o, x => x
  | .t, x => x ^ 2

/-- Its mean. -/
def mo : De → ℝ → ℝ
  | .z, _ => 1
  | .o, p => p
  | .t, p => p ^ 2 + p

/-- A coefficient and the exponents of the eight marks. -/
abbrev Mono := ℝ × (De × De × De × De) × (De × De × De × De)

/-- Value of a list of monomials at the marks `n`, `m`. -/
noncomputable def ev : List Mono → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ
  | [], _, _ => 0
  | (c, (a0, a1, a2, a3), (b0, b1, b2, b3)) :: l, n, m =>
      c * ((pw a0 (n 0) * pw a1 (n 1) * pw a2 (n 2) * pw a3 (n 3)) *
        (pw b0 (m 0) * pw b1 (m 1) * pw b2 (m 2) * pw b3 (m 3))) + ev l n m

/-- Mean of the same list. -/
noncomputable def mv : List Mono → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ
  | [], _, _ => 0
  | (c, (a0, a1, a2, a3), (b0, b1, b2, b3)) :: l, p, q =>
      c * ((mo a0 (p 0) * mo a1 (p 1) * mo a2 (p 2) * mo a3 (p 3)) *
        (mo b0 (q 0) * mo b1 (q 1) * mo b2 (q 2) * mo b3 (q 3))) + mv l p q

theorem mean1_pw {p : ℝ} (hp : 0 ≤ p) (a : De) : mean1 p (pw a) = mo a p := by
  have : 1 + p ≠ 0 := by positivity
  cases a <;> simp only [mean1, pw, mo] <;> field_simp <;> ring

theorem poly_mean_lin (p : Fin 4 → ℝ) (c : ℝ) (f g : (Fin 4 → ℝ) → ℝ) :
    (mean p fun n => c * f n + g n) = c * mean p f + mean p g := by
  simp only [mean, mean1, div_eq_mul_inv]; ring

theorem mean_zero (p : Fin 4 → ℝ) : (mean p fun _ => 0) = 0 := by
  simp only [mean, mean1]; ring

theorem mean_const {p : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (c : ℝ) : (mean p fun _ => c) = c := by
  have h0 : 1 + p 0 ≠ 0 := by have := hp 0; positivity
  have h1 : 1 + p 1 ≠ 0 := by have := hp 1; positivity
  have h2 : 1 + p 2 ≠ 0 := by have := hp 2; positivity
  have h3 : 1 + p 3 ≠ 0 := by have := hp 3; positivity
  simp only [mean, mean1]; field_simp

theorem mean_mul (p : Fin 4 → ℝ) (c : ℝ) (f : (Fin 4 → ℝ) → ℝ) : (mean p fun n => c * f n) = c * mean p f := by
  simp only [mean, mean1, div_eq_mul_inv]; ring

theorem mean_mul_right (p : Fin 4 → ℝ) (c : ℝ) (f : (Fin 4 → ℝ) → ℝ) : (mean p fun n => f n * c) = mean p f * c := by
  simp only [mean, mean1, div_eq_mul_inv]; ring

theorem mean_div (p : Fin 4 → ℝ) (c : ℝ) (f : (Fin 4 → ℝ) → ℝ) : (mean p fun n => f n / c) = mean p f / c := by
  simp only [mean, mean1, div_eq_mul_inv]; ring

theorem poly_mean_sd (p : Fin 4 → ℝ) (f g h : (Fin 4 → ℝ) → ℝ) :
    (mean p f - 2 * mean p g + mean p h) / 2 = mean p fun n => (f n - 2 * g n + h n) / 2 := by
  simp only [mean, mean1, div_eq_mul_inv]; ring

theorem mean_prod (p : Fin 4 → ℝ) (f0 f1 f2 f3 : ℝ → ℝ) :
    (mean p fun n => f0 (n 0) * f1 (n 1) * f2 (n 2) * f3 (n 3)) =
      mean1 (p 0) f0 * mean1 (p 1) f1 * mean1 (p 2) f2 * mean1 (p 3) f3 := by
  simp only [mean, mean1, div_eq_mul_inv, Matrix.cons_val]; ring

theorem mean_ev {p q : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) : ∀ L : List Mono,
    (mean p fun n => mean q fun m => ev L n m) = mv L p q
  | [] => by simp only [ev, mv, mean_zero]
  | (c, (a0, a1, a2, a3), (b0, b1, b2, b3)) :: l => by
    simp only [ev, mv, poly_mean_lin, mean_mul, mean_ev hp hq l, mean_prod, mean1_pw (hq _), mean_mul_right, mean1_pw (hp _)]

/-- A sum of lists with coefficients. -/
noncomputable def evv : List (ℝ × List Mono) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ
  | [], _, _ => 0
  | (c, L) :: l, n, m => c * ev L n m + evv l n m

noncomputable def mvv : List (ℝ × List Mono) → (Fin 4 → ℝ) → (Fin 4 → ℝ) → ℝ
  | [], _, _ => 0
  | (c, L) :: l, p, q => c * mv L p q + mvv l p q

theorem mean_evv {p q : Fin 4 → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) : ∀ L : List (ℝ × List Mono),
    (mean p fun n => mean q fun m => evv L n m) = mvv L p q
  | [] => by simp only [evv, mvv, mean_zero]
  | (c, L) :: l => by simp only [evv, mvv, poly_mean_lin, mean_ev hp hq L, mean_evv hp hq l]

/-! ## Brackets -/

/-- `x cof(N) y'` for marks `v = (x, y)`, `w = (x', y')`. -/
def ka (N v w : Fin 4 → ℝ) : ℝ :=
  N 3 * (v 0 * w 2) - N 2 * (v 0 * w 3) - N 1 * (v 1 * w 2) + N 0 * (v 1 * w 3)

def dx (v w : Fin 4 → ℝ) : ℝ := v 0 * w 1 - v 1 * w 0
def dy (v w : Fin 4 → ℝ) : ℝ := v 2 * w 3 - v 3 * w 2

theorem Psi_rk (N h n1 n2 n3 : Fin 4 → ℝ) (H b1 b2 b3 : ℝ) :
    Psi ⟨N, H, h, fun i j => b1 * (n1 i * n1 j) + b2 * (n2 i * n2 j) + b3 * (n3 i * n3 j)⟩ =
      (H * det4 N + ka N h h + b1 * ka N n1 n1 + b2 * ka N n2 n2 + b3 * ka N n3 n3) ^ 2
      + b1 * (ka N h n1 - ka N n1 h) ^ 2 + b2 * (ka N h n2 - ka N n2 h) ^ 2 + b3 * (ka N h n3 - ka N n3 h) ^ 2
      + b1 * b2 * (ka N n1 n2 - ka N n2 n1) ^ 2 + b1 * b3 * (ka N n1 n3 - ka N n3 n1) ^ 2
      + b2 * b3 * (ka N n2 n3 - ka N n3 n2) ^ 2 := by
  simp only [Psi, Psi0_eq, det4, ka]
  ring

theorem poly_QE_smul (E : Fin 4 → ℝ) (c : ℝ) (T : Three.Tab) : QE E (c • T) = c ^ 2 * QE E T := by
  simp only [QE, Pi.smul_apply, smul_eq_mul]
  ring

end Stars
