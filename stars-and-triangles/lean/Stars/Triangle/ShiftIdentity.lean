import Stars.Triangle.Definitions
import Stars.Certificates.StarBound

/-!
# The shift identity for the triangle

`RT = F² + Σ c_k A_k²` with six squares, `c_k ≥ 0`. With `b_k` the same linear forms at `be = n_c × n_d` (no shift):
`F = d (det (E + R) - κ)`, `d² Θ = Σ c_k t_k t_kᵀ`, `Σ c_k b_k A_k = - ⟨E + R, v⟩ d`, so the pointwise bound is Cauchy's
inequality.
-/

open Finset Matrix
namespace Stars

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- `L = v vᵀ / δ`: the value of `sd`. -/
theorem sd_rank_one (w v : Fin 4 → ℝ) {δ κ : ℝ} (hδ : δ ≠ 0) (hv : det4 v = δ * κ) :
    sd w (fun i j => 1 / δ * (v i * v j)) = (det4 w - κ) ^ 2 + pol w v ^ 2 / δ := by
  have hκ : κ = det4 v / δ := by rw [hv]; field_simp
  rw [hκ]
  simp only [sd, sdet, det4, pol]; field_simp; ring

theorem cauchy_six {c1 c2 c3 c4 c5 c6 : ℝ} (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) (h4 : 0 ≤ c4) (h5 : 0 ≤ c5) (h6 : 0 ≤ c6)
    (a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℝ) :
    (c1 * b1 * a1 + c2 * b2 * a2 + c3 * b3 * a3 + c4 * b4 * a4 + c5 * b5 * a5 + c6 * b6 * a6) ^ 2 ≤
      (c1 * b1 ^ 2 + c2 * b2 ^ 2 + c3 * b3 ^ 2 + c4 * b4 ^ 2 + c5 * b5 ^ 2 + c6 * b6 ^ 2) *
      (c1 * a1 ^ 2 + c2 * a2 ^ 2 + c3 * a3 ^ 2 + c4 * a4 ^ 2 + c5 * a5 ^ 2 + c6 * a6 ^ 2) := by
  refine sq_le_of_form fun s t => ?_
  have h : 0 ≤ c1 * (b1 * s + a1 * t) ^ 2 + c2 * (b2 * s + a2 * t) ^ 2 + c3 * (b3 * s + a3 * t) ^ 2 + c4 * (b4 * s + a4 * t) ^ 2
      + c5 * (b5 * s + a5 * t) ^ 2 + c6 * (b6 * s + a6 * t) ^ 2 := by positivity
  exact h.trans_eq (by ring)

section Core
variable (S0 S1 S2 x y z : ℝ)

/-- The entry 14, and the entries of `d² Θ`. -/
noncomputable def dd : ℝ := S0 * S1 * S2 + x * (S0 + S1 - 1) * S2 + y * (S0 + S2 - 1) * S1 + z * (S1 + S2 - 1) * S0
  + (x * y + y * z + z * x) * (S0 + S1 + S2 - 2)

/-- The six linear forms. -/
noncomputable def b1 (j : Fin 3 → ℝ) : ℝ := (S2 + y + z) * j 2 - z * j 1 - y * j 0
noncomputable def b3 (j : Fin 3 → ℝ) : ℝ := -((S1 + x + z) * j 1) + z * j 2 + x * j 0
noncomputable def b5 (j : Fin 3 → ℝ) : ℝ := (S0 + x + y) * j 0 - y * j 2 - x * j 1

end Core

/-- `n_a × n_b` for the three inner vertices. -/
noncomputable def crs (n : Fin 3 → Fin 4 → ℝ) (a b : Fin 4) : Fin 3 → ℝ :=
  ![n 1 a * n 2 b - n 2 a * n 1 b, n 2 a * n 0 b - n 0 a * n 2 b, n 0 a * n 1 b - n 1 a * n 0 b]

/-- `d² Θ j`, from `d² Θ = Σ c_k t_k t_kᵀ`. -/
noncomputable def thj (S0 S1 S2 x y z : ℝ) (j : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x * b1 S2 y z j * (-y) + y * b3 S1 x z j * x + z * b5 S0 x y j * (S0 + x + y) + x * y * j 0,
    x * b1 S2 y z j * (-z) + y * b3 S1 x z j * (-(S1 + x + z)) + z * b5 S0 x y j * (-x) + x * z * j 1,
    x * b1 S2 y z j * (S2 + y + z) + y * b3 S1 x z j * z + z * b5 S0 x y j * (-y) + y * z * j 2]

/-- `d R` with `S i = 1 + tot (s i)`. -/
noncomputable def dR (S0 S1 S2 x y z : ℝ) (n : Fin 3 → Fin 4 → ℝ) (a c : Fin 4) : ℝ :=
  let m := x * y + y * z + z * x
  (S1 * S2 + x * S2 + y * S1 + z * (S1 + S2 - 1) + m) * (n 0 a * n 0 c) + (S0 * S2 + x * S2 + y * (S0 + S2 - 1) + z * S0 + m) * (n 1 a * n 1 c)
    + (S0 * S1 + x * (S0 + S1 - 1) + y * S1 + z * S0 + m) * (n 2 a * n 2 c) + (x * S2 + m) * (n 0 a * n 1 c + n 1 a * n 0 c)
    + (y * S1 + m) * (n 0 a * n 2 c + n 2 a * n 0 c) + (z * S0 + m) * (n 1 a * n 2 c + n 2 a * n 1 c)

/-- The three shifts. -/
noncomputable def k1 (n : Fin 3 → Fin 4 → ℝ) : ℝ := kk (cross (n 2)) (n 0) (n 1)
noncomputable def k3 (n : Fin 3 → Fin 4 → ℝ) : ℝ := kk (cross (n 1)) (n 0) (n 2)
noncomputable def k5 (n : Fin 3 → Fin 4 → ℝ) : ℝ := kk (cross (n 0)) (n 1) (n 2)

/-- `J(e)`. -/
noncomputable def JJ (n : Fin 3 → Fin 4 → ℝ) (e : Fin 4 → ℝ) : Fin 3 → ℝ := ![kk e (n 1) (n 2), kk e (n 2) (n 0), kk e (n 0) (n 1)]

/-- The shift identity, a polynomial identity with about 11,000 terms. -/
def tri_shift_st : Prop := ∀ (S0 S1 S2 x y z : ℝ) (n : Fin 3 → Fin 4 → ℝ),
  dd S0 S1 S2 x y z * (x * b1 S2 y z (crs n 2 3) * k1 n + y * b3 S1 x z (crs n 2 3) * k3 n + z * b5 S0 x y (crs n 2 3) * k5 n) =
    ∑ i, thj S0 S1 S2 x y z (crs n 2 3) i *
      JJ n ![dR S0 S1 S2 x y z n 0 2, dR S0 S1 S2 x y z n 0 3, dR S0 S1 S2 x y z n 1 2, dR S0 S1 S2 x y z n 1 3] i

theorem tri_shift_pf : tri_shift_st := by
  intro S0 S1 S2 x y z n
  simp only [Fin.sum_univ_three, thj, JJ, dd, dR, k1, k3, k5, b1, b3, b5, crs, kk, pol, cross, Matrix.cons_val]
  ring

end Stars
