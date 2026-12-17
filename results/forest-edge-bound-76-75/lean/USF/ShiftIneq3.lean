import Mathlib
import USF.ShiftIneq4

/-!
# Inequality (3) of the 76/75 note (Section 5)

Shift `S = diag(-x, -y, 0, 0) + τ V V^T`, `V = (-x, -y, 1, 1)`, `τ = m/(1 + mL)`, `L = x + y - 2`,
written as `diag t + ∑ κ_k L_k` (`κ = -S` off the diagonal, `t` = row sums of `S`). With
`x = α(L+2)`, `y = (1-α)(L+2)`, `(1+mL)^2` times the Rayleigh difference is `c2 L^2 + c1 L + c0`
with `c2 = rhs3 - lhs3`; letting `L → ∞` gives (3): `lhs3 ≤ rhs3` for every real `α` and `m ≥ 0`.
Homogenised: the `1` of the note is `D = W(a|b|c|d)`; `r0 = W(ac|b|d) + W(ad|b|c)`.

The identity behind the limit is split by powers of `L`: `G3Lc..V3Lc` give the coefficients
`g3c*, h3c*, k3c*, v3c*`; `cub3` (the `L^3` coefficient vanishes) and `lead3` (the `L^2` coefficient
is `rhs3 - lhs3`) are the only heavy `ring` calls. In `lead3`, `P03` must be unfolded before `DD3`,
which occurs inside it.
-/

open Finset Function

namespace USF

/-- Pair weights of the shift. -/
noncomputable def κ3 (x y τ : ℝ) : Fin 6 → ℝ := ![-τ * x * y, -τ, τ * x, τ * x, τ * y, τ * y]
/-- Diagonal of the shift (row sums). -/
noncomputable def t3 (x y τ : ℝ) : Fin 4 → ℝ :=
  ![-x + τ * x * (x + y - 2), -y + τ * y * (x + y - 2), -τ * (x + y - 2), -τ * (x + y - 2)]

noncomputable def DD3 (W : Finset (Fin 6) → ℝ) (m : ℝ) : ℝ :=
  uW W + W (∅) - m * (uW W + 3 * W (∅))
noncomputable def Q3 (W : Finset (Fin 6) → ℝ) (m : ℝ) : ℝ :=
  (1 - 2 * m) * AW W + m ^ 2 * (uW W - W (∅))
noncomputable def P03 (W : Finset (Fin 6) → ℝ) (m : ℝ) : ℝ :=
  (W (∅) - uW W - 8 * m * W (∅)) * AW W + 4 * W (insert 1 ∅) * m * DD3 W m + 2 * m * (uW W + W (∅)) ^ 2
    - m ^ 2 * (uW W - W (∅)) ^ 2
noncomputable def lhs3 (W : Finset (Fin 6) → ℝ) (m : ℝ) : ℝ := nW W * (1 + m) * DD3 W m
noncomputable def rhs3 (W : Finset (Fin 6) → ℝ) (m α : ℝ) : ℝ :=
  BW W * (AW W - m ^ 2 * (uW W + 3 * W (∅)))
    + Q3 W m * (W (insert 0 ∅) + (uW W - (W (insert 2 ∅) + W (insert 3 ∅))) * α + (W (∅) + (W (insert 2 ∅) + W (insert 3 ∅))) * (1 - α))
    + P03 W m * α * (1 - α)

/-- Coefficients in `L` of `G3, H3, K3, V3` at `x = α(L+2)`, `y = (1-α)(L+2)`. -/
noncomputable def g3c0 (W : Finset (Fin 6) → ℝ) (m α : ℝ) : ℝ :=
  -W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅)))))) - W (insert 0 (insert 2 (insert 4 ∅))) + 4*W (insert 3 ∅)*α^2*m - 4*W (insert 3 ∅)*α^2 - 6*W (insert 3 ∅)*α*m + 4*W (insert 3 ∅)*α + 2*W (insert 3 ∅)*m - W (insert 3 ∅) + 4*W (insert 4 ∅)*α^2*m - 4*W (insert 4 ∅)*α^2 - 2*W (insert 4 ∅)*α*m + 4*W (insert 4 ∅)*α - W (insert 4 ∅) + 4*W (insert 5 ∅)*α^2*m - 4*W (insert 5 ∅)*α^2 - 2*W (insert 5 ∅)*α*m + 4*W (insert 5 ∅)*α - W (insert 5 ∅) - 4*W (insert 1 ∅)*α^2 + 4*W (insert 1 ∅)*α - W (insert 1 ∅) + 8*W (∅)*α^2*m - 4*W (∅)*α^2 - 8*W (∅)*α*m + 4*W (∅)*α + 2*W (∅)*m - W (∅) - W (insert 0 (insert 3 (insert 5 ∅))) - 4*W (insert 1 (insert 2 (insert 3 ∅)))*α^2 + 4*W (insert 1 (insert 2 (insert 3 ∅)))*α - W (insert 1 (insert 2 (insert 3 ∅))) - 4*W (insert 1 (insert 4 (insert 5 ∅)))*α^2 + 4*W (insert 1 (insert 4 (insert 5 ∅)))*α - W (insert 1 (insert 4 (insert 5 ∅))) - W (insert 0 (insert 1 ∅)) - 4*W (insert 2 (insert 5 ∅))*α^2 + 4*W (insert 2 (insert 5 ∅))*α - W (insert 2 (insert 5 ∅)) - 4*W (insert 3 (insert 4 ∅))*α^2 + 4*W (insert 3 (insert 4 ∅))*α - W (insert 3 (insert 4 ∅)) + 2*W (insert 0 ∅)*m - W (insert 0 ∅) + 4*W (insert 2 ∅)*α^2*m - 4*W (insert 2 ∅)*α^2 - 6*W (insert 2 ∅)*α*m + 4*W (insert 2 ∅)*α + 2*W (insert 2 ∅)*m - W (insert 2 ∅)

noncomputable def g3c1 (W : Finset (Fin 6) → ℝ) (m α : ℝ) : ℝ :=
  -W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅))))))*m - W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅)))))) - W (insert 0 (insert 2 (insert 4 ∅))) + 4*W (insert 3 ∅)*α^2*m - 4*W (insert 3 ∅)*α^2 - 5*W (insert 3 ∅)*α*m + 4*W (insert 3 ∅)*α + W (insert 3 ∅)*m - W (insert 3 ∅) + 4*W (insert 4 ∅)*α^2*m - 4*W (insert 4 ∅)*α^2 - 3*W (insert 4 ∅)*α*m + 4*W (insert 4 ∅)*α - W (insert 4 ∅) + 4*W (insert 5 ∅)*α^2*m - 4*W (insert 5 ∅)*α^2 - 3*W (insert 5 ∅)*α*m + 4*W (insert 5 ∅)*α - W (insert 5 ∅) - 4*W (insert 1 ∅)*α^2 + 4*W (insert 1 ∅)*α - W (insert 1 ∅)*m - W (insert 1 ∅) + 8*W (∅)*α^2*m - 4*W (∅)*α^2 - 8*W (∅)*α*m + 4*W (∅)*α + W (∅)*m - W (∅) - W (insert 0 (insert 3 (insert 5 ∅))) - 4*W (insert 1 (insert 2 (insert 3 ∅)))*α^2 + 4*W (insert 1 (insert 2 (insert 3 ∅)))*α - W (insert 1 (insert 2 (insert 3 ∅)))*m - W (insert 1 (insert 2 (insert 3 ∅))) - 4*W (insert 1 (insert 4 (insert 5 ∅)))*α^2 + 4*W (insert 1 (insert 4 (insert 5 ∅)))*α - W (insert 1 (insert 4 (insert 5 ∅)))*m - W (insert 1 (insert 4 (insert 5 ∅))) - W (insert 0 (insert 1 ∅))*m - W (insert 0 (insert 1 ∅)) - 4*W (insert 2 (insert 5 ∅))*α^2 + 4*W (insert 2 (insert 5 ∅))*α - W (insert 2 (insert 5 ∅)) - 4*W (insert 3 (insert 4 ∅))*α^2 + 4*W (insert 3 (insert 4 ∅))*α - W (insert 3 (insert 4 ∅)) + W (insert 0 ∅)*m - W (insert 0 ∅) + 4*W (insert 2 ∅)*α^2*m - 4*W (insert 2 ∅)*α^2 - 5*W (insert 2 ∅)*α*m + 4*W (insert 2 ∅)*α + W (insert 2 ∅)*m - W (insert 2 ∅)

noncomputable def g3c2 (W : Finset (Fin 6) → ℝ) (m α : ℝ) : ℝ :=
  W (insert 3 ∅)*α^2*m - W (insert 3 ∅)*α^2 - W (insert 3 ∅)*α*m + W (insert 3 ∅)*α + W (insert 4 ∅)*α^2*m - W (insert 4 ∅)*α^2 - W (insert 4 ∅)*α*m + W (insert 4 ∅)*α + W (insert 5 ∅)*α^2*m - W (insert 5 ∅)*α^2 - W (insert 5 ∅)*α*m + W (insert 5 ∅)*α - W (insert 1 ∅)*α^2 + W (insert 1 ∅)*α + 2*W (∅)*α^2*m - W (∅)*α^2 - 2*W (∅)*α*m + W (∅)*α - W (insert 1 (insert 2 (insert 3 ∅)))*α^2 + W (insert 1 (insert 2 (insert 3 ∅)))*α - W (insert 1 (insert 4 (insert 5 ∅)))*α^2 + W (insert 1 (insert 4 (insert 5 ∅)))*α - W (insert 2 (insert 5 ∅))*α^2 + W (insert 2 (insert 5 ∅))*α - W (insert 3 (insert 4 ∅))*α^2 + W (insert 3 (insert 4 ∅))*α + W (insert 2 ∅)*α^2*m - W (insert 2 ∅)*α^2 - W (insert 2 ∅)*α*m + W (insert 2 ∅)*α

noncomputable def h3c0 (W : Finset (Fin 6) → ℝ) (m α : ℝ) : ℝ :=
  W (insert 3 ∅)*m + W (insert 4 ∅)*m + W (insert 5 ∅)*m + 4*W (insert 1 ∅)*m + 4*W (∅)*m + W (insert 2 ∅)*m

noncomputable def h3c1 (W : Finset (Fin 6) → ℝ) (m α : ℝ) : ℝ :=
  W (insert 3 ∅)*m - W (insert 3 ∅) + W (insert 4 ∅)*m - W (insert 4 ∅) + W (insert 5 ∅)*m - W (insert 5 ∅) - W (insert 1 ∅) + 2*W (∅)*m - W (∅) - W (insert 1 (insert 2 (insert 3 ∅))) - W (insert 1 (insert 4 (insert 5 ∅))) - W (insert 2 (insert 5 ∅)) - W (insert 3 (insert 4 ∅)) + W (insert 2 ∅)*m - W (insert 2 ∅)

noncomputable def h3c2 (W : Finset (Fin 6) → ℝ) (m α : ℝ) : ℝ :=
  0

noncomputable def k3c0 (W : Finset (Fin 6) → ℝ) (m α : ℝ) : ℝ :=
  4*W (insert 3 ∅)*α^2*m - 4*W (insert 3 ∅)*α^2 - 8*W (insert 3 ∅)*α*m + 6*W (insert 3 ∅)*α + 4*W (insert 3 ∅)*m - 2*W (insert 3 ∅) + 4*W (insert 4 ∅)*α^2*m - 4*W (insert 4 ∅)*α^2 + 2*W (insert 4 ∅)*α + 4*W (insert 5 ∅)*α^2*m - 4*W (insert 5 ∅)*α^2 + 2*W (insert 5 ∅)*α + 16*W (∅)*α^2*m - 8*W (∅)*α^2 - 16*W (∅)*α*m + 8*W (∅)*α + 4*W (∅)*m - 2*W (∅) + 4*W (insert 0 ∅)*m - 2*W (insert 0 ∅) + 4*W (insert 2 ∅)*α^2*m - 4*W (insert 2 ∅)*α^2 - 8*W (insert 2 ∅)*α*m + 6*W (insert 2 ∅)*α + 4*W (insert 2 ∅)*m - 2*W (insert 2 ∅)

noncomputable def k3c1 (W : Finset (Fin 6) → ℝ) (m α : ℝ) : ℝ :=
  -W (insert 0 (insert 2 (insert 4 ∅))) + 4*W (insert 3 ∅)*α^2*m - 4*W (insert 3 ∅)*α^2 - 6*W (insert 3 ∅)*α*m + 5*W (insert 3 ∅)*α + 2*W (insert 3 ∅)*m - 2*W (insert 3 ∅) + 4*W (insert 4 ∅)*α^2*m - 4*W (insert 4 ∅)*α^2 - 2*W (insert 4 ∅)*α*m + 3*W (insert 4 ∅)*α - W (insert 4 ∅) + 4*W (insert 5 ∅)*α^2*m - 4*W (insert 5 ∅)*α^2 - 2*W (insert 5 ∅)*α*m + 3*W (insert 5 ∅)*α - W (insert 5 ∅) + 16*W (∅)*α^2*m - 8*W (∅)*α^2 - 16*W (∅)*α*m + 8*W (∅)*α + 2*W (∅)*m - 2*W (∅) - W (insert 0 (insert 3 (insert 5 ∅))) - W (insert 2 (insert 5 ∅)) - W (insert 3 (insert 4 ∅)) + 2*W (insert 0 ∅)*m - 2*W (insert 0 ∅) + 4*W (insert 2 ∅)*α^2*m - 4*W (insert 2 ∅)*α^2 - 6*W (insert 2 ∅)*α*m + 5*W (insert 2 ∅)*α + 2*W (insert 2 ∅)*m - 2*W (insert 2 ∅)

noncomputable def k3c2 (W : Finset (Fin 6) → ℝ) (m α : ℝ) : ℝ :=
  W (insert 3 ∅)*α^2*m - W (insert 3 ∅)*α^2 - W (insert 3 ∅)*α*m + W (insert 3 ∅)*α + W (insert 4 ∅)*α^2*m - W (insert 4 ∅)*α^2 - W (insert 4 ∅)*α*m + W (insert 4 ∅)*α + W (insert 5 ∅)*α^2*m - W (insert 5 ∅)*α^2 - W (insert 5 ∅)*α*m + W (insert 5 ∅)*α + 4*W (∅)*α^2*m - 2*W (∅)*α^2 - 4*W (∅)*α*m + 2*W (∅)*α + W (insert 2 ∅)*α^2*m - W (insert 2 ∅)*α^2 - W (insert 2 ∅)*α*m + W (insert 2 ∅)*α

noncomputable def v3c0 (W : Finset (Fin 6) → ℝ) (m α : ℝ) : ℝ :=
  W (insert 3 ∅) + W (insert 4 ∅) + W (insert 5 ∅) + 8*W (∅)*m + W (insert 2 ∅)

noncomputable def v3c1 (W : Finset (Fin 6) → ℝ) (m α : ℝ) : ℝ :=
  W (insert 3 ∅)*m - W (insert 3 ∅) + W (insert 4 ∅)*m - W (insert 4 ∅) + W (insert 5 ∅)*m - W (insert 5 ∅) + 4*W (∅)*m - 2*W (∅) + W (insert 2 ∅)*m - W (insert 2 ∅)

noncomputable def v3c2 (W : Finset (Fin 6) → ℝ) (m α : ℝ) : ℝ :=
  0

/-- The four coefficients of `(1 + mL) P(p, q)` ((2) of the note, in `x, y, m`). -/
noncomputable def G3 (W : Finset (Fin 6) → ℝ) (x y m : ℝ) : ℝ :=
  -W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅))))))*m*x - W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅))))))*m*y + 2*W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅))))))*m - W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅))))))*x - W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅))))))*y + W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅)))))) - W (insert 0 (insert 2 (insert 4 ∅)))*x - W (insert 0 (insert 2 (insert 4 ∅)))*y + W (insert 0 (insert 2 (insert 4 ∅))) - W (insert 3 ∅)*m*x*y + W (insert 3 ∅)*m*y + W (insert 3 ∅)*x*y - W (insert 3 ∅)*x - W (insert 3 ∅)*y + W (insert 3 ∅) - W (insert 4 ∅)*m*x*y + W (insert 4 ∅)*m*x + W (insert 4 ∅)*x*y - W (insert 4 ∅)*x - W (insert 4 ∅)*y + W (insert 4 ∅) - W (insert 5 ∅)*m*x*y + W (insert 5 ∅)*m*x + W (insert 5 ∅)*x*y - W (insert 5 ∅)*x - W (insert 5 ∅)*y + W (insert 5 ∅) - W (insert 1 ∅)*m*x - W (insert 1 ∅)*m*y + 2*W (insert 1 ∅)*m + W (insert 1 ∅)*x*y - W (insert 1 ∅)*x - W (insert 1 ∅)*y + W (insert 1 ∅) - 2*W (∅)*m*x*y + W (∅)*m*x + W (∅)*m*y + W (∅)*x*y - W (∅)*x - W (∅)*y + W (∅) - W (insert 0 (insert 3 (insert 5 ∅)))*x - W (insert 0 (insert 3 (insert 5 ∅)))*y + W (insert 0 (insert 3 (insert 5 ∅))) - W (insert 1 (insert 2 (insert 3 ∅)))*m*x - W (insert 1 (insert 2 (insert 3 ∅)))*m*y + 2*W (insert 1 (insert 2 (insert 3 ∅)))*m + W (insert 1 (insert 2 (insert 3 ∅)))*x*y - W (insert 1 (insert 2 (insert 3 ∅)))*x - W (insert 1 (insert 2 (insert 3 ∅)))*y + W (insert 1 (insert 2 (insert 3 ∅))) - W (insert 1 (insert 4 (insert 5 ∅)))*m*x - W (insert 1 (insert 4 (insert 5 ∅)))*m*y + 2*W (insert 1 (insert 4 (insert 5 ∅)))*m + W (insert 1 (insert 4 (insert 5 ∅)))*x*y - W (insert 1 (insert 4 (insert 5 ∅)))*x - W (insert 1 (insert 4 (insert 5 ∅)))*y + W (insert 1 (insert 4 (insert 5 ∅))) - W (insert 0 (insert 1 ∅))*m*x - W (insert 0 (insert 1 ∅))*m*y + 2*W (insert 0 (insert 1 ∅))*m - W (insert 0 (insert 1 ∅))*x - W (insert 0 (insert 1 ∅))*y + W (insert 0 (insert 1 ∅)) + W (insert 2 (insert 5 ∅))*x*y - W (insert 2 (insert 5 ∅))*x - W (insert 2 (insert 5 ∅))*y + W (insert 2 (insert 5 ∅)) + W (insert 3 (insert 4 ∅))*x*y - W (insert 3 (insert 4 ∅))*x - W (insert 3 (insert 4 ∅))*y + W (insert 3 (insert 4 ∅)) + W (insert 0 ∅)*m*x + W (insert 0 ∅)*m*y - W (insert 0 ∅)*x - W (insert 0 ∅)*y + W (insert 0 ∅) - W (insert 2 ∅)*m*x*y + W (insert 2 ∅)*m*y + W (insert 2 ∅)*x*y - W (insert 2 ∅)*x - W (insert 2 ∅)*y + W (insert 2 ∅)
noncomputable def H3 (W : Finset (Fin 6) → ℝ) (x y m : ℝ) : ℝ :=
  W (insert 3 ∅)*m*x + W (insert 3 ∅)*m*y - W (insert 3 ∅)*m - W (insert 3 ∅)*x - W (insert 3 ∅)*y + 2*W (insert 3 ∅) + W (insert 4 ∅)*m*x + W (insert 4 ∅)*m*y - W (insert 4 ∅)*m - W (insert 4 ∅)*x - W (insert 4 ∅)*y + 2*W (insert 4 ∅) + W (insert 5 ∅)*m*x + W (insert 5 ∅)*m*y - W (insert 5 ∅)*m - W (insert 5 ∅)*x - W (insert 5 ∅)*y + 2*W (insert 5 ∅) + 4*W (insert 1 ∅)*m - W (insert 1 ∅)*x - W (insert 1 ∅)*y + 2*W (insert 1 ∅) + 2*W (∅)*m*x + 2*W (∅)*m*y - W (∅)*x - W (∅)*y + 2*W (∅) - W (insert 1 (insert 2 (insert 3 ∅)))*x - W (insert 1 (insert 2 (insert 3 ∅)))*y + 2*W (insert 1 (insert 2 (insert 3 ∅))) - W (insert 1 (insert 4 (insert 5 ∅)))*x - W (insert 1 (insert 4 (insert 5 ∅)))*y + 2*W (insert 1 (insert 4 (insert 5 ∅))) - W (insert 2 (insert 5 ∅))*x - W (insert 2 (insert 5 ∅))*y + 2*W (insert 2 (insert 5 ∅)) - W (insert 3 (insert 4 ∅))*x - W (insert 3 (insert 4 ∅))*y + 2*W (insert 3 (insert 4 ∅)) + W (insert 2 ∅)*m*x + W (insert 2 ∅)*m*y - W (insert 2 ∅)*m - W (insert 2 ∅)*x - W (insert 2 ∅)*y + 2*W (insert 2 ∅)
noncomputable def K3 (W : Finset (Fin 6) → ℝ) (x y m : ℝ) : ℝ :=
  -W (insert 0 (insert 2 (insert 4 ∅)))*x - W (insert 0 (insert 2 (insert 4 ∅)))*y + 2*W (insert 0 (insert 2 (insert 4 ∅))) - W (insert 3 ∅)*m*x*y + 2*W (insert 3 ∅)*m*y + W (insert 3 ∅)*x*y - W (insert 3 ∅)*x - 2*W (insert 3 ∅)*y + 2*W (insert 3 ∅) - W (insert 4 ∅)*m*x*y + 2*W (insert 4 ∅)*m*x + W (insert 4 ∅)*x*y - 2*W (insert 4 ∅)*x - W (insert 4 ∅)*y + 2*W (insert 4 ∅) - W (insert 5 ∅)*m*x*y + 2*W (insert 5 ∅)*m*x + W (insert 5 ∅)*x*y - 2*W (insert 5 ∅)*x - W (insert 5 ∅)*y + 2*W (insert 5 ∅) - 4*W (∅)*m*x*y + 2*W (∅)*m*x + 2*W (∅)*m*y + 2*W (∅)*x*y - 2*W (∅)*x - 2*W (∅)*y + 2*W (∅) - W (insert 0 (insert 3 (insert 5 ∅)))*x - W (insert 0 (insert 3 (insert 5 ∅)))*y + 2*W (insert 0 (insert 3 (insert 5 ∅))) - W (insert 2 (insert 5 ∅))*x - W (insert 2 (insert 5 ∅))*y + 2*W (insert 2 (insert 5 ∅)) - W (insert 3 (insert 4 ∅))*x - W (insert 3 (insert 4 ∅))*y + 2*W (insert 3 (insert 4 ∅)) + 2*W (insert 0 ∅)*m*x + 2*W (insert 0 ∅)*m*y - 2*W (insert 0 ∅)*x - 2*W (insert 0 ∅)*y + 2*W (insert 0 ∅) - W (insert 2 ∅)*m*x*y + 2*W (insert 2 ∅)*m*y + W (insert 2 ∅)*x*y - W (insert 2 ∅)*x - 2*W (insert 2 ∅)*y + 2*W (insert 2 ∅)
noncomputable def V3 (W : Finset (Fin 6) → ℝ) (x y m : ℝ) : ℝ :=
  W (insert 3 ∅)*m*x + W (insert 3 ∅)*m*y - 2*W (insert 3 ∅)*m - W (insert 3 ∅)*x - W (insert 3 ∅)*y + 3*W (insert 3 ∅) + W (insert 4 ∅)*m*x + W (insert 4 ∅)*m*y - 2*W (insert 4 ∅)*m - W (insert 4 ∅)*x - W (insert 4 ∅)*y + 3*W (insert 4 ∅) + W (insert 5 ∅)*m*x + W (insert 5 ∅)*m*y - 2*W (insert 5 ∅)*m - W (insert 5 ∅)*x - W (insert 5 ∅)*y + 3*W (insert 5 ∅) + 4*W (∅)*m*x + 4*W (∅)*m*y - 2*W (∅)*x - 2*W (∅)*y + 4*W (∅) + W (insert 2 ∅)*m*x + W (insert 2 ∅)*m*y - 2*W (insert 2 ∅)*m - W (insert 2 ∅)*x - W (insert 2 ∅)*y + 3*W (insert 2 ∅)

theorem kq3 (x y τ p q : ℝ) :
    kpq (κ3 x y τ) p q 0 = -τ * x * y + p ∧ kpq (κ3 x y τ) p q 1 = -τ + q ∧
    kpq (κ3 x y τ) p q 2 = τ * x ∧ kpq (κ3 x y τ) p q 3 = τ * x ∧
    kpq (κ3 x y τ) p q 4 = τ * y ∧ kpq (κ3 x y τ) p q 5 = τ * y := by
  unfold kpq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [if_pos rfl, if_neg (by decide), add_zero]; rfl
  · rw [if_neg (by decide), if_pos rfl, add_zero]; rfl
  · rw [if_neg (by decide), if_neg (by decide), add_zero, add_zero]; rfl
  · rw [if_neg (by decide), if_neg (by decide), add_zero, add_zero]; rfl
  · rw [if_neg (by decide), if_neg (by decide), add_zero, add_zero]; rfl
  · rw [if_neg (by decide), if_neg (by decide), add_zero, add_zero]; rfl

theorem tq3 (x y τ : ℝ) :
    t3 x y τ 0 = -x + τ * x * (x + y - 2) ∧ t3 x y τ 1 = -y + τ * y * (x + y - 2) ∧
    t3 x y τ 2 = -τ * (x + y - 2) ∧ t3 x y τ 3 = -τ * (x + y - 2) :=
  ⟨rfl, rfl, rfl, rfl⟩

noncomputable def Dc0 (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) : ℝ :=
  t 0 + t 1 + t 2 + t 3 + 1
noncomputable def Dc1 (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) : ℝ :=
  κ 1*t 0 + κ 1*t 1 + κ 1*t 2 + κ 1*t 3 + 2*κ 1 + κ 3*t 0 + κ 3*t 1 + κ 3*t 2 + κ 3*t 3 + 2*κ 3 + κ 5*t 0 + κ 5*t 1 + κ 5*t 2 + κ 5*t 3 + 2*κ 5 + t 0*t 3 + t 0 + t 1*t 3 + t 1 + t 2*t 3 + t 2 + t 3 + 1
noncomputable def Dc2 (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) : ℝ :=
  κ 1*t 0 + κ 1*t 1 + κ 1*t 2 + κ 1*t 3 + 2*κ 1 + κ 2*t 0 + κ 2*t 1 + κ 2*t 2 + κ 2*t 3 + 2*κ 2 + κ 4*t 0 + κ 4*t 1 + κ 4*t 2 + κ 4*t 3 + 2*κ 4 + t 0*t 2 + t 0 + t 1*t 2 + t 1 + t 2*t 3 + t 2 + t 3 + 1
noncomputable def Dc3 (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) : ℝ :=
  κ 0*t 0 + κ 0*t 1 + κ 0*t 2 + κ 0*t 3 + 2*κ 0 + κ 4*t 0 + κ 4*t 1 + κ 4*t 2 + κ 4*t 3 + 2*κ 4 + κ 5*t 0 + κ 5*t 1 + κ 5*t 2 + κ 5*t 3 + 2*κ 5 + t 0*t 1 + t 0 + t 1*t 2 + t 1*t 3 + t 1 + t 2 + t 3 + 1
noncomputable def Dc4 (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) : ℝ :=
  κ 0*t 0 + κ 0*t 1 + κ 0*t 2 + κ 0*t 3 + 2*κ 0 + κ 2*t 0 + κ 2*t 1 + κ 2*t 2 + κ 2*t 3 + 2*κ 2 + κ 3*t 0 + κ 3*t 1 + κ 3*t 2 + κ 3*t 3 + 2*κ 3 + t 0*t 1 + t 0*t 2 + t 0*t 3 + t 0 + t 1 + t 2 + t 3 + 1
noncomputable def Dc5 (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) : ℝ :=
  κ 2*t 0 + κ 2*t 1 + κ 2*t 2 + κ 2*t 3 + 2*κ 2 + κ 3*t 0 + κ 3*t 1 + κ 3*t 2 + κ 3*t 3 + 2*κ 3 + κ 4*t 0 + κ 4*t 1 + κ 4*t 2 + κ 4*t 3 + 2*κ 4 + κ 5*t 0 + κ 5*t 1 + κ 5*t 2 + κ 5*t 3 + 2*κ 5 + t 0*t 2 + t 0*t 3 + t 0 + t 1*t 2 + t 1*t 3 + t 1 + t 2 + t 3 + 1
noncomputable def Dc6 (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) : ℝ :=
  κ 0*t 0 + κ 0*t 1 + κ 0*t 2 + κ 0*t 3 + 2*κ 0 + κ 1*t 0 + κ 1*t 1 + κ 1*t 2 + κ 1*t 3 + 2*κ 1 + κ 3*t 0 + κ 3*t 1 + κ 3*t 2 + κ 3*t 3 + 2*κ 3 + κ 4*t 0 + κ 4*t 1 + κ 4*t 2 + κ 4*t 3 + 2*κ 4 + t 0*t 1 + t 0*t 3 + t 0 + t 1*t 2 + t 1 + t 2*t 3 + t 2 + t 3 + 1
noncomputable def Dc7 (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) : ℝ :=
  κ 0*t 0 + κ 0*t 1 + κ 0*t 2 + κ 0*t 3 + 2*κ 0 + κ 1*t 0 + κ 1*t 1 + κ 1*t 2 + κ 1*t 3 + 2*κ 1 + κ 2*t 0 + κ 2*t 1 + κ 2*t 2 + κ 2*t 3 + 2*κ 2 + κ 5*t 0 + κ 5*t 1 + κ 5*t 2 + κ 5*t 3 + 2*κ 5 + t 0*t 1 + t 0*t 2 + t 0 + t 1*t 3 + t 1 + t 2*t 3 + t 2 + t 3 + 1
noncomputable def Dc8 (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) : ℝ :=
  κ 1*κ 2*t 0 + κ 1*κ 2*t 1 + κ 1*κ 2*t 2 + κ 1*κ 2*t 3 + 3*κ 1*κ 2 + κ 1*κ 3*t 0 + κ 1*κ 3*t 1 + κ 1*κ 3*t 2 + κ 1*κ 3*t 3 + 3*κ 1*κ 3 + κ 1*κ 4*t 0 + κ 1*κ 4*t 1 + κ 1*κ 4*t 2 + κ 1*κ 4*t 3 + 3*κ 1*κ 4 + κ 1*κ 5*t 0 + κ 1*κ 5*t 1 + κ 1*κ 5*t 2 + κ 1*κ 5*t 3 + 3*κ 1*κ 5 + κ 1*t 0*t 2 + κ 1*t 0*t 3 + 2*κ 1*t 0 + κ 1*t 1*t 2 + κ 1*t 1*t 3 + 2*κ 1*t 1 + κ 1*t 2 + κ 1*t 3 + 2*κ 1 + κ 2*κ 3*t 0 + κ 2*κ 3*t 1 + κ 2*κ 3*t 2 + κ 2*κ 3*t 3 + 3*κ 2*κ 3 + κ 2*κ 5*t 0 + κ 2*κ 5*t 1 + κ 2*κ 5*t 2 + κ 2*κ 5*t 3 + 3*κ 2*κ 5 + κ 2*t 0*t 3 + κ 2*t 0 + κ 2*t 1*t 3 + κ 2*t 1 + κ 2*t 2*t 3 + κ 2*t 2 + 2*κ 2*t 3 + 2*κ 2 + κ 3*κ 4*t 0 + κ 3*κ 4*t 1 + κ 3*κ 4*t 2 + κ 3*κ 4*t 3 + 3*κ 3*κ 4 + κ 3*t 0*t 2 + κ 3*t 0 + κ 3*t 1*t 2 + κ 3*t 1 + κ 3*t 2*t 3 + 2*κ 3*t 2 + κ 3*t 3 + 2*κ 3 + κ 4*κ 5*t 0 + κ 4*κ 5*t 1 + κ 4*κ 5*t 2 + κ 4*κ 5*t 3 + 3*κ 4*κ 5 + κ 4*t 0*t 3 + κ 4*t 0 + κ 4*t 1*t 3 + κ 4*t 1 + κ 4*t 2*t 3 + κ 4*t 2 + 2*κ 4*t 3 + 2*κ 4 + κ 5*t 0*t 2 + κ 5*t 0 + κ 5*t 1*t 2 + κ 5*t 1 + κ 5*t 2*t 3 + 2*κ 5*t 2 + κ 5*t 3 + 2*κ 5 + t 0*t 2*t 3 + t 0*t 2 + t 0*t 3 + t 0 + t 1*t 2*t 3 + t 1*t 2 + t 1*t 3 + t 1 + t 2*t 3 + t 2 + t 3 + 1
noncomputable def Dc9 (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) : ℝ :=
  κ 0*κ 1*t 0 + κ 0*κ 1*t 1 + κ 0*κ 1*t 2 + κ 0*κ 1*t 3 + 3*κ 0*κ 1 + κ 0*κ 3*t 0 + κ 0*κ 3*t 1 + κ 0*κ 3*t 2 + κ 0*κ 3*t 3 + 3*κ 0*κ 3 + κ 0*κ 5*t 0 + κ 0*κ 5*t 1 + κ 0*κ 5*t 2 + κ 0*κ 5*t 3 + 3*κ 0*κ 5 + κ 0*t 0*t 3 + κ 0*t 0 + κ 0*t 1*t 3 + κ 0*t 1 + κ 0*t 2*t 3 + κ 0*t 2 + 2*κ 0*t 3 + 2*κ 0 + κ 1*κ 4*t 0 + κ 1*κ 4*t 1 + κ 1*κ 4*t 2 + κ 1*κ 4*t 3 + 3*κ 1*κ 4 + κ 1*κ 5*t 0 + κ 1*κ 5*t 1 + κ 1*κ 5*t 2 + κ 1*κ 5*t 3 + 3*κ 1*κ 5 + κ 1*t 0*t 1 + κ 1*t 0 + κ 1*t 1*t 2 + κ 1*t 1*t 3 + 2*κ 1*t 1 + κ 1*t 2 + κ 1*t 3 + 2*κ 1 + κ 3*κ 4*t 0 + κ 3*κ 4*t 1 + κ 3*κ 4*t 2 + κ 3*κ 4*t 3 + 3*κ 3*κ 4 + κ 3*κ 5*t 0 + κ 3*κ 5*t 1 + κ 3*κ 5*t 2 + κ 3*κ 5*t 3 + 3*κ 3*κ 5 + κ 3*t 0*t 1 + κ 3*t 0 + κ 3*t 1*t 2 + κ 3*t 1*t 3 + 2*κ 3*t 1 + κ 3*t 2 + κ 3*t 3 + 2*κ 3 + κ 4*κ 5*t 0 + κ 4*κ 5*t 1 + κ 4*κ 5*t 2 + κ 4*κ 5*t 3 + 3*κ 4*κ 5 + κ 4*t 0*t 3 + κ 4*t 0 + κ 4*t 1*t 3 + κ 4*t 1 + κ 4*t 2*t 3 + κ 4*t 2 + 2*κ 4*t 3 + 2*κ 4 + κ 5*t 0*t 1 + κ 5*t 0*t 3 + 2*κ 5*t 0 + κ 5*t 1*t 2 + κ 5*t 1 + κ 5*t 2*t 3 + 2*κ 5*t 2 + κ 5*t 3 + 2*κ 5 + t 0*t 1*t 3 + t 0*t 1 + t 0*t 3 + t 0 + t 1*t 2*t 3 + t 1*t 2 + t 1*t 3 + t 1 + t 2*t 3 + t 2 + t 3 + 1
noncomputable def Dc10 (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) : ℝ :=
  κ 0*κ 1*t 0 + κ 0*κ 1*t 1 + κ 0*κ 1*t 2 + κ 0*κ 1*t 3 + 3*κ 0*κ 1 + κ 0*κ 2*t 0 + κ 0*κ 2*t 1 + κ 0*κ 2*t 2 + κ 0*κ 2*t 3 + 3*κ 0*κ 2 + κ 0*κ 4*t 0 + κ 0*κ 4*t 1 + κ 0*κ 4*t 2 + κ 0*κ 4*t 3 + 3*κ 0*κ 4 + κ 0*t 0*t 2 + κ 0*t 0 + κ 0*t 1*t 2 + κ 0*t 1 + κ 0*t 2*t 3 + 2*κ 0*t 2 + κ 0*t 3 + 2*κ 0 + κ 1*κ 4*t 0 + κ 1*κ 4*t 1 + κ 1*κ 4*t 2 + κ 1*κ 4*t 3 + 3*κ 1*κ 4 + κ 1*κ 5*t 0 + κ 1*κ 5*t 1 + κ 1*κ 5*t 2 + κ 1*κ 5*t 3 + 3*κ 1*κ 5 + κ 1*t 0*t 1 + κ 1*t 0 + κ 1*t 1*t 2 + κ 1*t 1*t 3 + 2*κ 1*t 1 + κ 1*t 2 + κ 1*t 3 + 2*κ 1 + κ 2*κ 4*t 0 + κ 2*κ 4*t 1 + κ 2*κ 4*t 2 + κ 2*κ 4*t 3 + 3*κ 2*κ 4 + κ 2*κ 5*t 0 + κ 2*κ 5*t 1 + κ 2*κ 5*t 2 + κ 2*κ 5*t 3 + 3*κ 2*κ 5 + κ 2*t 0*t 1 + κ 2*t 0 + κ 2*t 1*t 2 + κ 2*t 1*t 3 + 2*κ 2*t 1 + κ 2*t 2 + κ 2*t 3 + 2*κ 2 + κ 4*κ 5*t 0 + κ 4*κ 5*t 1 + κ 4*κ 5*t 2 + κ 4*κ 5*t 3 + 3*κ 4*κ 5 + κ 4*t 0*t 1 + κ 4*t 0*t 2 + 2*κ 4*t 0 + κ 4*t 1*t 3 + κ 4*t 1 + κ 4*t 2*t 3 + κ 4*t 2 + 2*κ 4*t 3 + 2*κ 4 + κ 5*t 0*t 2 + κ 5*t 0 + κ 5*t 1*t 2 + κ 5*t 1 + κ 5*t 2*t 3 + 2*κ 5*t 2 + κ 5*t 3 + 2*κ 5 + t 0*t 1*t 2 + t 0*t 1 + t 0*t 2 + t 0 + t 1*t 2*t 3 + t 1*t 2 + t 1*t 3 + t 1 + t 2*t 3 + t 2 + t 3 + 1
noncomputable def Dc11 (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) : ℝ :=
  κ 0*κ 1*t 0 + κ 0*κ 1*t 1 + κ 0*κ 1*t 2 + κ 0*κ 1*t 3 + 3*κ 0*κ 1 + κ 0*κ 3*t 0 + κ 0*κ 3*t 1 + κ 0*κ 3*t 2 + κ 0*κ 3*t 3 + 3*κ 0*κ 3 + κ 0*κ 5*t 0 + κ 0*κ 5*t 1 + κ 0*κ 5*t 2 + κ 0*κ 5*t 3 + 3*κ 0*κ 5 + κ 0*t 0*t 3 + κ 0*t 0 + κ 0*t 1*t 3 + κ 0*t 1 + κ 0*t 2*t 3 + κ 0*t 2 + 2*κ 0*t 3 + 2*κ 0 + κ 1*κ 2*t 0 + κ 1*κ 2*t 1 + κ 1*κ 2*t 2 + κ 1*κ 2*t 3 + 3*κ 1*κ 2 + κ 1*κ 3*t 0 + κ 1*κ 3*t 1 + κ 1*κ 3*t 2 + κ 1*κ 3*t 3 + 3*κ 1*κ 3 + κ 1*t 0*t 1 + κ 1*t 0*t 2 + κ 1*t 0*t 3 + 2*κ 1*t 0 + κ 1*t 1 + κ 1*t 2 + κ 1*t 3 + 2*κ 1 + κ 2*κ 3*t 0 + κ 2*κ 3*t 1 + κ 2*κ 3*t 2 + κ 2*κ 3*t 3 + 3*κ 2*κ 3 + κ 2*κ 5*t 0 + κ 2*κ 5*t 1 + κ 2*κ 5*t 2 + κ 2*κ 5*t 3 + 3*κ 2*κ 5 + κ 2*t 0*t 3 + κ 2*t 0 + κ 2*t 1*t 3 + κ 2*t 1 + κ 2*t 2*t 3 + κ 2*t 2 + 2*κ 2*t 3 + 2*κ 2 + κ 3*κ 5*t 0 + κ 3*κ 5*t 1 + κ 3*κ 5*t 2 + κ 3*κ 5*t 3 + 3*κ 3*κ 5 + κ 3*t 0*t 1 + κ 3*t 0*t 2 + κ 3*t 0 + κ 3*t 1*t 3 + 2*κ 3*t 1 + κ 3*t 2*t 3 + 2*κ 3*t 2 + κ 3*t 3 + 2*κ 3 + κ 5*t 0*t 1 + κ 5*t 0*t 2 + κ 5*t 0*t 3 + 2*κ 5*t 0 + κ 5*t 1 + κ 5*t 2 + κ 5*t 3 + 2*κ 5 + t 0*t 1*t 3 + t 0*t 1 + t 0*t 2*t 3 + t 0*t 2 + t 0*t 3 + t 0 + t 1*t 3 + t 1 + t 2*t 3 + t 2 + t 3 + 1
noncomputable def Dc12 (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) : ℝ :=
  κ 0*κ 1*t 0 + κ 0*κ 1*t 1 + κ 0*κ 1*t 2 + κ 0*κ 1*t 3 + 3*κ 0*κ 1 + κ 0*κ 2*t 0 + κ 0*κ 2*t 1 + κ 0*κ 2*t 2 + κ 0*κ 2*t 3 + 3*κ 0*κ 2 + κ 0*κ 4*t 0 + κ 0*κ 4*t 1 + κ 0*κ 4*t 2 + κ 0*κ 4*t 3 + 3*κ 0*κ 4 + κ 0*t 0*t 2 + κ 0*t 0 + κ 0*t 1*t 2 + κ 0*t 1 + κ 0*t 2*t 3 + 2*κ 0*t 2 + κ 0*t 3 + 2*κ 0 + κ 1*κ 2*t 0 + κ 1*κ 2*t 1 + κ 1*κ 2*t 2 + κ 1*κ 2*t 3 + 3*κ 1*κ 2 + κ 1*κ 3*t 0 + κ 1*κ 3*t 1 + κ 1*κ 3*t 2 + κ 1*κ 3*t 3 + 3*κ 1*κ 3 + κ 1*t 0*t 1 + κ 1*t 0*t 2 + κ 1*t 0*t 3 + 2*κ 1*t 0 + κ 1*t 1 + κ 1*t 2 + κ 1*t 3 + 2*κ 1 + κ 2*κ 3*t 0 + κ 2*κ 3*t 1 + κ 2*κ 3*t 2 + κ 2*κ 3*t 3 + 3*κ 2*κ 3 + κ 2*κ 4*t 0 + κ 2*κ 4*t 1 + κ 2*κ 4*t 2 + κ 2*κ 4*t 3 + 3*κ 2*κ 4 + κ 2*t 0*t 1 + κ 2*t 0*t 3 + κ 2*t 0 + κ 2*t 1*t 2 + 2*κ 2*t 1 + κ 2*t 2*t 3 + κ 2*t 2 + 2*κ 2*t 3 + 2*κ 2 + κ 3*κ 4*t 0 + κ 3*κ 4*t 1 + κ 3*κ 4*t 2 + κ 3*κ 4*t 3 + 3*κ 3*κ 4 + κ 3*t 0*t 2 + κ 3*t 0 + κ 3*t 1*t 2 + κ 3*t 1 + κ 3*t 2*t 3 + 2*κ 3*t 2 + κ 3*t 3 + 2*κ 3 + κ 4*t 0*t 1 + κ 4*t 0*t 2 + κ 4*t 0*t 3 + 2*κ 4*t 0 + κ 4*t 1 + κ 4*t 2 + κ 4*t 3 + 2*κ 4 + t 0*t 1*t 2 + t 0*t 1 + t 0*t 2*t 3 + t 0*t 2 + t 0*t 3 + t 0 + t 1*t 2 + t 1 + t 2*t 3 + t 2 + t 3 + 1
noncomputable def Dc13 (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) : ℝ :=
  κ 0*κ 2*t 0 + κ 0*κ 2*t 1 + κ 0*κ 2*t 2 + κ 0*κ 2*t 3 + 3*κ 0*κ 2 + κ 0*κ 3*t 0 + κ 0*κ 3*t 1 + κ 0*κ 3*t 2 + κ 0*κ 3*t 3 + 3*κ 0*κ 3 + κ 0*κ 4*t 0 + κ 0*κ 4*t 1 + κ 0*κ 4*t 2 + κ 0*κ 4*t 3 + 3*κ 0*κ 4 + κ 0*κ 5*t 0 + κ 0*κ 5*t 1 + κ 0*κ 5*t 2 + κ 0*κ 5*t 3 + 3*κ 0*κ 5 + κ 0*t 0*t 2 + κ 0*t 0*t 3 + κ 0*t 0 + κ 0*t 1*t 2 + κ 0*t 1*t 3 + κ 0*t 1 + 2*κ 0*t 2 + 2*κ 0*t 3 + 2*κ 0 + κ 2*κ 4*t 0 + κ 2*κ 4*t 1 + κ 2*κ 4*t 2 + κ 2*κ 4*t 3 + 3*κ 2*κ 4 + κ 2*κ 5*t 0 + κ 2*κ 5*t 1 + κ 2*κ 5*t 2 + κ 2*κ 5*t 3 + 3*κ 2*κ 5 + κ 2*t 0*t 1 + κ 2*t 0 + κ 2*t 1*t 2 + κ 2*t 1*t 3 + 2*κ 2*t 1 + κ 2*t 2 + κ 2*t 3 + 2*κ 2 + κ 3*κ 4*t 0 + κ 3*κ 4*t 1 + κ 3*κ 4*t 2 + κ 3*κ 4*t 3 + 3*κ 3*κ 4 + κ 3*κ 5*t 0 + κ 3*κ 5*t 1 + κ 3*κ 5*t 2 + κ 3*κ 5*t 3 + 3*κ 3*κ 5 + κ 3*t 0*t 1 + κ 3*t 0 + κ 3*t 1*t 2 + κ 3*t 1*t 3 + 2*κ 3*t 1 + κ 3*t 2 + κ 3*t 3 + 2*κ 3 + κ 4*t 0*t 1 + κ 4*t 0*t 2 + κ 4*t 0*t 3 + 2*κ 4*t 0 + κ 4*t 1 + κ 4*t 2 + κ 4*t 3 + 2*κ 4 + κ 5*t 0*t 1 + κ 5*t 0*t 2 + κ 5*t 0*t 3 + 2*κ 5*t 0 + κ 5*t 1 + κ 5*t 2 + κ 5*t 3 + 2*κ 5 + t 0*t 1*t 2 + t 0*t 1*t 3 + t 0*t 1 + t 0*t 2 + t 0*t 3 + t 0 + t 1*t 2 + t 1*t 3 + t 1 + t 2 + t 3 + 1
noncomputable def Dc14 (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) : ℝ :=
  κ 0*κ 1*κ 2*t 0 + κ 0*κ 1*κ 2*t 1 + κ 0*κ 1*κ 2*t 2 + κ 0*κ 1*κ 2*t 3 + 4*κ 0*κ 1*κ 2 + κ 0*κ 1*κ 3*t 0 + κ 0*κ 1*κ 3*t 1 + κ 0*κ 1*κ 3*t 2 + κ 0*κ 1*κ 3*t 3 + 4*κ 0*κ 1*κ 3 + κ 0*κ 1*κ 4*t 0 + κ 0*κ 1*κ 4*t 1 + κ 0*κ 1*κ 4*t 2 + κ 0*κ 1*κ 4*t 3 + 4*κ 0*κ 1*κ 4 + κ 0*κ 1*κ 5*t 0 + κ 0*κ 1*κ 5*t 1 + κ 0*κ 1*κ 5*t 2 + κ 0*κ 1*κ 5*t 3 + 4*κ 0*κ 1*κ 5 + κ 0*κ 1*t 0*t 2 + κ 0*κ 1*t 0*t 3 + 2*κ 0*κ 1*t 0 + κ 0*κ 1*t 1*t 2 + κ 0*κ 1*t 1*t 3 + 2*κ 0*κ 1*t 1 + 2*κ 0*κ 1*t 2 + 2*κ 0*κ 1*t 3 + 4*κ 0*κ 1 + κ 0*κ 2*κ 3*t 0 + κ 0*κ 2*κ 3*t 1 + κ 0*κ 2*κ 3*t 2 + κ 0*κ 2*κ 3*t 3 + 4*κ 0*κ 2*κ 3 + κ 0*κ 2*κ 5*t 0 + κ 0*κ 2*κ 5*t 1 + κ 0*κ 2*κ 5*t 2 + κ 0*κ 2*κ 5*t 3 + 4*κ 0*κ 2*κ 5 + κ 0*κ 2*t 0*t 3 + κ 0*κ 2*t 0 + κ 0*κ 2*t 1*t 3 + κ 0*κ 2*t 1 + κ 0*κ 2*t 2*t 3 + κ 0*κ 2*t 2 + 3*κ 0*κ 2*t 3 + 3*κ 0*κ 2 + κ 0*κ 3*κ 4*t 0 + κ 0*κ 3*κ 4*t 1 + κ 0*κ 3*κ 4*t 2 + κ 0*κ 3*κ 4*t 3 + 4*κ 0*κ 3*κ 4 + κ 0*κ 3*t 0*t 2 + κ 0*κ 3*t 0 + κ 0*κ 3*t 1*t 2 + κ 0*κ 3*t 1 + κ 0*κ 3*t 2*t 3 + 3*κ 0*κ 3*t 2 + κ 0*κ 3*t 3 + 3*κ 0*κ 3 + κ 0*κ 4*κ 5*t 0 + κ 0*κ 4*κ 5*t 1 + κ 0*κ 4*κ 5*t 2 + κ 0*κ 4*κ 5*t 3 + 4*κ 0*κ 4*κ 5 + κ 0*κ 4*t 0*t 3 + κ 0*κ 4*t 0 + κ 0*κ 4*t 1*t 3 + κ 0*κ 4*t 1 + κ 0*κ 4*t 2*t 3 + κ 0*κ 4*t 2 + 3*κ 0*κ 4*t 3 + 3*κ 0*κ 4 + κ 0*κ 5*t 0*t 2 + κ 0*κ 5*t 0 + κ 0*κ 5*t 1*t 2 + κ 0*κ 5*t 1 + κ 0*κ 5*t 2*t 3 + 3*κ 0*κ 5*t 2 + κ 0*κ 5*t 3 + 3*κ 0*κ 5 + κ 0*t 0*t 2*t 3 + κ 0*t 0*t 2 + κ 0*t 0*t 3 + κ 0*t 0 + κ 0*t 1*t 2*t 3 + κ 0*t 1*t 2 + κ 0*t 1*t 3 + κ 0*t 1 + 2*κ 0*t 2*t 3 + 2*κ 0*t 2 + 2*κ 0*t 3 + 2*κ 0 + κ 1*κ 2*κ 4*t 0 + κ 1*κ 2*κ 4*t 1 + κ 1*κ 2*κ 4*t 2 + κ 1*κ 2*κ 4*t 3 + 4*κ 1*κ 2*κ 4 + κ 1*κ 2*κ 5*t 0 + κ 1*κ 2*κ 5*t 1 + κ 1*κ 2*κ 5*t 2 + κ 1*κ 2*κ 5*t 3 + 4*κ 1*κ 2*κ 5 + κ 1*κ 2*t 0*t 1 + κ 1*κ 2*t 0 + κ 1*κ 2*t 1*t 2 + κ 1*κ 2*t 1*t 3 + 3*κ 1*κ 2*t 1 + κ 1*κ 2*t 2 + κ 1*κ 2*t 3 + 3*κ 1*κ 2 + κ 1*κ 3*κ 4*t 0 + κ 1*κ 3*κ 4*t 1 + κ 1*κ 3*κ 4*t 2 + κ 1*κ 3*κ 4*t 3 + 4*κ 1*κ 3*κ 4 + κ 1*κ 3*κ 5*t 0 + κ 1*κ 3*κ 5*t 1 + κ 1*κ 3*κ 5*t 2 + κ 1*κ 3*κ 5*t 3 + 4*κ 1*κ 3*κ 5 + κ 1*κ 3*t 0*t 1 + κ 1*κ 3*t 0 + κ 1*κ 3*t 1*t 2 + κ 1*κ 3*t 1*t 3 + 3*κ 1*κ 3*t 1 + κ 1*κ 3*t 2 + κ 1*κ 3*t 3 + 3*κ 1*κ 3 + κ 1*κ 4*t 0*t 1 + κ 1*κ 4*t 0*t 2 + κ 1*κ 4*t 0*t 3 + 3*κ 1*κ 4*t 0 + κ 1*κ 4*t 1 + κ 1*κ 4*t 2 + κ 1*κ 4*t 3 + 3*κ 1*κ 4 + κ 1*κ 5*t 0*t 1 + κ 1*κ 5*t 0*t 2 + κ 1*κ 5*t 0*t 3 + 3*κ 1*κ 5*t 0 + κ 1*κ 5*t 1 + κ 1*κ 5*t 2 + κ 1*κ 5*t 3 + 3*κ 1*κ 5 + κ 1*t 0*t 1*t 2 + κ 1*t 0*t 1*t 3 + 2*κ 1*t 0*t 1 + κ 1*t 0*t 2 + κ 1*t 0*t 3 + 2*κ 1*t 0 + κ 1*t 1*t 2 + κ 1*t 1*t 3 + 2*κ 1*t 1 + κ 1*t 2 + κ 1*t 3 + 2*κ 1 + κ 2*κ 3*κ 4*t 0 + κ 2*κ 3*κ 4*t 1 + κ 2*κ 3*κ 4*t 2 + κ 2*κ 3*κ 4*t 3 + 4*κ 2*κ 3*κ 4 + κ 2*κ 3*κ 5*t 0 + κ 2*κ 3*κ 5*t 1 + κ 2*κ 3*κ 5*t 2 + κ 2*κ 3*κ 5*t 3 + 4*κ 2*κ 3*κ 5 + κ 2*κ 3*t 0*t 1 + κ 2*κ 3*t 0 + κ 2*κ 3*t 1*t 2 + κ 2*κ 3*t 1*t 3 + 3*κ 2*κ 3*t 1 + κ 2*κ 3*t 2 + κ 2*κ 3*t 3 + 3*κ 2*κ 3 + κ 2*κ 4*κ 5*t 0 + κ 2*κ 4*κ 5*t 1 + κ 2*κ 4*κ 5*t 2 + κ 2*κ 4*κ 5*t 3 + 4*κ 2*κ 4*κ 5 + κ 2*κ 4*t 0*t 3 + κ 2*κ 4*t 0 + κ 2*κ 4*t 1*t 3 + κ 2*κ 4*t 1 + κ 2*κ 4*t 2*t 3 + κ 2*κ 4*t 2 + 3*κ 2*κ 4*t 3 + 3*κ 2*κ 4 + κ 2*κ 5*t 0*t 1 + κ 2*κ 5*t 0*t 3 + 2*κ 2*κ 5*t 0 + κ 2*κ 5*t 1*t 2 + 2*κ 2*κ 5*t 1 + κ 2*κ 5*t 2*t 3 + 2*κ 2*κ 5*t 2 + 2*κ 2*κ 5*t 3 + 4*κ 2*κ 5 + κ 2*t 0*t 1*t 3 + κ 2*t 0*t 1 + κ 2*t 0*t 3 + κ 2*t 0 + κ 2*t 1*t 2*t 3 + κ 2*t 1*t 2 + 2*κ 2*t 1*t 3 + 2*κ 2*t 1 + κ 2*t 2*t 3 + κ 2*t 2 + 2*κ 2*t 3 + 2*κ 2 + κ 3*κ 4*κ 5*t 0 + κ 3*κ 4*κ 5*t 1 + κ 3*κ 4*κ 5*t 2 + κ 3*κ 4*κ 5*t 3 + 4*κ 3*κ 4*κ 5 + κ 3*κ 4*t 0*t 1 + κ 3*κ 4*t 0*t 2 + 2*κ 3*κ 4*t 0 + κ 3*κ 4*t 1*t 3 + 2*κ 3*κ 4*t 1 + κ 3*κ 4*t 2*t 3 + 2*κ 3*κ 4*t 2 + 2*κ 3*κ 4*t 3 + 4*κ 3*κ 4 + κ 3*κ 5*t 0*t 2 + κ 3*κ 5*t 0 + κ 3*κ 5*t 1*t 2 + κ 3*κ 5*t 1 + κ 3*κ 5*t 2*t 3 + 3*κ 3*κ 5*t 2 + κ 3*κ 5*t 3 + 3*κ 3*κ 5 + κ 3*t 0*t 1*t 2 + κ 3*t 0*t 1 + κ 3*t 0*t 2 + κ 3*t 0 + κ 3*t 1*t 2*t 3 + 2*κ 3*t 1*t 2 + κ 3*t 1*t 3 + 2*κ 3*t 1 + κ 3*t 2*t 3 + 2*κ 3*t 2 + κ 3*t 3 + 2*κ 3 + κ 4*κ 5*t 0*t 1 + κ 4*κ 5*t 0*t 2 + κ 4*κ 5*t 0*t 3 + 3*κ 4*κ 5*t 0 + κ 4*κ 5*t 1 + κ 4*κ 5*t 2 + κ 4*κ 5*t 3 + 3*κ 4*κ 5 + κ 4*t 0*t 1*t 3 + κ 4*t 0*t 1 + κ 4*t 0*t 2*t 3 + κ 4*t 0*t 2 + 2*κ 4*t 0*t 3 + 2*κ 4*t 0 + κ 4*t 1*t 3 + κ 4*t 1 + κ 4*t 2*t 3 + κ 4*t 2 + 2*κ 4*t 3 + 2*κ 4 + κ 5*t 0*t 1*t 2 + κ 5*t 0*t 1 + κ 5*t 0*t 2*t 3 + 2*κ 5*t 0*t 2 + κ 5*t 0*t 3 + 2*κ 5*t 0 + κ 5*t 1*t 2 + κ 5*t 1 + κ 5*t 2*t 3 + 2*κ 5*t 2 + κ 5*t 3 + 2*κ 5 + t 0*t 1*t 2*t 3 + t 0*t 1*t 2 + t 0*t 1*t 3 + t 0*t 1 + t 0*t 2*t 3 + t 0*t 2 + t 0*t 3 + t 0 + t 1*t 2*t 3 + t 1*t 2 + t 1*t 3 + t 1 + t 2*t 3 + t 2 + t 3 + 1

set_option maxRecDepth 100000 in
theorem PW_eq (W : Finset (Fin 6) → ℝ) (κ : Fin 6 → ℝ) (t : Fin 4 → ℝ) :
    PW W κ t = W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅)))))) * Dc0 κ t + W (insert 0 (insert 2 (insert 4 ∅))) * Dc1 κ t + W (insert 0 (insert 3 (insert 5 ∅))) * Dc2 κ t + W (insert 1 (insert 2 (insert 3 ∅))) * Dc3 κ t + W (insert 1 (insert 4 (insert 5 ∅))) * Dc4 κ t + W (insert 0 (insert 1 ∅)) * Dc5 κ t + W (insert 2 (insert 5 ∅)) * Dc6 κ t + W (insert 3 (insert 4 ∅)) * Dc7 κ t + W (insert 0 ∅) * Dc8 κ t + W (insert 2 ∅) * Dc9 κ t + W (insert 3 ∅) * Dc10 κ t + W (insert 4 ∅) * Dc11 κ t + W (insert 5 ∅) * Dc12 κ t + W (insert 1 ∅) * Dc13 κ t + W (∅) * Dc14 κ t := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem dc3_0 (x y m p q τ : ℝ) (hτ : τ * (1 + m * (x + y - 2)) = m) :
    (1 + m * (x + y - 2)) * Dc0 (kpq (κ3 x y τ) p q) (t3 x y τ) =
      -m*x - m*y + 2*m - x - y + 1 := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := kq3 x y τ p q
  obtain ⟨t0, t1, t2, t3'⟩ := tq3 x y τ
  unfold Dc0
  simp only [k0, k1, k2, k3, k4, k5, t0, t1, t2, t3']
  linear_combination (x^2 + 2*x*y - 4*x + y^2 - 4*y + 4) * hτ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem dc3_1 (x y m p q τ : ℝ) (hτ : τ * (1 + m * (x + y - 2)) = m) :
    (1 + m * (x + y - 2)) * Dc1 (kpq (κ3 x y τ) p q) (t3 x y τ) =
      -q*x - q*y + 2*q - x - y + 1 := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := kq3 x y τ p q
  obtain ⟨t0, t1, t2, t3'⟩ := tq3 x y τ
  unfold Dc1
  simp only [k0, k1, k2, k3, k4, k5, t0, t1, t2, t3']
  linear_combination (q*x^2 + 2*q*x*y - 4*q*x + q*y^2 - 4*q*y + 4*q + x^2 + 2*x*y - 3*x + y^2 - 3*y + 2) * hτ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem dc3_2 (x y m p q τ : ℝ) (hτ : τ * (1 + m * (x + y - 2)) = m) :
    (1 + m * (x + y - 2)) * Dc2 (kpq (κ3 x y τ) p q) (t3 x y τ) =
      -q*x - q*y + 2*q - x - y + 1 := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := kq3 x y τ p q
  obtain ⟨t0, t1, t2, t3'⟩ := tq3 x y τ
  unfold Dc2
  simp only [k0, k1, k2, k3, k4, k5, t0, t1, t2, t3']
  linear_combination (q*x^2 + 2*q*x*y - 4*q*x + q*y^2 - 4*q*y + 4*q + x^2 + 2*x*y - 3*x + y^2 - 3*y + 2) * hτ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem dc3_3 (x y m p q τ : ℝ) (hτ : τ * (1 + m * (x + y - 2)) = m) :
    (1 + m * (x + y - 2)) * Dc3 (kpq (κ3 x y τ) p q) (t3 x y τ) =
      -m*x - m*y + 2*m - p*x - p*y + 2*p + x*y - x - y + 1 := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := kq3 x y τ p q
  obtain ⟨t0, t1, t2, t3'⟩ := tq3 x y τ
  unfold Dc3
  simp only [k0, k1, k2, k3, k4, k5, t0, t1, t2, t3']
  linear_combination (p*x^2 + 2*p*x*y - 4*p*x + p*y^2 - 4*p*y + 4*p - x^2*y + x^2 - x*y^2 + 4*x*y - 4*x + y^2 - 4*y + 4) * hτ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem dc3_4 (x y m p q τ : ℝ) (hτ : τ * (1 + m * (x + y - 2)) = m) :
    (1 + m * (x + y - 2)) * Dc4 (kpq (κ3 x y τ) p q) (t3 x y τ) =
      -m*x - m*y + 2*m - p*x - p*y + 2*p + x*y - x - y + 1 := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := kq3 x y τ p q
  obtain ⟨t0, t1, t2, t3'⟩ := tq3 x y τ
  unfold Dc4
  simp only [k0, k1, k2, k3, k4, k5, t0, t1, t2, t3']
  linear_combination (p*x^2 + 2*p*x*y - 4*p*x + p*y^2 - 4*p*y + 4*p - x^2*y + x^2 - x*y^2 + 4*x*y - 4*x + y^2 - 4*y + 4) * hτ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem dc3_5 (x y m p q τ : ℝ) (hτ : τ * (1 + m * (x + y - 2)) = m) :
    (1 + m * (x + y - 2)) * Dc5 (kpq (κ3 x y τ) p q) (t3 x y τ) =
      -m*x - m*y + 2*m - x - y + 1 := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := kq3 x y τ p q
  obtain ⟨t0, t1, t2, t3'⟩ := tq3 x y τ
  unfold Dc5
  simp only [k0, k1, k2, k3, k4, k5, t0, t1, t2, t3']
  linear_combination (x^2 + 2*x*y - 4*x + y^2 - 4*y + 4) * hτ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem dc3_6 (x y m p q τ : ℝ) (hτ : τ * (1 + m * (x + y - 2)) = m) :
    (1 + m * (x + y - 2)) * Dc6 (kpq (κ3 x y τ) p q) (t3 x y τ) =
      -p*x - p*y + 2*p - q*x - q*y + 2*q + x*y - x - y + 1 := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := kq3 x y τ p q
  obtain ⟨t0, t1, t2, t3'⟩ := tq3 x y τ
  unfold Dc6
  simp only [k0, k1, k2, k3, k4, k5, t0, t1, t2, t3']
  linear_combination (p*x^2 + 2*p*x*y - 4*p*x + p*y^2 - 4*p*y + 4*p + q*x^2 + 2*q*x*y - 4*q*x + q*y^2 - 4*q*y + 4*q - x^2*y + x^2 - x*y^2 + 4*x*y - 3*x + y^2 - 3*y + 2) * hτ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem dc3_7 (x y m p q τ : ℝ) (hτ : τ * (1 + m * (x + y - 2)) = m) :
    (1 + m * (x + y - 2)) * Dc7 (kpq (κ3 x y τ) p q) (t3 x y τ) =
      -p*x - p*y + 2*p - q*x - q*y + 2*q + x*y - x - y + 1 := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := kq3 x y τ p q
  obtain ⟨t0, t1, t2, t3'⟩ := tq3 x y τ
  unfold Dc7
  simp only [k0, k1, k2, k3, k4, k5, t0, t1, t2, t3']
  linear_combination (p*x^2 + 2*p*x*y - 4*p*x + p*y^2 - 4*p*y + 4*p + q*x^2 + 2*q*x*y - 4*q*x + q*y^2 - 4*q*y + 4*q - x^2*y + x^2 - x*y^2 + 4*x*y - 3*x + y^2 - 3*y + 2) * hτ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem dc3_8 (x y m p q τ : ℝ) (hτ : τ * (1 + m * (x + y - 2)) = m) :
    (1 + m * (x + y - 2)) * Dc8 (kpq (κ3 x y τ) p q) (t3 x y τ) =
      2*m*q*x + 2*m*q*y + m*x + m*y - 2*q*x - 2*q*y + 2*q - x - y + 1 := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := kq3 x y τ p q
  obtain ⟨t0, t1, t2, t3'⟩ := tq3 x y τ
  unfold Dc8
  simp only [k0, k1, k2, k3, k4, k5, t0, t1, t2, t3']
  linear_combination (2*q*x^2 + 4*q*x*y - 4*q*x + 2*q*y^2 - 4*q*y + 4*q + x^2 + 2*x*y - 2*x + y^2 - 2*y + 2) * hτ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem dc3_9 (x y m p q τ : ℝ) (hτ : τ * (1 + m * (x + y - 2)) = m) :
    (1 + m * (x + y - 2)) * Dc9 (kpq (κ3 x y τ) p q) (t3 x y τ) =
      m*p*q*x + m*p*q*y - 2*m*p*q + m*p*x + m*p*y - m*p - m*q*x*y + 2*m*q*y - m*x*y + m*y - p*q*x - p*q*y + 3*p*q - p*x - p*y + 2*p + q*x*y - q*x - 2*q*y + 2*q + x*y - x - y + 1 := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := kq3 x y τ p q
  obtain ⟨t0, t1, t2, t3'⟩ := tq3 x y τ
  unfold Dc9
  simp only [k0, k1, k2, k3, k4, k5, t0, t1, t2, t3']
  linear_combination (p*q*x^2 + 2*p*q*x*y - 4*p*q*x + p*q*y^2 - 4*p*q*y + 4*p*q + p*x^2 + 2*p*x*y - 3*p*x + p*y^2 - 3*p*y + 3*p - q*x^2*y + q*x^2 - q*x*y^2 + 4*q*x*y - 4*q*x + 2*q*y^2 - 4*q*y + 4*q - x^2*y + x^2 - x*y^2 + 3*x*y - 3*x + y^2 - 2*y + 2) * hτ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem dc3_10 (x y m p q τ : ℝ) (hτ : τ * (1 + m * (x + y - 2)) = m) :
    (1 + m * (x + y - 2)) * Dc10 (kpq (κ3 x y τ) p q) (t3 x y τ) =
      m*p*q*x + m*p*q*y - 2*m*p*q + m*p*x + m*p*y - m*p - m*q*x*y + 2*m*q*y - m*x*y + m*y - p*q*x - p*q*y + 3*p*q - p*x - p*y + 2*p + q*x*y - q*x - 2*q*y + 2*q + x*y - x - y + 1 := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := kq3 x y τ p q
  obtain ⟨t0, t1, t2, t3'⟩ := tq3 x y τ
  unfold Dc10
  simp only [k0, k1, k2, k3, k4, k5, t0, t1, t2, t3']
  linear_combination (p*q*x^2 + 2*p*q*x*y - 4*p*q*x + p*q*y^2 - 4*p*q*y + 4*p*q + p*x^2 + 2*p*x*y - 3*p*x + p*y^2 - 3*p*y + 3*p - q*x^2*y + q*x^2 - q*x*y^2 + 4*q*x*y - 4*q*x + 2*q*y^2 - 4*q*y + 4*q - x^2*y + x^2 - x*y^2 + 3*x*y - 3*x + y^2 - 2*y + 2) * hτ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem dc3_11 (x y m p q τ : ℝ) (hτ : τ * (1 + m * (x + y - 2)) = m) :
    (1 + m * (x + y - 2)) * Dc11 (kpq (κ3 x y τ) p q) (t3 x y τ) =
      m*p*q*x + m*p*q*y - 2*m*p*q + m*p*x + m*p*y - m*p - m*q*x*y + 2*m*q*x - m*x*y + m*x - p*q*x - p*q*y + 3*p*q - p*x - p*y + 2*p + q*x*y - 2*q*x - q*y + 2*q + x*y - x - y + 1 := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := kq3 x y τ p q
  obtain ⟨t0, t1, t2, t3'⟩ := tq3 x y τ
  unfold Dc11
  simp only [k0, k1, k2, k3, k4, k5, t0, t1, t2, t3']
  linear_combination (p*q*x^2 + 2*p*q*x*y - 4*p*q*x + p*q*y^2 - 4*p*q*y + 4*p*q + p*x^2 + 2*p*x*y - 3*p*x + p*y^2 - 3*p*y + 3*p - q*x^2*y + 2*q*x^2 - q*x*y^2 + 4*q*x*y - 4*q*x + q*y^2 - 4*q*y + 4*q - x^2*y + x^2 - x*y^2 + 3*x*y - 2*x + y^2 - 3*y + 2) * hτ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem dc3_12 (x y m p q τ : ℝ) (hτ : τ * (1 + m * (x + y - 2)) = m) :
    (1 + m * (x + y - 2)) * Dc12 (kpq (κ3 x y τ) p q) (t3 x y τ) =
      m*p*q*x + m*p*q*y - 2*m*p*q + m*p*x + m*p*y - m*p - m*q*x*y + 2*m*q*x - m*x*y + m*x - p*q*x - p*q*y + 3*p*q - p*x - p*y + 2*p + q*x*y - 2*q*x - q*y + 2*q + x*y - x - y + 1 := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := kq3 x y τ p q
  obtain ⟨t0, t1, t2, t3'⟩ := tq3 x y τ
  unfold Dc12
  simp only [k0, k1, k2, k3, k4, k5, t0, t1, t2, t3']
  linear_combination (p*q*x^2 + 2*p*q*x*y - 4*p*q*x + p*q*y^2 - 4*p*q*y + 4*p*q + p*x^2 + 2*p*x*y - 3*p*x + p*y^2 - 3*p*y + 3*p - q*x^2*y + 2*q*x^2 - q*x*y^2 + 4*q*x*y - 4*q*x + q*y^2 - 4*q*y + 4*q - x^2*y + x^2 - x*y^2 + 3*x*y - 2*x + y^2 - 3*y + 2) * hτ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem dc3_13 (x y m p q τ : ℝ) (hτ : τ * (1 + m * (x + y - 2)) = m) :
    (1 + m * (x + y - 2)) * Dc13 (kpq (κ3 x y τ) p q) (t3 x y τ) =
      4*m*p - m*x - m*y + 2*m - p*x - p*y + 2*p + x*y - x - y + 1 := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := kq3 x y τ p q
  obtain ⟨t0, t1, t2, t3'⟩ := tq3 x y τ
  unfold Dc13
  simp only [k0, k1, k2, k3, k4, k5, t0, t1, t2, t3']
  linear_combination (p*x^2 + 2*p*x*y - 4*p*x + p*y^2 - 4*p*y + 8*p - x^2*y + x^2 - x*y^2 + 4*x*y - 4*x + y^2 - 4*y + 4) * hτ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem dc3_14 (x y m p q τ : ℝ) (hτ : τ * (1 + m * (x + y - 2)) = m) :
    (1 + m * (x + y - 2)) * Dc14 (kpq (κ3 x y τ) p q) (t3 x y τ) =
      4*m*p*q*x + 4*m*p*q*y + 2*m*p*x + 2*m*p*y - 4*m*q*x*y + 2*m*q*x + 2*m*q*y - 2*m*x*y + m*x + m*y - 2*p*q*x - 2*p*q*y + 4*p*q - p*x - p*y + 2*p + 2*q*x*y - 2*q*x - 2*q*y + 2*q + x*y - x - y + 1 := by
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := kq3 x y τ p q
  obtain ⟨t0, t1, t2, t3'⟩ := tq3 x y τ
  unfold Dc14
  simp only [k0, k1, k2, k3, k4, k5, t0, t1, t2, t3']
  linear_combination (2*p*q*x^2 + 4*p*q*x*y - 4*p*q*x + 2*p*q*y^2 - 4*p*q*y + 8*p*q + p*x^2 + 2*p*x*y - 2*p*x + p*y^2 - 2*p*y + 4*p - 2*q*x^2*y + 2*q*x^2 - 2*q*x*y^2 + 4*q*x*y - 4*q*x + 2*q*y^2 - 4*q*y + 4*q - x^2*y + x^2 - x*y^2 + 2*x*y - 2*x + y^2 - 2*y + 2) * hτ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem coef3 (W : Finset (Fin 6) → ℝ) (x y m p q τ : ℝ) (hτ : τ * (1 + m * (x + y - 2)) = m) :
    (1 + m * (x + y - 2)) * PW W (kpq (κ3 x y τ) p q) (t3 x y τ) =
      G3 W x y m + H3 W x y m * p + K3 W x y m * q + V3 W x y m * p * q := by
  rw [PW_eq]
  unfold G3 H3 K3 V3
  linear_combination W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅)))))) * dc3_0 x y m p q τ hτ + W (insert 0 (insert 2 (insert 4 ∅))) * dc3_1 x y m p q τ hτ + W (insert 0 (insert 3 (insert 5 ∅))) * dc3_2 x y m p q τ hτ + W (insert 1 (insert 2 (insert 3 ∅))) * dc3_3 x y m p q τ hτ + W (insert 1 (insert 4 (insert 5 ∅))) * dc3_4 x y m p q τ hτ + W (insert 0 (insert 1 ∅)) * dc3_5 x y m p q τ hτ + W (insert 2 (insert 5 ∅)) * dc3_6 x y m p q τ hτ + W (insert 3 (insert 4 ∅)) * dc3_7 x y m p q τ hτ + W (insert 0 ∅) * dc3_8 x y m p q τ hτ + W (insert 2 ∅) * dc3_9 x y m p q τ hτ + W (insert 3 ∅) * dc3_10 x y m p q τ hτ + W (insert 4 ∅) * dc3_11 x y m p q τ hτ + W (insert 5 ∅) * dc3_12 x y m p q τ hτ + W (insert 1 ∅) * dc3_13 x y m p q τ hτ + W (∅) * dc3_14 x y m p q τ hτ

theorem quad_lead_nonneg (a b c : ℝ) (h : ∀ L : ℝ, 0 < L → 0 ≤ a * L ^ 2 + b * L + c) : 0 ≤ a := by
  by_contra ha
  push Not at ha
  set L := (|b| + |c| + 1) / (-a) + 1 with hLdef
  have hpos : 0 < -a := by linarith
  have hL1 : 1 ≤ L := by
    have : 0 ≤ (|b| + |c| + 1) / (-a) := div_nonneg (by positivity) hpos.le
    linarith
  have hLa : -a * L ≥ |b| + |c| + 1 := by
    have : (|b| + |c| + 1) / (-a) * (-a) = |b| + |c| + 1 := div_mul_cancel₀ _ hpos.ne'
    nlinarith
  have h1 := h L (by linarith)
  have hb : b * L ≤ |b| * L := mul_le_mul_of_nonneg_right (le_abs_self b) (by linarith)
  have hc : c ≤ |c| * L := by
    have := le_abs_self c
    nlinarith [abs_nonneg c]
  nlinarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem G3L (W : Finset (Fin 6) → ℝ) (m α L : ℝ) :
    G3 W (α * (L + 2)) ((1 - α) * (L + 2)) m =
      L^2*W (insert 3 ∅)*α^2*m - L^2*W (insert 3 ∅)*α^2 - L^2*W (insert 3 ∅)*α*m + L^2*W (insert 3 ∅)*α + L^2*W (insert 4 ∅)*α^2*m - L^2*W (insert 4 ∅)*α^2 - L^2*W (insert 4 ∅)*α*m + L^2*W (insert 4 ∅)*α + L^2*W (insert 5 ∅)*α^2*m - L^2*W (insert 5 ∅)*α^2 - L^2*W (insert 5 ∅)*α*m + L^2*W (insert 5 ∅)*α - L^2*W (insert 1 ∅)*α^2 + L^2*W (insert 1 ∅)*α + 2*L^2*W (∅)*α^2*m - L^2*W (∅)*α^2 - 2*L^2*W (∅)*α*m + L^2*W (∅)*α - L^2*W (insert 1 (insert 2 (insert 3 ∅)))*α^2 + L^2*W (insert 1 (insert 2 (insert 3 ∅)))*α - L^2*W (insert 1 (insert 4 (insert 5 ∅)))*α^2 + L^2*W (insert 1 (insert 4 (insert 5 ∅)))*α - L^2*W (insert 2 (insert 5 ∅))*α^2 + L^2*W (insert 2 (insert 5 ∅))*α - L^2*W (insert 3 (insert 4 ∅))*α^2 + L^2*W (insert 3 (insert 4 ∅))*α + L^2*W (insert 2 ∅)*α^2*m - L^2*W (insert 2 ∅)*α^2 - L^2*W (insert 2 ∅)*α*m + L^2*W (insert 2 ∅)*α - L*W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅))))))*m - L*W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅)))))) - L*W (insert 0 (insert 2 (insert 4 ∅))) + 4*L*W (insert 3 ∅)*α^2*m - 4*L*W (insert 3 ∅)*α^2 - 5*L*W (insert 3 ∅)*α*m + 4*L*W (insert 3 ∅)*α + L*W (insert 3 ∅)*m - L*W (insert 3 ∅) + 4*L*W (insert 4 ∅)*α^2*m - 4*L*W (insert 4 ∅)*α^2 - 3*L*W (insert 4 ∅)*α*m + 4*L*W (insert 4 ∅)*α - L*W (insert 4 ∅) + 4*L*W (insert 5 ∅)*α^2*m - 4*L*W (insert 5 ∅)*α^2 - 3*L*W (insert 5 ∅)*α*m + 4*L*W (insert 5 ∅)*α - L*W (insert 5 ∅) - 4*L*W (insert 1 ∅)*α^2 + 4*L*W (insert 1 ∅)*α - L*W (insert 1 ∅)*m - L*W (insert 1 ∅) + 8*L*W (∅)*α^2*m - 4*L*W (∅)*α^2 - 8*L*W (∅)*α*m + 4*L*W (∅)*α + L*W (∅)*m - L*W (∅) - L*W (insert 0 (insert 3 (insert 5 ∅))) - 4*L*W (insert 1 (insert 2 (insert 3 ∅)))*α^2 + 4*L*W (insert 1 (insert 2 (insert 3 ∅)))*α - L*W (insert 1 (insert 2 (insert 3 ∅)))*m - L*W (insert 1 (insert 2 (insert 3 ∅))) - 4*L*W (insert 1 (insert 4 (insert 5 ∅)))*α^2 + 4*L*W (insert 1 (insert 4 (insert 5 ∅)))*α - L*W (insert 1 (insert 4 (insert 5 ∅)))*m - L*W (insert 1 (insert 4 (insert 5 ∅))) - L*W (insert 0 (insert 1 ∅))*m - L*W (insert 0 (insert 1 ∅)) - 4*L*W (insert 2 (insert 5 ∅))*α^2 + 4*L*W (insert 2 (insert 5 ∅))*α - L*W (insert 2 (insert 5 ∅)) - 4*L*W (insert 3 (insert 4 ∅))*α^2 + 4*L*W (insert 3 (insert 4 ∅))*α - L*W (insert 3 (insert 4 ∅)) + L*W (insert 0 ∅)*m - L*W (insert 0 ∅) + 4*L*W (insert 2 ∅)*α^2*m - 4*L*W (insert 2 ∅)*α^2 - 5*L*W (insert 2 ∅)*α*m + 4*L*W (insert 2 ∅)*α + L*W (insert 2 ∅)*m - L*W (insert 2 ∅) - W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅)))))) - W (insert 0 (insert 2 (insert 4 ∅))) + 4*W (insert 3 ∅)*α^2*m - 4*W (insert 3 ∅)*α^2 - 6*W (insert 3 ∅)*α*m + 4*W (insert 3 ∅)*α + 2*W (insert 3 ∅)*m - W (insert 3 ∅) + 4*W (insert 4 ∅)*α^2*m - 4*W (insert 4 ∅)*α^2 - 2*W (insert 4 ∅)*α*m + 4*W (insert 4 ∅)*α - W (insert 4 ∅) + 4*W (insert 5 ∅)*α^2*m - 4*W (insert 5 ∅)*α^2 - 2*W (insert 5 ∅)*α*m + 4*W (insert 5 ∅)*α - W (insert 5 ∅) - 4*W (insert 1 ∅)*α^2 + 4*W (insert 1 ∅)*α - W (insert 1 ∅) + 8*W (∅)*α^2*m - 4*W (∅)*α^2 - 8*W (∅)*α*m + 4*W (∅)*α + 2*W (∅)*m - W (∅) - W (insert 0 (insert 3 (insert 5 ∅))) - 4*W (insert 1 (insert 2 (insert 3 ∅)))*α^2 + 4*W (insert 1 (insert 2 (insert 3 ∅)))*α - W (insert 1 (insert 2 (insert 3 ∅))) - 4*W (insert 1 (insert 4 (insert 5 ∅)))*α^2 + 4*W (insert 1 (insert 4 (insert 5 ∅)))*α - W (insert 1 (insert 4 (insert 5 ∅))) - W (insert 0 (insert 1 ∅)) - 4*W (insert 2 (insert 5 ∅))*α^2 + 4*W (insert 2 (insert 5 ∅))*α - W (insert 2 (insert 5 ∅)) - 4*W (insert 3 (insert 4 ∅))*α^2 + 4*W (insert 3 (insert 4 ∅))*α - W (insert 3 (insert 4 ∅)) + 2*W (insert 0 ∅)*m - W (insert 0 ∅) + 4*W (insert 2 ∅)*α^2*m - 4*W (insert 2 ∅)*α^2 - 6*W (insert 2 ∅)*α*m + 4*W (insert 2 ∅)*α + 2*W (insert 2 ∅)*m - W (insert 2 ∅) := by
  unfold G3
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem H3L (W : Finset (Fin 6) → ℝ) (m α L : ℝ) :
    H3 W (α * (L + 2)) ((1 - α) * (L + 2)) m =
      L*W (insert 3 ∅)*m - L*W (insert 3 ∅) + L*W (insert 4 ∅)*m - L*W (insert 4 ∅) + L*W (insert 5 ∅)*m - L*W (insert 5 ∅) - L*W (insert 1 ∅) + 2*L*W (∅)*m - L*W (∅) - L*W (insert 1 (insert 2 (insert 3 ∅))) - L*W (insert 1 (insert 4 (insert 5 ∅))) - L*W (insert 2 (insert 5 ∅)) - L*W (insert 3 (insert 4 ∅)) + L*W (insert 2 ∅)*m - L*W (insert 2 ∅) + W (insert 3 ∅)*m + W (insert 4 ∅)*m + W (insert 5 ∅)*m + 4*W (insert 1 ∅)*m + 4*W (∅)*m + W (insert 2 ∅)*m := by
  unfold H3
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem K3L (W : Finset (Fin 6) → ℝ) (m α L : ℝ) :
    K3 W (α * (L + 2)) ((1 - α) * (L + 2)) m =
      L^2*W (insert 3 ∅)*α^2*m - L^2*W (insert 3 ∅)*α^2 - L^2*W (insert 3 ∅)*α*m + L^2*W (insert 3 ∅)*α + L^2*W (insert 4 ∅)*α^2*m - L^2*W (insert 4 ∅)*α^2 - L^2*W (insert 4 ∅)*α*m + L^2*W (insert 4 ∅)*α + L^2*W (insert 5 ∅)*α^2*m - L^2*W (insert 5 ∅)*α^2 - L^2*W (insert 5 ∅)*α*m + L^2*W (insert 5 ∅)*α + 4*L^2*W (∅)*α^2*m - 2*L^2*W (∅)*α^2 - 4*L^2*W (∅)*α*m + 2*L^2*W (∅)*α + L^2*W (insert 2 ∅)*α^2*m - L^2*W (insert 2 ∅)*α^2 - L^2*W (insert 2 ∅)*α*m + L^2*W (insert 2 ∅)*α - L*W (insert 0 (insert 2 (insert 4 ∅))) + 4*L*W (insert 3 ∅)*α^2*m - 4*L*W (insert 3 ∅)*α^2 - 6*L*W (insert 3 ∅)*α*m + 5*L*W (insert 3 ∅)*α + 2*L*W (insert 3 ∅)*m - 2*L*W (insert 3 ∅) + 4*L*W (insert 4 ∅)*α^2*m - 4*L*W (insert 4 ∅)*α^2 - 2*L*W (insert 4 ∅)*α*m + 3*L*W (insert 4 ∅)*α - L*W (insert 4 ∅) + 4*L*W (insert 5 ∅)*α^2*m - 4*L*W (insert 5 ∅)*α^2 - 2*L*W (insert 5 ∅)*α*m + 3*L*W (insert 5 ∅)*α - L*W (insert 5 ∅) + 16*L*W (∅)*α^2*m - 8*L*W (∅)*α^2 - 16*L*W (∅)*α*m + 8*L*W (∅)*α + 2*L*W (∅)*m - 2*L*W (∅) - L*W (insert 0 (insert 3 (insert 5 ∅))) - L*W (insert 2 (insert 5 ∅)) - L*W (insert 3 (insert 4 ∅)) + 2*L*W (insert 0 ∅)*m - 2*L*W (insert 0 ∅) + 4*L*W (insert 2 ∅)*α^2*m - 4*L*W (insert 2 ∅)*α^2 - 6*L*W (insert 2 ∅)*α*m + 5*L*W (insert 2 ∅)*α + 2*L*W (insert 2 ∅)*m - 2*L*W (insert 2 ∅) + 4*W (insert 3 ∅)*α^2*m - 4*W (insert 3 ∅)*α^2 - 8*W (insert 3 ∅)*α*m + 6*W (insert 3 ∅)*α + 4*W (insert 3 ∅)*m - 2*W (insert 3 ∅) + 4*W (insert 4 ∅)*α^2*m - 4*W (insert 4 ∅)*α^2 + 2*W (insert 4 ∅)*α + 4*W (insert 5 ∅)*α^2*m - 4*W (insert 5 ∅)*α^2 + 2*W (insert 5 ∅)*α + 16*W (∅)*α^2*m - 8*W (∅)*α^2 - 16*W (∅)*α*m + 8*W (∅)*α + 4*W (∅)*m - 2*W (∅) + 4*W (insert 0 ∅)*m - 2*W (insert 0 ∅) + 4*W (insert 2 ∅)*α^2*m - 4*W (insert 2 ∅)*α^2 - 8*W (insert 2 ∅)*α*m + 6*W (insert 2 ∅)*α + 4*W (insert 2 ∅)*m - 2*W (insert 2 ∅) := by
  unfold K3
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem V3L (W : Finset (Fin 6) → ℝ) (m α L : ℝ) :
    V3 W (α * (L + 2)) ((1 - α) * (L + 2)) m =
      L*W (insert 3 ∅)*m - L*W (insert 3 ∅) + L*W (insert 4 ∅)*m - L*W (insert 4 ∅) + L*W (insert 5 ∅)*m - L*W (insert 5 ∅) + 4*L*W (∅)*m - 2*L*W (∅) + L*W (insert 2 ∅)*m - L*W (insert 2 ∅) + W (insert 3 ∅) + W (insert 4 ∅) + W (insert 5 ∅) + 8*W (∅)*m + W (insert 2 ∅) := by
  unfold V3
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem G3Lc (W : Finset (Fin 6) → ℝ) (m α L : ℝ) :
    G3 W (α * (L + 2)) ((1 - α) * (L + 2)) m =
      g3c2 W m α * L ^ 2 + g3c1 W m α * L + g3c0 W m α := by
  rw [G3L]
  unfold g3c2 g3c1 g3c0
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem H3Lc (W : Finset (Fin 6) → ℝ) (m α L : ℝ) :
    H3 W (α * (L + 2)) ((1 - α) * (L + 2)) m =
      h3c2 W m α * L ^ 2 + h3c1 W m α * L + h3c0 W m α := by
  rw [H3L]
  unfold h3c2 h3c1 h3c0
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem K3Lc (W : Finset (Fin 6) → ℝ) (m α L : ℝ) :
    K3 W (α * (L + 2)) ((1 - α) * (L + 2)) m =
      k3c2 W m α * L ^ 2 + k3c1 W m α * L + k3c0 W m α := by
  rw [K3L]
  unfold k3c2 k3c1 k3c0
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem V3Lc (W : Finset (Fin 6) → ℝ) (m α L : ℝ) :
    V3 W (α * (L + 2)) ((1 - α) * (L + 2)) m =
      v3c2 W m α * L ^ 2 + v3c1 W m α * L + v3c0 W m α := by
  rw [V3L]
  unfold v3c2 v3c1 v3c0
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- The `L^3` coefficient of `H3 K3 - G3 V3` vanishes. -/
theorem cub3 (W : Finset (Fin 6) → ℝ) (m α : ℝ) :
    h3c1 W m α * k3c2 W m α + h3c2 W m α * k3c1 W m α - g3c2 W m α * v3c1 W m α
      - g3c1 W m α * v3c2 W m α = 0 := by
  unfold h3c1 k3c2 h3c2 k3c1 g3c2 v3c1 g3c1 v3c2
  generalize W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅)))))) = C0
  generalize W (insert 0 (insert 2 (insert 4 ∅))) = C1
  generalize W (insert 0 (insert 3 (insert 5 ∅))) = C2
  generalize W (insert 1 (insert 2 (insert 3 ∅))) = C3
  generalize W (insert 1 (insert 4 (insert 5 ∅))) = C4
  generalize W (insert 0 (insert 1 ∅)) = C5
  generalize W (insert 2 (insert 5 ∅)) = C6
  generalize W (insert 3 (insert 4 ∅)) = C7
  generalize W (insert 0 ∅) = C8
  generalize W (insert 2 ∅) = C9
  generalize W (insert 3 ∅) = C10
  generalize W (insert 4 ∅) = C11
  generalize W (insert 5 ∅) = C12
  generalize W (insert 1 ∅) = C13
  generalize W (∅) = C14
  ring1

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 2000000 in
/-- The `L^2` coefficient of `H3 K3 - G3 V3` is `rhs3 - lhs3`. -/
theorem lead3 (W : Finset (Fin 6) → ℝ) (m α : ℝ) :
    h3c1 W m α * k3c1 W m α + h3c0 W m α * k3c2 W m α + h3c2 W m α * k3c0 W m α
      - g3c2 W m α * v3c0 W m α - g3c1 W m α * v3c1 W m α - g3c0 W m α * v3c2 W m α
      = rhs3 W m α - lhs3 W m := by
  unfold h3c1 k3c1 h3c0 k3c2 h3c2 k3c0 g3c2 v3c0 g3c1 v3c1 g3c0 v3c2 rhs3 lhs3 Q3 P03 DD3 nW AW BW uW
  generalize W (insert 0 (insert 1 (insert 2 (insert 3 (insert 4 (insert 5 ∅)))))) = C0
  generalize W (insert 0 (insert 2 (insert 4 ∅))) = C1
  generalize W (insert 0 (insert 3 (insert 5 ∅))) = C2
  generalize W (insert 1 (insert 2 (insert 3 ∅))) = C3
  generalize W (insert 1 (insert 4 (insert 5 ∅))) = C4
  generalize W (insert 0 (insert 1 ∅)) = C5
  generalize W (insert 2 (insert 5 ∅)) = C6
  generalize W (insert 3 (insert 4 ∅)) = C7
  generalize W (insert 0 ∅) = C8
  generalize W (insert 2 ∅) = C9
  generalize W (insert 3 ∅) = C10
  generalize W (insert 4 ∅) = C11
  generalize W (insert 5 ∅) = C12
  generalize W (insert 1 ∅) = C13
  generalize W (∅) = C14
  ring1

/-- `H3 K3 - G3 V3` at `x = α(L+2)`, `y = (1-α)(L+2)` as a quadratic in `L`. -/
theorem hid3 (W : Finset (Fin 6) → ℝ) (m α L : ℝ) :
    (rhs3 W m α - lhs3 W m) * L ^ 2
      + (h3c1 W m α * k3c0 W m α + h3c0 W m α * k3c1 W m α - g3c1 W m α * v3c0 W m α
          - g3c0 W m α * v3c1 W m α) * L
      + (h3c0 W m α * k3c0 W m α - g3c0 W m α * v3c0 W m α) =
      H3 W (α * (L + 2)) ((1 - α) * (L + 2)) m * K3 W (α * (L + 2)) ((1 - α) * (L + 2)) m -
        G3 W (α * (L + 2)) ((1 - α) * (L + 2)) m * V3 W (α * (L + 2)) ((1 - α) * (L + 2)) m := by
  have hc := cub3 W m α
  rw [G3Lc, H3Lc, K3Lc, V3Lc, ← lead3]
  unfold h3c2 v3c2 at *
  linear_combination (-(L ^ 3)) * hc

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **Inequality (3).** -/
theorem ineq3 (W : Finset (Fin 6) → ℝ) (hRay : RayAll W) (m α : ℝ) (hm : 0 ≤ m) :
    lhs3 W m ≤ rhs3 W m α := by
  have key : ∀ L : ℝ, 0 < L →
      0 ≤ (rhs3 W m α - lhs3 W m) * L ^ 2
        + (h3c1 W m α * k3c0 W m α + h3c0 W m α * k3c1 W m α - g3c1 W m α * v3c0 W m α
          - g3c0 W m α * v3c1 W m α) * L
        + (h3c0 W m α * k3c0 W m α - g3c0 W m α * v3c0 W m α) := by
    intro L hL
    set x := α * (L + 2) with hx
    set y := (1 - α) * (L + 2) with hy
    have hxy : x + y - 2 = L := by rw [hx, hy]; ring
    have hmL : 0 < 1 + m * (x + y - 2) := by rw [hxy]; nlinarith
    set τ := m / (1 + m * (x + y - 2)) with hτ
    have h : PW W (kpq (κ3 x y τ) 0 0) (t3 x y τ) *
        (PW W (kpq (κ3 x y τ) 1 1) (t3 x y τ) - PW W (kpq (κ3 x y τ) 1 0) (t3 x y τ) -
          PW W (kpq (κ3 x y τ) 0 1) (t3 x y τ) + PW W (kpq (κ3 x y τ) 0 0) (t3 x y τ)) ≤
        (PW W (kpq (κ3 x y τ) 1 0) (t3 x y τ) - PW W (kpq (κ3 x y τ) 0 0) (t3 x y τ)) *
        (PW W (kpq (κ3 x y τ) 0 1) (t3 x y τ) - PW W (kpq (κ3 x y τ) 0 0) (t3 x y τ)) :=
      hRay (κ3 x y τ) (t3 x y τ)
    have hτ' : τ * (1 + m * (x + y - 2)) = m := by rw [hτ]; exact div_mul_cancel₀ _ hmL.ne'
    have e00 := coef3 W x y m 0 0 τ hτ'
    have e10 := coef3 W x y m 1 0 τ hτ'
    have e01 := coef3 W x y m 0 1 τ hτ'
    have e11 := coef3 W x y m 1 1 τ hτ'
    have hR : 0 ≤ H3 W x y m * K3 W x y m - G3 W x y m * V3 W x y m := by
      have : H3 W x y m * K3 W x y m - G3 W x y m * V3 W x y m =
          (1 + m * (x + y - 2)) ^ 2 *
          ((PW W (kpq (κ3 x y τ) 1 0) (t3 x y τ) - PW W (kpq (κ3 x y τ) 0 0) (t3 x y τ)) *
            (PW W (kpq (κ3 x y τ) 0 1) (t3 x y τ) - PW W (kpq (κ3 x y τ) 0 0) (t3 x y τ)) -
          PW W (kpq (κ3 x y τ) 0 0) (t3 x y τ) *
            (PW W (kpq (κ3 x y τ) 1 1) (t3 x y τ) - PW W (kpq (κ3 x y τ) 1 0) (t3 x y τ) -
              PW W (kpq (κ3 x y τ) 0 1) (t3 x y τ) + PW W (kpq (κ3 x y τ) 0 0) (t3 x y τ))) := by
        have g0 : G3 W x y m = (1 + m * (x + y - 2)) * PW W (kpq (κ3 x y τ) 0 0) (t3 x y τ) := by
          linear_combination -e00
        have h1 : H3 W x y m = (1 + m * (x + y - 2)) * (PW W (kpq (κ3 x y τ) 1 0) (t3 x y τ)
            - PW W (kpq (κ3 x y τ) 0 0) (t3 x y τ)) := by linear_combination e00 - e10
        have k1 : K3 W x y m = (1 + m * (x + y - 2)) * (PW W (kpq (κ3 x y τ) 0 1) (t3 x y τ)
            - PW W (kpq (κ3 x y τ) 0 0) (t3 x y τ)) := by linear_combination e00 - e01
        have v1 : V3 W x y m = (1 + m * (x + y - 2)) * (PW W (kpq (κ3 x y τ) 1 1) (t3 x y τ)
            - PW W (kpq (κ3 x y τ) 1 0) (t3 x y τ) - PW W (kpq (κ3 x y τ) 0 1) (t3 x y τ)
            + PW W (kpq (κ3 x y τ) 0 0) (t3 x y τ)) := by
          linear_combination e10 + e01 - e11 - e00
        rw [g0, h1, k1, v1]; ring
      rw [this]
      exact mul_nonneg (sq_nonneg _) (by linarith)
    rw [hid3 W m α L]
    exact hR
  have := quad_lead_nonneg _ _ _ key
  linarith

end USF

#print axioms USF.coef3
#print axioms USF.hid3
#print axioms USF.ineq3
