import CoverFour.Statements

/-!
# The polynomial `D` of the paper, formula (6.5)

`D` is a quadratic form in the weights `p, q, r` of the edges from `c` to the three special vertices. Its coefficients are
`Pf` and `Qf`; `a, b, c` are the weights from the special vertices to `z₁, z₂, z₃` and `y` the weights at `d`.
-/

namespace CoverFour

/-- Coefficient of `p ^ 2`. -/
def Pf (a b c y : Fin 3 → ℝ) : ℝ :=
    y 0 ^ 2 * (a 1 * b 0 ^ 2 * b 2 * c 1 ^ 2 * c 2 + a 1 * b 0 ^ 2 * b 2 * c 1 * c 2 ^ 2 - 2 * a 1 * b 0 * b 1 * b 2 * c 0 * c 1 * c 2 + a 1 * b 0 * b 2 ^ 2 * c 1 ^ 2 * c 2 + a 1 * b 0 * b 2 ^ 2 * c 1 * c 2 ^ 2 + a 1 * b 1 ^ 2 * b 2 * c 0 ^ 2 * c 2 + a 1 * b 1 ^ 2 * b 2 * c 0 * c 2 ^ 2 + a 1 * b 1 * b 2 ^ 2 * c 0 ^ 2 * c 2 + a 1 * b 1 * b 2 ^ 2 * c 0 * c 2 ^ 2 + a 2 * b 0 ^ 2 * b 1 * c 1 ^ 2 * c 2 + a 2 * b 0 ^ 2 * b 1 * c 1 * c 2 ^ 2 + a 2 * b 0 * b 1 ^ 2 * c 1 ^ 2 * c 2 + a 2 * b 0 * b 1 ^ 2 * c 1 * c 2 ^ 2 - 2 * a 2 * b 0 * b 1 * b 2 * c 0 * c 1 * c 2 + a 2 * b 1 ^ 2 * b 2 * c 0 ^ 2 * c 1 + a 2 * b 1 ^ 2 * b 2 * c 0 * c 1 ^ 2 + a 2 * b 1 * b 2 ^ 2 * c 0 ^ 2 * c 1 + a 2 * b 1 * b 2 ^ 2 * c 0 * c 1 ^ 2)
    + y 0 * y 1 * (- 2 * a 2 * b 0 ^ 2 * b 1 * c 0 * c 1 * c 2 - 2 * a 2 * b 0 * b 1 ^ 2 * c 0 * c 1 * c 2 - 2 * a 2 * b 0 * b 1 * b 2 * c 0 ^ 2 * c 1 - 2 * a 2 * b 0 * b 1 * b 2 * c 0 * c 1 ^ 2 - 4 * a 2 * b 0 * b 1 * b 2 * c 0 * c 1 * c 2)
    + y 0 * y 2 * (- 2 * a 1 * b 0 ^ 2 * b 2 * c 0 * c 1 * c 2 - 2 * a 1 * b 0 * b 1 * b 2 * c 0 ^ 2 * c 2 - 4 * a 1 * b 0 * b 1 * b 2 * c 0 * c 1 * c 2 - 2 * a 1 * b 0 * b 1 * b 2 * c 0 * c 2 ^ 2 - 2 * a 1 * b 0 * b 2 ^ 2 * c 0 * c 1 * c 2)
    + y 1 ^ 2 * (a 0 * b 0 ^ 2 * b 2 * c 1 ^ 2 * c 2 + a 0 * b 0 ^ 2 * b 2 * c 1 * c 2 ^ 2 - 2 * a 0 * b 0 * b 1 * b 2 * c 0 * c 1 * c 2 + a 0 * b 0 * b 2 ^ 2 * c 1 ^ 2 * c 2 + a 0 * b 0 * b 2 ^ 2 * c 1 * c 2 ^ 2 + a 0 * b 1 ^ 2 * b 2 * c 0 ^ 2 * c 2 + a 0 * b 1 ^ 2 * b 2 * c 0 * c 2 ^ 2 + a 0 * b 1 * b 2 ^ 2 * c 0 ^ 2 * c 2 + a 0 * b 1 * b 2 ^ 2 * c 0 * c 2 ^ 2 + a 2 * b 0 ^ 2 * b 1 * c 0 ^ 2 * c 2 + a 2 * b 0 ^ 2 * b 1 * c 0 * c 2 ^ 2 + a 2 * b 0 ^ 2 * b 2 * c 0 ^ 2 * c 1 + a 2 * b 0 ^ 2 * b 2 * c 0 * c 1 ^ 2 + a 2 * b 0 * b 1 ^ 2 * c 0 ^ 2 * c 2 + a 2 * b 0 * b 1 ^ 2 * c 0 * c 2 ^ 2 - 2 * a 2 * b 0 * b 1 * b 2 * c 0 * c 1 * c 2 + a 2 * b 0 * b 2 ^ 2 * c 0 ^ 2 * c 1 + a 2 * b 0 * b 2 ^ 2 * c 0 * c 1 ^ 2)
    + y 1 * y 2 * (- 4 * a 0 * b 0 * b 1 * b 2 * c 0 * c 1 * c 2 - 2 * a 0 * b 0 * b 1 * b 2 * c 1 ^ 2 * c 2 - 2 * a 0 * b 0 * b 1 * b 2 * c 1 * c 2 ^ 2 - 2 * a 0 * b 1 ^ 2 * b 2 * c 0 * c 1 * c 2 - 2 * a 0 * b 1 * b 2 ^ 2 * c 0 * c 1 * c 2)
    + y 2 ^ 2 * (a 0 * b 0 ^ 2 * b 1 * c 1 ^ 2 * c 2 + a 0 * b 0 ^ 2 * b 1 * c 1 * c 2 ^ 2 + a 0 * b 0 * b 1 ^ 2 * c 1 ^ 2 * c 2 + a 0 * b 0 * b 1 ^ 2 * c 1 * c 2 ^ 2 - 2 * a 0 * b 0 * b 1 * b 2 * c 0 * c 1 * c 2 + a 0 * b 1 ^ 2 * b 2 * c 0 ^ 2 * c 1 + a 0 * b 1 ^ 2 * b 2 * c 0 * c 1 ^ 2 + a 0 * b 1 * b 2 ^ 2 * c 0 ^ 2 * c 1 + a 0 * b 1 * b 2 ^ 2 * c 0 * c 1 ^ 2 + a 1 * b 0 ^ 2 * b 1 * c 0 ^ 2 * c 2 + a 1 * b 0 ^ 2 * b 1 * c 0 * c 2 ^ 2 + a 1 * b 0 ^ 2 * b 2 * c 0 ^ 2 * c 1 + a 1 * b 0 ^ 2 * b 2 * c 0 * c 1 ^ 2 + a 1 * b 0 * b 1 ^ 2 * c 0 ^ 2 * c 2 + a 1 * b 0 * b 1 ^ 2 * c 0 * c 2 ^ 2 - 2 * a 1 * b 0 * b 1 * b 2 * c 0 * c 1 * c 2 + a 1 * b 0 * b 2 ^ 2 * c 0 ^ 2 * c 1 + a 1 * b 0 * b 2 ^ 2 * c 0 * c 1 ^ 2)

/-- Coefficient of `p * q`. -/
def Qf (a b c y : Fin 3 → ℝ) : ℝ :=
    y 0 ^ 2 * (- 2 * a 0 * a 1 * b 0 * b 2 * c 1 ^ 2 * c 2 - 2 * a 0 * a 1 * b 0 * b 2 * c 1 * c 2 ^ 2 + 2 * a 0 * a 1 * b 1 * b 2 * c 0 * c 1 * c 2 - 2 * a 0 * a 2 * b 0 * b 1 * c 1 ^ 2 * c 2 - 2 * a 0 * a 2 * b 0 * b 1 * c 1 * c 2 ^ 2 + 2 * a 0 * a 2 * b 1 * b 2 * c 0 * c 1 * c 2 + 2 * a 1 * a 2 * b 0 * b 1 * c 0 * c 1 * c 2 + 2 * a 1 * a 2 * b 0 * b 2 * c 0 * c 1 * c 2 - 2 * a 1 * a 2 * b 1 * b 2 * c 0 ^ 2 * c 1 - 2 * a 1 * a 2 * b 1 * b 2 * c 0 ^ 2 * c 2 - 2 * a 1 * a 2 * b 1 * b 2 * c 0 * c 1 ^ 2 - 4 * a 1 * a 2 * b 1 * b 2 * c 0 * c 1 * c 2 - 2 * a 1 * a 2 * b 1 * b 2 * c 0 * c 2 ^ 2)
    + y 0 * y 1 * (2 * a 0 * a 1 * b 0 * b 2 * c 0 * c 1 * c 2 - 2 * a 0 * a 1 * b 0 * b 2 * c 1 ^ 2 * c 2 - 2 * a 0 * a 1 * b 0 * b 2 * c 1 * c 2 ^ 2 - 2 * a 0 * a 1 * b 1 * b 2 * c 0 ^ 2 * c 2 + 2 * a 0 * a 1 * b 1 * b 2 * c 0 * c 1 * c 2 - 2 * a 0 * a 1 * b 1 * b 2 * c 0 * c 2 ^ 2 + 2 * a 0 * a 2 * b 0 * b 1 * c 0 * c 1 * c 2 - 2 * a 0 * a 2 * b 0 * b 1 * c 1 ^ 2 * c 2 - 2 * a 0 * a 2 * b 0 * b 1 * c 1 * c 2 ^ 2 + 2 * a 0 * a 2 * b 1 * b 2 * c 0 ^ 2 * c 1 + 2 * a 0 * a 2 * b 1 * b 2 * c 0 * c 1 ^ 2 + 6 * a 0 * a 2 * b 1 * b 2 * c 0 * c 1 * c 2 - 2 * a 1 * a 2 * b 0 * b 1 * c 0 ^ 2 * c 2 + 2 * a 1 * a 2 * b 0 * b 1 * c 0 * c 1 * c 2 - 2 * a 1 * a 2 * b 0 * b 1 * c 0 * c 2 ^ 2 + 2 * a 1 * a 2 * b 0 * b 2 * c 0 ^ 2 * c 1 + 2 * a 1 * a 2 * b 0 * b 2 * c 0 * c 1 ^ 2 + 6 * a 1 * a 2 * b 0 * b 2 * c 0 * c 1 * c 2)
    + y 0 * y 2 * (2 * a 0 * a 1 * b 0 * b 2 * c 0 * c 1 * c 2 - 2 * a 0 * a 1 * b 0 * b 2 * c 1 ^ 2 * c 2 - 2 * a 0 * a 1 * b 0 * b 2 * c 1 * c 2 ^ 2 + 2 * a 0 * a 1 * b 1 * b 2 * c 0 ^ 2 * c 2 + 6 * a 0 * a 1 * b 1 * b 2 * c 0 * c 1 * c 2 + 2 * a 0 * a 1 * b 1 * b 2 * c 0 * c 2 ^ 2 + 2 * a 0 * a 2 * b 0 * b 1 * c 0 * c 1 * c 2 - 2 * a 0 * a 2 * b 0 * b 1 * c 1 ^ 2 * c 2 - 2 * a 0 * a 2 * b 0 * b 1 * c 1 * c 2 ^ 2 - 2 * a 0 * a 2 * b 1 * b 2 * c 0 ^ 2 * c 1 - 2 * a 0 * a 2 * b 1 * b 2 * c 0 * c 1 ^ 2 + 2 * a 0 * a 2 * b 1 * b 2 * c 0 * c 1 * c 2 + 2 * a 1 * a 2 * b 0 * b 1 * c 0 ^ 2 * c 2 + 6 * a 1 * a 2 * b 0 * b 1 * c 0 * c 1 * c 2 + 2 * a 1 * a 2 * b 0 * b 1 * c 0 * c 2 ^ 2 - 2 * a 1 * a 2 * b 0 * b 2 * c 0 ^ 2 * c 1 - 2 * a 1 * a 2 * b 0 * b 2 * c 0 * c 1 ^ 2 + 2 * a 1 * a 2 * b 0 * b 2 * c 0 * c 1 * c 2)
    + y 1 ^ 2 * (2 * a 0 * a 1 * b 0 * b 2 * c 0 * c 1 * c 2 - 2 * a 0 * a 1 * b 1 * b 2 * c 0 ^ 2 * c 2 - 2 * a 0 * a 1 * b 1 * b 2 * c 0 * c 2 ^ 2 + 2 * a 0 * a 2 * b 0 * b 1 * c 0 * c 1 * c 2 - 2 * a 0 * a 2 * b 0 * b 2 * c 0 ^ 2 * c 1 - 2 * a 0 * a 2 * b 0 * b 2 * c 0 * c 1 ^ 2 - 4 * a 0 * a 2 * b 0 * b 2 * c 0 * c 1 * c 2 - 2 * a 0 * a 2 * b 0 * b 2 * c 1 ^ 2 * c 2 - 2 * a 0 * a 2 * b 0 * b 2 * c 1 * c 2 ^ 2 + 2 * a 0 * a 2 * b 1 * b 2 * c 0 * c 1 * c 2 - 2 * a 1 * a 2 * b 0 * b 1 * c 0 ^ 2 * c 2 - 2 * a 1 * a 2 * b 0 * b 1 * c 0 * c 2 ^ 2 + 2 * a 1 * a 2 * b 0 * b 2 * c 0 * c 1 * c 2)
    + y 1 * y 2 * (6 * a 0 * a 1 * b 0 * b 2 * c 0 * c 1 * c 2 + 2 * a 0 * a 1 * b 0 * b 2 * c 1 ^ 2 * c 2 + 2 * a 0 * a 1 * b 0 * b 2 * c 1 * c 2 ^ 2 - 2 * a 0 * a 1 * b 1 * b 2 * c 0 ^ 2 * c 2 + 2 * a 0 * a 1 * b 1 * b 2 * c 0 * c 1 * c 2 - 2 * a 0 * a 1 * b 1 * b 2 * c 0 * c 2 ^ 2 + 6 * a 0 * a 2 * b 0 * b 1 * c 0 * c 1 * c 2 + 2 * a 0 * a 2 * b 0 * b 1 * c 1 ^ 2 * c 2 + 2 * a 0 * a 2 * b 0 * b 1 * c 1 * c 2 ^ 2 - 2 * a 0 * a 2 * b 1 * b 2 * c 0 ^ 2 * c 1 - 2 * a 0 * a 2 * b 1 * b 2 * c 0 * c 1 ^ 2 + 2 * a 0 * a 2 * b 1 * b 2 * c 0 * c 1 * c 2 - 2 * a 1 * a 2 * b 0 * b 1 * c 0 ^ 2 * c 2 + 2 * a 1 * a 2 * b 0 * b 1 * c 0 * c 1 * c 2 - 2 * a 1 * a 2 * b 0 * b 1 * c 0 * c 2 ^ 2 - 2 * a 1 * a 2 * b 0 * b 2 * c 0 ^ 2 * c 1 - 2 * a 1 * a 2 * b 0 * b 2 * c 0 * c 1 ^ 2 + 2 * a 1 * a 2 * b 0 * b 2 * c 0 * c 1 * c 2)
    + y 2 ^ 2 * (- 2 * a 0 * a 1 * b 0 * b 1 * c 0 ^ 2 * c 2 - 4 * a 0 * a 1 * b 0 * b 1 * c 0 * c 1 * c 2 - 2 * a 0 * a 1 * b 0 * b 1 * c 0 * c 2 ^ 2 - 2 * a 0 * a 1 * b 0 * b 1 * c 1 ^ 2 * c 2 - 2 * a 0 * a 1 * b 0 * b 1 * c 1 * c 2 ^ 2 + 2 * a 0 * a 1 * b 0 * b 2 * c 0 * c 1 * c 2 + 2 * a 0 * a 1 * b 1 * b 2 * c 0 * c 1 * c 2 + 2 * a 0 * a 2 * b 0 * b 1 * c 0 * c 1 * c 2 - 2 * a 0 * a 2 * b 1 * b 2 * c 0 ^ 2 * c 1 - 2 * a 0 * a 2 * b 1 * b 2 * c 0 * c 1 ^ 2 + 2 * a 1 * a 2 * b 0 * b 1 * c 0 * c 1 * c 2 - 2 * a 1 * a 2 * b 0 * b 2 * c 0 ^ 2 * c 1 - 2 * a 1 * a 2 * b 0 * b 2 * c 0 * c 1 ^ 2)

/-- The polynomial `D`. -/
def DD (p q r : ℝ) (a b c y : Fin 3 → ℝ) : ℝ :=
  p ^ 2 * Pf a b c y + q ^ 2 * Pf b a c y + r ^ 2 * Pf c a b y
    + p * q * Qf a b c y + p * r * Qf a c b y + q * r * Qf b c a y

lemma Pf_comm (a b c y : Fin 3 → ℝ) : Pf a c b y = Pf a b c y := by
  unfold Pf; ring
lemma Qf_comm (a b c y : Fin 3 → ℝ) : Qf b a c y = Qf a b c y := by
  unfold Qf; ring

lemma DD_swap01 (p q r : ℝ) (a b c y : Fin 3 → ℝ) : DD q p r b a c y = DD p q r a b c y := by
  unfold DD; rw [Pf_comm c a b y, Qf_comm a b c y]; ring
lemma DD_swap02 (p q r : ℝ) (a b c y : Fin 3 → ℝ) : DD r q p c b a y = DD p q r a b c y := by
  unfold DD; rw [Pf_comm c a b y, Pf_comm b a c y, Pf_comm a b c y, Qf_comm b c a y, Qf_comm a c b y, Qf_comm a b c y]; ring

/-! ## The gradient -/

/-- Sum of a vector. -/
def sv (a : Fin 3 → ℝ) : ℝ := a 0 + a 1 + a 2
/-- Product of the entries. -/
def ev (a : Fin 3 → ℝ) : ℝ := a 0 * a 1 * a 2
/-- The bilinear form with weights `b₁ b₂, b₀ b₂, b₀ b₁`. -/
def Tb (b u v : Fin 3 → ℝ) : ℝ := b 1 * b 2 * (u 0 * v 0) + b 0 * b 2 * (u 1 * v 1) + b 0 * b 1 * (u 2 * v 2)
/-- `y_z ∑ a - a_z ∑ y`. -/
def hv (a y : Fin 3 → ℝ) : Fin 3 → ℝ := fun z => y z * sv a - a z * sv y

/-- The derivative of `D` in `p` at `(∑ a, ∑ b, ∑ c)`. -/
def Gf (a b c y : Fin 3 → ℝ) : ℝ := 2 * sv a * Pf a b c y + sv b * Qf a b c y + sv c * Qf a c b y

lemma Gf_eq (a b c y : Fin 3 → ℝ) : Gf a b c y =
    2 * (sv b * sv c * (Tb b a a * Tb c y y + Tb b y y * Tb c a a - 2 * Tb b y a * Tb c y a)
      - sv b * ev c * Tb b (hv a y) (hv a y) - sv c * ev b * Tb c (hv a y) (hv a y)) := by
  unfold Gf Pf Qf Tb hv sv ev; ring

end CoverFour
